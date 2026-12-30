import PulseVertex

/-! Choices use the current constraints only. Each round chooses a vertex,
and the next set contains exactly the surviving positive endpoints. -/
noncomputable section
namespace H6.Pulse
open Finset
variable {I R : Type} [Fintype I] [Fintype R]

structure Band where
  B : ℝ
  A : ℝ
  hb : 0 < B
  ha : 0 < A

def Band.factor (b : Band) := 1 + b.A / b.B

theorem Band.factor_ge (b : Band) : 1 ≤ b.factor :=
  le_add_of_nonneg_right (div_nonneg b.ha.le b.hb.le)

def pick (S : Finset I) (Q : R → I → ℝ) (b : Band) : I → ℝ :=
  Classical.choose (chooseBox S Q b.hb b.ha)

def live (b : ℕ → Band) (Q : ℕ → R → I → ℝ) : ℕ → Finset I
| 0 => univ
| t+1 => upper (live b Q t) (b t).A (pick (live b Q t) (Q t) (b t))

def move (b : ℕ → Band) (Q : ℕ → R → I → ℝ) (t : ℕ) : I → ℝ :=
  pick (live b Q t) (Q t) (b t)

variable (b : ℕ → Band) (Q : ℕ → R → I → ℝ)

theorem live_next (t : ℕ) (i : I) : i ∈ live b Q (t+1) ↔
    i ∈ live b Q t ∧ move b Q t i = (b t).A := by
  rw [live, upper, mem_filter]; rfl

theorem live_anti : Antitone (live b Q) := by
  apply antitone_nat_of_succ_le
  intro t i hi
  exact ((live_next b Q t i).mp hi).1

theorem move_hits {j : ℕ} {i : I} (hi : i ∈ live b Q j) (t : ℕ) (ht : t < j) :
    move b Q t i = (b t).A :=
  ((live_next b Q t i).mp (live_anti b Q (Nat.succ_le_of_lt ht) hi)).2

theorem move_box (t : ℕ) : inBox (live b Q t) (Q t) (b t).B (b t).A (move b Q t) :=
  (Classical.choose_spec (chooseBox (live b Q t) (Q t) (b t).hb (b t).ha)).1

theorem move_bounds (t : ℕ) (i : I) : -(b t).B ≤ move b Q t i ∧ move b Q t i ≤ (b t).A := by
  by_cases hi : i ∈ live b Q t
  · exact (move_box b Q t).1 i hi
  rw [(move_box b Q t).2.1 i hi]
  exact ⟨neg_nonpos.mpr (b t).hb.le,(b t).ha.le⟩

theorem move_stop {t u : ℕ} (i : I) (h : move b Q t i ≠ (b t).A) (htu : t < u) :
    move b Q u i = 0 :=
  (move_box b Q u).2.1 i fun hi => h (move_hits b Q hi t htu)

theorem move_orth (t : ℕ) (r : R) : ∑ i, move b Q t i * Q t r i = 0 := by
  rw [← sum_subset (subset_univ (live b Q t))
    (fun i _ hi => by simp [(move_box b Q t).2.1 i hi])]
  exact (move_box b Q t).2.2 r

theorem live_past (Q' : ℕ → R → I → ℝ) {t : ℕ}
    (h : ∀ j < t, Q j = Q' j) : live b Q t = live b Q' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [live, live, ih (fun j hj => h j (by omega)), h t (Nat.lt_succ_self t)]

theorem move_past (Q' : ℕ → R → I → ℝ) {t : ℕ}
    (h : ∀ j ≤ t, Q j = Q' j) : move b Q t = move b Q' t := by
  rw [move, move, live_past b Q Q' (fun j hj => h j hj.le), h t le_rfl]

theorem live_step (t : ℕ) :
    ((live b Q t).card : ℝ) / (b t).factor - (Fintype.card R + 1 : ℝ) ≤
        ((live b Q (t+1)).card : ℝ) :=
  (Classical.choose_spec (chooseBox (live b Q t) (Q t) (b t).hb (b t).ha)).2.2

def cost (b : ℕ → Band) (j : ℕ) := ∏ t ∈ range j, (b t).factor

theorem cost_pos (j : ℕ) : 0 < cost b j :=
  prod_pos fun t _ => lt_of_lt_of_le zero_lt_one (b t).factor_ge

theorem live_lower (j : ℕ) :
    (Fintype.card I : ℝ) / cost b j - j * (Fintype.card R + 1 : ℝ) ≤
      ((live b Q j).card : ℝ) := by
  induction j with
  | zero => simp [cost, live]
  | succ t ih =>
    have he : cost b (t+1) = cost b t * (b t).factor := prod_range_succ _ _
    let L : ℝ := t * (Fintype.card R + 1 : ℝ)
    have hl : 0 ≤ L := by unfold L; positivity
    have hf : 0 < (b t).factor := lt_of_lt_of_le zero_lt_one (b t).factor_ge
    have hd : L / (b t).factor ≤ L := (div_le_iff₀ hf).mpr (le_mul_of_one_le_right hl (b t).factor_ge)
    have h := div_le_div_of_nonneg_right ih hf.le
    rw [sub_div] at h
    rw [he, ← div_div, Nat.cast_succ]
    unfold L at hd
    linarith [live_step b Q t]

theorem survivor (j : ℕ) (hj :
    (j * (Fintype.card R + 1 : ℝ)) * cost b j < (Fintype.card I : ℝ)) :
    ∃ i : I, ∀ t < j, move b Q t i = (b t).A := by
  have h := (lt_div_iff₀ (cost_pos b j)).mpr hj
  have hm : 0 < ((live b Q j).card : ℝ) := (sub_pos.mpr h).trans_le (live_lower b Q j)
  have hn : 0 < (live b Q j).card := by exact_mod_cast hm
  obtain ⟨i,hi⟩ := card_pos.mp hn
  exact ⟨i,move_hits b Q hi⟩

#print axioms Band.factor_ge
#print axioms live_next
#print axioms live_anti
#print axioms move_hits
#print axioms move_bounds
#print axioms move_stop
#print axioms move_orth
#print axioms move_past
#print axioms live_step
#print axioms cost_pos
#print axioms live_lower
#print axioms survivor
end H6.Pulse

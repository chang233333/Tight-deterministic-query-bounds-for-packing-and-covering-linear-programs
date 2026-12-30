import PulseSize

/-! A finite instance with all dimensions and budgets explicit. K in this
file denotes the final zero-based block index, hence K+1 blocks. -/
noncomputable section
namespace H6.Pulse

def nodes (K b : ℕ) := (K+1)*(length b+1)
def perGroup (K b : ℕ) := (nodes K b+2)*(length b+2)*cap b
abbrev Site (K b : ℕ) := Block K × (Fin (length b+1) × Fin (perGroup K b))

theorem site_card (K b : ℕ) :
    Fintype.card (Site K b) = nodes K b * perGroup K b := by
  simp only [Site, Block, Fintype.card_prod, Fintype.card_fin, nodes, Nat.mul_assoc]

theorem count_slots (K b : ℕ) : finalSlot K (length b) + 1 = nodes K b := by
  unfold finalSlot nodes
  ring

theorem enough (K b : ℕ) {j : ℕ} (hj : j ≤ length b + 1) {c : ℝ}
    (hc : c ≤ cap b) :
    (j * (Fintype.card (Fin (finalSlot K (length b)+1))+1 : ℝ)) * c <
       (perGroup K b : ℝ) := by
  rw [Fintype.card_fin,count_slots]
  have hcap : 0 < cap b := by unfold cap; positivity
  calc
    _ ≤ (j * (nodes K b+1 : ℝ)) * (cap b:ℝ) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ < _ := by
      have h1 : j * (nodes K b+1) ≤ (length b+1)*(nodes K b+1) :=
        Nat.mul_le_mul_right _ hj
      have h2 : j * (nodes K b+1) * cap b < perGroup K b :=
        by unfold perGroup; exact Nat.mul_lt_mul_of_pos_right (by nlinarith) hcap
      exact_mod_cast h2

theorem fits_rows (K b : ℕ) (hb : 1 ≤ b) :
    (family b hb).rowRoom K (Fin (length b + 1) × Fin (perGroup K b)) := by
  unfold Params.rowRoom
  rw [Fintype.card_prod,Fintype.card_fin (length b+1),Fintype.card_fin (perGroup K b)]
  have h : perGroup K b ≤ (length b+1)*perGroup K b :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hh : (perGroup K b:ℝ) ≤ ↑((length b+1)*perGroup K b) := by exact_mod_cast h
  exact (enough K b le_rfl (row_cost hb)).trans_le hh

theorem fits_cols (K b : ℕ) (hb : 1 ≤ b) :
    (family b hb).colRoom K (Fin (perGroup K b)) := by
  intro k
  rw [Fintype.card_fin (perGroup K b)]
  exact enough K b (j := k.val+1) k.isLt (col_cost hb (Nat.le_of_lt_succ k.isLt))

/-- Arbitrary real two-sided queries and arbitrary deterministic local
computations on their answers. Strict positivity and the failing entry
pair both concern the very same fixed game evaluated by the algorithm. -/
theorem finite_lower (K b : ℕ) (hb : 1 ≤ b)
    (alg : Protocol (Site K b) (Site K b) (finalSlot K (length b)))
    {ε : ℝ} (hε : ε < 1 / (36*((K:ℝ)+1))) :
    ∃ A, Positive A ∧ ∃ i j,
      (1+ε)*right A (alg.ask A (finalSlot K (length b))).2 i <
             left A (alg.ask A (finalSlot K (length b))).1 j := by
  have he : ε < share K / 36 := by
    unfold share
    rw [div_div, mul_comm ((K:ℝ)+1)]
    exact hε
  exact (family b hb).lower (fits_rows K b hb) (fits_cols K b hb) alg he

#print axioms site_card
#print axioms count_slots
#print axioms enough
#print axioms fits_rows
#print axioms fits_cols
#print axioms finite_lower
end H6.Pulse

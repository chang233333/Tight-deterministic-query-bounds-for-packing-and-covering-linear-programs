import PulsePath

/-! Nonnegativity for complete rows, including the fractional coordinate
where a row is discarded and the bridge to the next block. -/
noncomputable section
namespace H6.Pulse
open Finset

structure Params where
  l : ℕ
  d : ℝ
  p : ℝ
  σ : ℝ
  hd : 2 ≤ d
  hp : 0 < p
  hp' : p < 1
  link : (d+1)*p = d
  hs : 0 ≤ σ
  budget : (1-p)*l*σ ≤ 2

namespace Params

variable (P : Params) {I R : Type} [Fintype I] [Fintype R]

theorem dpos : 0 < P.d := by linarith [P.hd]

def rows (t : ℕ) : Band :=
  ⟨if t < P.l then P.d else 1, 1, by split; exact P.dpos; exact one_pos, one_pos⟩

def cols (k t : ℕ) : Band :=
  ⟨1/P.d, if t ≤ k then amp P.p P.σ P.l t k else 1, one_div_pos.mpr P.dpos, by
    split
    · exact amp_pos P.hp _ _ (by assumption)
    · exact one_pos⟩

def signal (k : ℕ) (Q : ℕ → R → I → ℝ) (t : ℕ) (j : I) : ℝ :=
  if t ≤ k then move (P.cols k) Q t j else 0

variable (k : ℕ) (Q : ℕ → R → I → ℝ)

theorem signal_orth (t : ℕ) (r : R) :
    ∑ j, P.signal k Q t j * Q t r j = 0 := by
  by_cases ht : t ≤ k
  · simp only [signal, if_pos ht]
    exact move_orth (P.cols k) Q t r
  · simp [signal,ht]

theorem signal_survivor
    (h : ((k+1 : ℕ) * (Fintype.card R + 1 : ℝ)) * cost (P.cols k) (k+1) <
        (Fintype.card I : ℝ)) :
    ∃ j, ∀ t, P.signal k Q t j = amp P.p P.σ P.l t k := by
  obtain ⟨j,hj⟩ := survivor (P.cols k) Q (k+1) h
  refine ⟨j,fun t => ?_⟩
  by_cases ht : t ≤ k
  · rw [signal, if_pos ht, hj t (by omega)]
    simp [cols,ht]
  · simp [signal,amp,ht]

theorem row_survivor (h :
    ((P.l+1 : ℕ) * (Fintype.card R + 1 : ℝ)) * cost P.rows (P.l+1) <
        (Fintype.card I : ℝ)) :
    ∃ i, ∀ t ≤ P.l, move P.rows Q t i = 1 := by
  obtain ⟨i,hi⟩ := survivor P.rows Q (P.l+1) h
  exact ⟨i, fun t ht => hi t (by omega)⟩

theorem signal_bounds (t : ℕ) (j : I) :
    -(1/P.d) ≤ P.signal k Q t j ∧ P.signal k Q t j ≤ amp P.p P.σ P.l t k := by
  by_cases ht : t ≤ k
  · simpa [signal,ht,cols] using move_bounds (P.cols k) Q t j
  · rw [signal, if_neg ht]
    exact ⟨neg_nonpos.mpr (one_div_pos.mpr P.dpos).le, amp_nonneg P.hp _ _ _ _⟩

theorem inv_small : 1 / P.d ≤ 1 := by
  rw [div_le_iff₀ P.dpos]; linarith [P.hd]

theorem signal_floor (t : ℕ) (j : I) : -1 ≤ P.signal k Q t j :=
  (neg_le_neg P.inv_small).trans (P.signal_bounds k Q t j).1

theorem signal_step (t : ℕ) (j : I) :
    -2 ≤ (P.d+1)*P.signal k Q t j - P.d*P.signal k Q (t+1) j := by
  by_cases hz : P.signal k Q (t+1) j = 0
  · have h := mul_le_mul_of_nonneg_left (P.signal_bounds k Q t j).1 (by linarith [P.dpos] : 0 ≤ P.d+1)
    have hdiv : (P.d+1)*-(1/P.d) = -1-1/P.d := by
      have := P.dpos
      field_simp
      ring
    rw [hdiv] at h
    rw [hz]
    linarith [P.inv_small]
  have ht : t+1 ≤ k := Classical.byContradiction fun h => hz (by simp [signal,h])
  have he : move (P.cols k) Q t j = (P.cols k t).A := by
    by_contra hn
    exact hz (by rw [signal, if_pos ht, move_stop _ _ j hn (by omega : t < t+1)])
  have ha : P.signal k Q t j = amp P.p P.σ P.l t k := by
    rw [signal, if_pos (by omega : t ≤ k), he]
    simp [cols,show t ≤ k by omega]
  have h := mul_le_mul_of_nonneg_left (P.signal_bounds k Q (t+1) j).2 P.dpos.le
  rw [amp_step P.link (by omega : t < k) P.σ P.l] at h
  rw [ha]
  linarith

end Params

def rowVal (v h : ℕ → ℝ) (l : ℕ) :=
  ∑ t ∈ range l, v t * (h (t+1) - h t)

theorem row_flat {v h : ℕ → ℝ} {l : ℕ} (hh : ∀ t < l, v t = 1) :
    rowVal v h l = h l - h 0 := by
  unfold rowVal
  rw [← sum_range_sub h l]
  exact sum_congr rfl fun i hi => by rw [hh i (mem_range.mp hi),one_mul]

theorem drop_bound {a a' a₀ z d : ℝ} (hs : -2 ≤ (d+1)*a - d*a') (hl : -1 ≤ a')
    (h0 : a₀ ≤ 1) (hz : -d ≤ z) (hz' : z ≤ 1) :
    -3 ≤ a - a₀ + z*(a'-a) := by
  rcases le_total a a' with h|h
  · nlinarith [mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr h)]
  · nlinarith [mul_le_mul_of_nonpos_right hz' (sub_nonpos.mpr h)]

theorem stopped_lower {v h : ℕ → ℝ} {d : ℝ} {l : ℕ}
    (hs : ∀ t, -2 ≤ (d+1)*h t - d*h (t+1))
    (hl : ∀ t, -1 ≤ h t) (h0 : h 0 ≤ 1) (hv : ∀ t < l, -d ≤ v t ∧ v t ≤ 1)
    (stop : ∀ t u, t < u → v t ≠ 1 → v u = 0) :
    -3 ≤ rowVal v h l := by
  induction l with
  | zero => simp [rowVal]
  | succ l ih =>
    have hr : rowVal v h (l+1) = rowVal v h l + v l*(h (l+1)-h l) := sum_range_succ _ _
    rw [hr]
    by_cases h1 : ∀ t < l, v t = 1
    · rw [row_flat h1]
      exact drop_bound (hs l) (hl (l+1)) h0 (hv l (by omega)).1 (hv l (by omega)).2
    · have hz : v l = 0 := by
        by_contra hn
        exact h1 (fun t ht => Classical.byContradiction fun he => hn (stop t l ht he))
      rw [hz,zero_mul,add_zero]
      exact ih (fun t ht => hv t (by omega))

theorem self_lower {v h : ℕ → ℝ} {d : ℝ} {l : ℕ} {z : ℝ}
    (hs : ∀ t, -2 ≤ (d+1)*h t - d*h (t+1))
    (hl : ∀ t, -1 ≤ h t) (h0 : h 0 ≤ 1) (hv : ∀ t < l, -d ≤ v t ∧ v t ≤ 1)
    (stop : ∀ t u, t < u → v t ≠ 1 → v u = 0)
    (hz : -1 ≤ z ∧ z ≤ 1) (he : z = 0 ∨ z = v l) :
    -3 ≤ rowVal v h l - z * h l := by
  by_cases h1 : ∀ t < l, v t = 1
  · rw [row_flat h1]
    nlinarith [mul_le_mul_of_nonneg_left (hl l) (sub_nonneg.mpr hz.2)]
  · have hz' : z = 0 := by
      rcases he with h|h
      · exact h
      rw [h]
      by_contra hn
      exact h1 (fun t ht => Classical.byContradiction fun hx => hn (stop t l ht hx))
    rw [hz', zero_mul, sub_zero]
    exact stopped_lower hs hl h0 hv stop

namespace Params
variable (P : Params) {I J R : Type} [Fintype I] [Fintype J] [Fintype R]

def linkVal (Q : ℕ → R → I → ℝ) (i : I) (e : Prop) [Decidable e] :=
  if e then move P.rows Q P.l i else 0

theorem link_bounds (Q : ℕ → R → I → ℝ) (i : I) (e : Prop) [Decidable e] :
    -1 ≤ P.linkVal Q i e ∧ P.linkVal Q i e ≤ 1 := by
  by_cases he : e
  · simpa [linkVal,he,rows] using move_bounds P.rows Q P.l i
  · simp [linkVal,he]

theorem self_pay (k : ℕ) (hk : k ≤ P.l) (X : ℕ → R → I → ℝ)
    (Y : ℕ → R → J → ℝ) (i : I) (j : J) (e : Prop) [Decidable e] :
    -3 ≤ rowVal (fun t => move P.rows X t i) (fun t => P.signal k Y t j) P.l -
      P.linkVal X i e * P.signal k Y P.l j := by
  exact self_lower (fun t => P.signal_step k Y t j) (fun t => P.signal_floor k Y t j)
    ((P.signal_bounds k Y 0 j).2.trans (amp_endpoints P.hp P.hp' P.σ hk).1)
    (fun t ht => by simpa [rows,ht] using move_bounds P.rows X t i)
    (fun _ _ h hn => move_stop P.rows X i hn h) (P.link_bounds X i e)
    (by unfold linkVal; split; exact Or.inr rfl; exact Or.inl rfl)

theorem bridge_pay (k : ℕ) (hk : k ≤ P.l) (X : ℕ → R → I → ℝ)
    (Y : ℕ → R → J → ℝ) (i : I) (j : J) (e : Prop) [Decidable e] :
    -1 ≤ P.linkVal X i e * P.signal k Y 0 j := by
  have hz := P.link_bounds X i e
  have hl := P.signal_floor k Y 0 j
  have hr := (P.signal_bounds k Y 0 j).2.trans (amp_endpoints P.hp P.hp' P.σ hk).1
  rcases le_total (P.signal k Y 0 j) 0 with h|h
  · nlinarith [mul_le_mul_of_nonpos_right hz.2 h]
  · nlinarith [mul_le_mul_of_nonneg_right hz.1 h]

end Params

#print axioms Params.signal_orth
#print axioms Params.signal_survivor
#print axioms Params.row_survivor
#print axioms Params.signal_bounds
#print axioms Params.signal_step
#print axioms row_flat
#print axioms drop_bound
#print axioms stopped_lower
#print axioms self_lower
#print axioms Params.link_bounds
#print axioms Params.self_pay
#print axioms Params.bridge_pay
end H6.Pulse

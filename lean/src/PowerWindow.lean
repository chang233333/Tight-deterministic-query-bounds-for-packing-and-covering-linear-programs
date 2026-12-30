import LogRates

/-! Independent choices of the accuracy block and the dimension scale. -/
noncomputable section
namespace H6.Bounds
open Pulse Mirror
variable {K k p r C : ℕ} {ε : ℝ}

theorem scaled_window (hp : 1 ≤ p) (big : 2^(p*width 4) ≤ K+1) :
    ∃ k, 2 ≤ k ∧ 2^(p*width (2*k)) ≤ K+1 ∧ K+1 ≤ 2^((10*p)*width (2*k)) := by
  let S := (Finset.range (K+3)).filter (fun z => 2^(p*width (2*z)) ≤ K+1)
  have any : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),big⟩
  let k := S.max' ⟨_,any⟩
  have hk : 2 ≤ k := Finset.le_max' _ _ any
  have left := (Finset.mem_filter.mp (show k ∈ S from S.max'_mem _)).2
  have right : K+1 < 2^(p*width (2*(k+1))) := by
    by_contra h
    have lo := (width_lo (b:=2*(k+1)) (by omega)).trans
      (Nat.le_mul_of_pos_left (width (2*(k+1))) hp)
    have lb := Nat.lt_two_pow_self (n:=p*width (2*(k+1)))
    have member : k+1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_of_not_gt h⟩
    have con : k+1 ≤ k := Finset.le_max' _ _ member
    omega
  rw [show 2*(k+1) = 2*k+2 by omega] at right
  refine ⟨k,hk,left,right.le.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
  convert Nat.mul_le_mul_left p (width_step (b:=2*k) (by omega)) using 1
  ring

theorem thin_size {b : ℕ} (hb : 1 ≤ b)
    (lo : 2^((48*r)*width b) ≤ K+1) :
    Fintype.card (Site K b)^r ≤ (K+1)^(2*r+1) := by
  apply (Nat.pow_le_pow_left (site_size K hb) r).trans
  rw [mul_pow,← pow_mul,← pow_mul,pow_succ (K+1) (2*r)]
  rw [show 48*width b*r = 48*r*width b by ring]
  exact Nat.mul_le_mul_left _ lo

theorem choose_large_block (ep : 0 < ε) (p : ℕ)
    (t : 72*((2:ℝ)^(p*width 4))*ε ≤ 1) :
    ∃ K, Accuracy K ε ∧ 2^(p*width 4) ≤ K+1 := by
  have hl : 1 ≤ (2:ℝ)^(p*width 4) := one_le_pow₀ (by norm_num)
  obtain ⟨K,lo,hi⟩ := choose_block ep
    (by linarith only [t,mul_le_mul_of_nonneg_right hl ep.le])
  refine ⟨K,scale_accuracy K ε ep lo hi,?_⟩
  by_contra h
  have upper : (K:ℝ)+2 ≤ (2:ℝ)^(p*width 4) := by
    exact_mod_cast (show K+2 ≤ 2^(p*width 4) by omega)
  linarith only [t,hi,mul_le_mul_of_nonneg_right upper ep.le]

/-- The dimension estimate uses M, the time budgets use K. -/
theorem wide_upper {M : ℕ} {I J : Type} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [DecidableEq I]
    (large : 2 ≤ k) (range : Range (2*k) M) (hp : Accuracy K ε)
    (m : Fintype.card I ≤ (M+1)^50) (n : Fintype.card J ≤ (M+1)^50) :
    ∃ tree : Plan I J, ∀ A : Game I J, Data A →
      Solves A ε (play A tree).1 ∧ (play A tree).2 ≤ 4294967296*64*cost K (2*k) := by
  have qb : 500*width (2*k) ≤ k * qval (2*k) := by
    unfold width qval
    exact le_of_eq (by ring)
  have cp : 1 ≤ cost K (2*k) := by
    rw [cost,width_expr]
    have := width_pos (b:=2*k) (by omega)
    have := delay_two (b:=2*k) (by omega)
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  refine ⟨solve (dyadic k (qval (2*k)) large) (regBudget K (2*k)) (repBudget K (2*k)),?_⟩
  intro A data
  obtain ⟨ep,em⟩ := eps_bounds hp
  have res := integer_upper large (power_width range n) qb (heights large range m n)
    ep em (lowerT large hp) (higherU K large) A data
  refine ⟨res.1,res.2.trans ?_⟩
  unfold regBudget repBudget
  omega

theorem large_dimension (hp : Accuracy K ε) (big : 2^width 4 ≤ K+1) (hC : 1 ≤ C) :
    ∃ M k, 2 ≤ k ∧ Range (2*k) M ∧ M+1 = (K+1)^(9*C) ∧
       K+1 ≤ M+1 ∧ (1/ε)^C ≤ ((M:ℝ)+1)^50 := by
  have k2 : 2 ≤ K+1 := (show 2 ≤ 2^width 4 by decide).trans big
  let M := (K+1)^(9*C)-1
  have eq : M+1 = (K+1)^(9*C) := Nat.sub_add_cancel (show 0 < (K+1)^(9*C) by positivity)
  have mk : K+1 ≤ M+1 := by
    rw [eq]
    simpa using Nat.pow_le_pow_right (show 0 < K+1 by omega) (show 1 ≤ 9*C by omega)
  obtain ⟨k,a,b⟩ := every_scale M (big.trans mk)
  refine ⟨M,k,a,b,eq,mk,?_⟩
  have z : (2:ℝ) ≤ (K:ℝ)+1 := by exact_mod_cast k2
  have z8 : (144:ℝ) ≤ ((K:ℝ)+1)^8 :=
    (show (144:ℝ) ≤ 2^8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) z 8)
  have ep := (eps_bounds hp).1
  have up : 1/ε ≤ ((K:ℝ)+1)^9 := by
    rw [pow_succ]
    exact (inv_band hp).2.trans (mul_le_mul_of_nonneg_right z8 (by positivity))
  apply (pow_le_pow_left₀ (by positivity) up C).trans
  rw [← pow_mul]
  have eqr : ((K:ℝ)+1)^(9*C) = (M:ℝ)+1 := by exact_mod_cast eq.symm
  rw [eqr]
  simpa using pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) M] :
    (1:ℝ) ≤ (M:ℝ)+1) (show 1 ≤ 50 by decide)

#print axioms scaled_window
#print axioms thin_size
#print axioms choose_large_block
#print axioms wide_upper
#print axioms large_dimension
end H6.Bounds

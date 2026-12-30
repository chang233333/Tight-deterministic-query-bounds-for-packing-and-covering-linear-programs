import Matching

/-! No dimension-independent constant for the single logarithm. -/
noncomputable section
namespace H6.Bounds
open Pulse Mirror

variable {b k K : ℕ}


theorem choose_block {ε : ℝ} (ep : 0 < ε) (small : 72*ε ≤ 1) :
    ∃ K : ℕ, 72*((K:ℝ)+1)*ε ≤ 1 ∧ 1 < 72*((K:ℝ)+2)*ε := by
  have some : ∃ n : ℕ, 1 < 72*((n:ℝ)+2)*ε := by
    obtain ⟨n,le⟩ := exists_nat_gt (1/(72*ε))
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 72*ε)).mp le
    exact ⟨n,by linarith⟩
  let K := Nat.find some
  refine ⟨K,?_,Nat.find_spec some⟩
  by_cases eq : K = 0
  · rw [eq]
    norm_num
    exact small
  have h : ¬ 1 < 72*((↑(K-1):ℝ)+2)*ε :=
    Nat.find_min some (show K-1 < K by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ K),Nat.cast_one] at h
  linarith

theorem small_accuracy {ε : ℝ} (ep : 0 < ε)
    (small : 72*((2:ℝ)^width 4)*ε ≤ 1) :
    ∃ K k, 2 ≤ k ∧ Range (2*k) K ∧ Accuracy K ε := by
  have hl : 1 ≤ (2:ℝ)^width 4 := one_le_pow₀ (by norm_num)
  obtain ⟨K,lo,hi⟩ := choose_block ep
    (by linarith only [small,mul_le_mul_of_nonneg_right hl ep.le])
  have big : 2^width 4 ≤ K+1 := by
    by_contra h
    have upper : (K:ℝ)+2 ≤ (2:ℝ)^width 4 := by
      exact_mod_cast (show K+2 ≤ 2^width 4 by omega)
    linarith only [small,hi,mul_le_mul_of_nonneg_right upper ep.le]
  obtain ⟨k,large,range⟩ := every_scale K big
  exact ⟨K,k,large,range,scale_accuracy K ε ep lo hi⟩

theorem logarithmic_budget (C K b : ℕ) (hb : 1 ≤ b)
    (big : 7272*C < delay b) :
    C * (72*(K+1)) * (1+100*width b) ≤ finalSlot K (Pulse.length b) := by
  have lo := width_pos hb
  have h : C*(72*(K+1))*(1+100*width b) < cost K b := by
    calc
      _ ≤ C*(72*(K+1))*(101*width b) := Nat.mul_le_mul_left _ (by omega)
      _ = (K+1)*((7272*C)*width b) := by ring
      _ < (K+1)*(delay b * width b) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right big lo) (by omega)
      _ = cost K b := by rw [cost,width_expr]
  have e : cost K b ≤ finalSlot K (Pulse.length b) + 1 := by
    rw [count_slots]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  omega

theorem strict_accuracy (K : ℕ) : 1/(72*((K:ℝ)+1)) < 1/(36*((K:ℝ)+1)) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) K]

set_option maxHeartbeats 550000 in
theorem single_log_impossible (C : ℕ) :
    ∃ b K, 1 ≤ b ∧ K+1 = 2^width b ∧
      Fintype.card (Site K b) ≤ (K+1)^50 ∧
      2 * Fintype.card (Site K b)^2 ≤ 2^(1+100*width b) ∧
      C * (72*(K+1)) * (1+100*width b) ≤ finalSlot K (Pulse.length b) ∧
      ∀ alg : Protocol (Site K b) (Site K b) (finalSlot K (Pulse.length b)),
        ∃ A, Positive A ∧ ∃ i j,
          (1+1/(72*((K:ℝ)+1)))*right A (alg.ask A (finalSlot K (Pulse.length b))).2 i <
            left A (alg.ask A (finalSlot K (Pulse.length b))).1 j := by
  let b := 7272*C+1
  have hb : 1 ≤ b := Nat.succ_pos _
  let K := 2^width b-1
  have pow : 0 < 2^width b := by positivity
  have eq : K+1 = 2^width b := Nat.sub_add_cancel pow
  have r : Range b K := ⟨eq.ge,eq.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have lim := polynomial_size hb r
  have big : 7272*C < delay b :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self (n:=b))
  refine ⟨b,K,hb,eq,lim,?_,logarithmic_budget C K b hb big,?_⟩
  · have le := Nat.pow_le_pow_left lim 2
    have ident : ((K+1)^50)^2 = 2^(100*width b) := by
      rw [eq,← pow_mul,← pow_mul,show width b*(50*2) = 100*width b by omega]
    have bound := le.trans ident.le
    rw [pow_add,pow_one]
    exact Nat.mul_le_mul_left _ bound
  · intro alg
    exact finite_lower K b hb alg (strict_accuracy K)

#print axioms choose_block
#print axioms small_accuracy
#print axioms logarithmic_budget
#print axioms strict_accuracy
#print axioms single_log_impossible
end H6.Bounds

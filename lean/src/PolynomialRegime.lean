import QueryFrontier

/-! Deterministic two-sided oracle complexity in polynomial dimensions. -/
noncomputable section
namespace H6.Bounds
open Pulse Mirror

/-- For every real upper exponent and every real lower exponent above two,
there are fixed positive constants and a threshold. The upper algorithm
asks for single products. Even simultaneous products fail below the lower
budget. The lower witness is one square size in the indicated envelope. -/
theorem polynomial_queries (c d : ℝ) (hc : 0 < c) (hd : 2 < d) :
    ∃ L U δ : ℝ, 0 < L ∧ 0 < U ∧ 0 < δ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [DecidableEq I],
        fits c ε (Fintype.card I) → fits c ε (Fintype.card J) →
        ∃ tree : Plan I J, ∀ A : Game I J, Data A →
          Solves A ε (play A tree).1 ∧ ((play A tree).2:ℝ) ≤ U*rate ε) ∧
      (∃ K b, 4 ≤ b ∧ 0 < Fintype.card (Site K b) ∧ fits d ε (Fintype.card (Site K b)) ∧
        ∀ t : ℕ, (t:ℝ) < L*rate ε →
          ∀ alg : Protocol (Site K b) (Site K b) t, fails ε alg) := by
  obtain ⟨C,hC⟩ := exists_nat_gt c
  obtain ⟨r,hr⟩ := exists_nat_gt (1/(d-2))
  have dp : 0 < d-2 := by linarith
  have c1 : 1 ≤ C := by exact_mod_cast (show (0:ℝ) < C from hc.trans hC)
  have r1 : 1 ≤ r := by exact_mod_cast (show (0:ℝ) < r from lt_trans (by positivity) hr)
  have hcr : 1 ≤ (d-2)*r := by
    rw [div_lt_iff₀ dp] at hr
    linarith
  have lc : 0 < lowerConst r := by unfold lowerConst; positivity
  have uc : 0 < upperConst C := by unfold upperConst; positivity
  let S : ℝ := 72*2^((48*r)*width 4)
  have sp : 0 < S := by unfold S; positivity
  refine ⟨1/lowerConst r,upperConst C,1/S,by positivity,uc,by positivity,?_⟩
  intro ε ep hp
  have t : S*ε ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ sp).mp hp
  obtain ⟨K,ok,big⟩ := choose_large_block ep (48*r) t
  have large : 2^width 4 ≤ K+1 :=
    (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (show 0 < 48*r by omega))).trans big
  constructor
  · intro I J _ _ _ _ _ m n
    exact upper_queries ok hC.le c1 large m n
  obtain ⟨b,hb,sz,lb⟩ := lower_queries ok r1 hcr big
  refine ⟨K,b,hb,?_,sz,fun t ht => lb t ?_⟩
  · rw [site_card]
    unfold perGroup nodes cap
    positivity
  · rw [one_div,inv_mul_eq_div,lt_div_iff₀ lc] at ht
    rwa [mul_comm]

#print axioms polynomial_queries
end H6.Bounds

import PolynomialRegime

noncomputable section
namespace H6.Bounds
open Pulse Mirror

/-- The polynomial envelope is (2/ε)^c, written with logarithms. -/
def envelope (c ε : ℝ) (n : ℕ) := Real.log n ≤ c * Real.log (2/ε)

theorem envelope_band {c ε : ℝ} (hc : 0 < c) (ep : 0 < ε) (small : ε ≤ 1/2) (n : ℕ) :
    (fits c ε n → envelope c ε n) ∧ (envelope c ε n → fits (2*c) ε n) := by
  have le : (2:ℝ) ≤ 1/ε := by rw [le_div_iff₀ ep]; linarith
  have a := Real.log_le_log (by norm_num : (0:ℝ) < 2) le
  have eq : Real.log (2/ε) = Real.log 2 + Real.log (1/ε) := by
    rw [← Real.log_mul (by norm_num) (by positivity),← mul_div_assoc,mul_one]
  unfold fits envelope
  rw [eq]
  have u := mul_le_mul_of_nonneg_left a hc.le
  have l := mul_nonneg hc.le (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  constructor <;> intro h <;> linarith

theorem polynomial_envelope (c d : ℝ) (hc : 0 < c) (hd : 2 < d) :
    ∃ L U δ : ℝ, 0 < L ∧ 0 < U ∧ 0 < δ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      (∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J],
        envelope c ε (Fintype.card I) → envelope c ε (Fintype.card J) →
        ∃ tree : Plan I J, ∀ A : Game I J, Data A →
          Solves A ε (play A tree).1 ∧ ((play A tree).2:ℝ) ≤ U*rate ε) ∧
      (∃ K b, 4 ≤ b ∧ 0 < Fintype.card (Site K b) ∧ envelope d ε (Fintype.card (Site K b)) ∧
        ∀ t : ℕ, (t:ℝ) < L*rate ε →
          ∀ alg : Protocol (Site K b) (Site K b) t, fails ε alg) := by
  classical
  obtain ⟨L,U,δ,l,u,p,h⟩ := polynomial_queries (2*c) d (by positivity) hd
  refine ⟨L,U,min δ (1/2),l,u,lt_min p (by norm_num),?_⟩
  intro ε ep e
  obtain ⟨s,z⟩ := le_min_iff.mp e
  obtain ⟨up,K,b,b4,pos,sz,lb⟩ := h ε ep s
  refine ⟨?_,K,b,b4,pos,(envelope_band (by linarith : 0 < d) ep z _).1 sz,lb⟩
  intro I J _ _ _ _ m n
  exact up I J ((envelope_band hc ep z _).2 m) ((envelope_band hc ep z _).2 n)

#print axioms envelope_band
#print axioms polynomial_envelope
end H6.Bounds

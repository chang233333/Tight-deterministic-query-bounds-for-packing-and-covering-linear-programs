import PowerWindow

/-! The same precision on both sides. Dimensions are compared by logarithms
so that the exponent of the polynomial envelope can be any real number. -/
noncomputable section
namespace H6.Bounds
open Pulse Mirror

variable {I J : Type} [Fintype I] [Fintype J]
variable {K b r C t u : ℕ} {ε c : ℝ}

def fails (ε : ℝ) (alg : Protocol I J t) :=
  ∃ A, Positive A ∧ ∃ i j,
    (1+ε)*right A (alg.ask A t).2 i < left A (alg.ask A t).1 j

def waitUntil (alg : Protocol I J t) (le : t ≤ u) : Protocol I J u where
  ask := fun A i => alg.ask A (min i t)
  valid := by simpa only [min_eq_right le] using alg.valid
  causal := by
    intro A B pa pb i _ he
    apply alg.causal A B pa pb _ (min_le_right _ _)
    intro q hq
    have hqt := lt_of_lt_of_le hq (min_le_right _ _)
    simpa only [min_eq_left hqt.le] using he q (lt_of_lt_of_le hq (min_le_left _ _))

theorem force_all (h : Accuracy K ε) (hb : 1 ≤ b)
    (short : t < cost K b) (alg : Protocol (Site K b) (Site K b) t) :
    fails ε alg := by
  have bound : cost K b ≤ finalSlot K (Pulse.length b)+1 := by
    rw [count_slots]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have le : t ≤ finalSlot K (Pulse.length b) := by omega
  simpa only [fails,waitUntil,min_eq_right le] using
    finite_lower K b hb (waitUntil alg le) h.2

def fits (c ε : ℝ) (n : ℕ) := Real.log n ≤ c*Real.log (1/ε)

theorem small_side {n : ℕ} (hn : 0 < n) (h : Accuracy K ε)
    (hr : 1 ≤ r) (hcr : 1 ≤ (c-2)*r)
    (sn : n^r ≤ (K+1)^(2*r+1)) : fits c ε n := by
  have ep := (eps_bounds h).1
  have x : (K:ℝ)+1 ≤ 1/ε := by linarith [(inv_band h).1,Nat.cast_nonneg (α:=ℝ) K]
  have up : (n:ℝ)^r ≤ (1/ε)^(2*r+1) :=
    (show (n:ℝ)^r ≤ ((K:ℝ)+1)^(2*r+1) by exact_mod_cast sn).trans
      (pow_le_pow_left₀ (by positivity) x _)
  have z := Real.log_le_log (by positivity : (0:ℝ) < (n:ℝ)^r) up
  rw [Real.log_pow,Real.log_pow] at z
  push_cast at z
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
  have hx := show 0 ≤ Real.log (1/ε) by linarith [log_room h]
  linarith only [z,mul_le_mul_of_nonneg_right hcr hx]

def lowerConst (r : ℕ) : ℝ := 144*((↑(10*(48*r):ℕ)+8:ℝ)*10)^2
def upperConst (C : ℕ) : ℝ := 4294967296*64*(2*(↑(9*C:ℕ):ℝ)*21)^2

theorem lower_queries (h : Accuracy K ε) (hr : 1 ≤ r) (hcr : 1 ≤ (c-2)*r)
    (big : 2^((48*r)*width 4) ≤ K+1) :
    ∃ b, 4 ≤ b ∧ fits c ε (Fintype.card (Site K b)) ∧
      (∀ t : ℕ, lowerConst r*t < rate ε →
        ∀ alg : Protocol (Site K b) (Site K b) t, fails ε alg) := by
  obtain ⟨k,hk,lo,hi⟩ := scaled_window (by omega : 1 ≤ 48*r) big
  have hb : 4 ≤ 2*k := by omega
  have w : 2^width (2*k) ≤ (K+1)^1 := by
    rw [pow_one]
    exact (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (show 0 < 48*r by omega))).trans lo
  have pos : 0 < Fintype.card (Site K (2*k)) := by
    rw [site_card]
    unfold perGroup nodes cap
    positivity
  refine ⟨2*k,hb,small_side pos h hr hcr (thin_size (by omega) lo),?_⟩
  have bound : rate ε ≤ lowerConst r * cost K (2*k) := by
    simpa only [lowerConst, Nat.cast_one, show (8*(1:ℝ)+2) = 10 by norm_num] using
      (rate_band (by decide : 1 ≤ 1) hb h w hi).2
  intro t lt alg
  exact force_all h (by omega) (by
    have : (t:ℝ) < cost K (2*k) := lt_of_mul_lt_mul_left
      (lt_of_lt_of_le lt bound) (by unfold lowerConst; positivity)
    exact_mod_cast this) alg

theorem upper_queries [Nonempty I] [Nonempty J] [DecidableEq I]
    (h : Accuracy K ε) (hc : c ≤ C) (hC : 1 ≤ C) (big : 2^width 4 ≤ K+1)
    (m : fits c ε (Fintype.card I)) (n : fits c ε (Fintype.card J)) :
    ∃ tree : Plan I J, ∀ A : Game I J, Data A →
      Solves A ε (play A tree).1 ∧ ((play A tree).2:ℝ) ≤ upperConst C * rate ε := by
  obtain ⟨M,k,hk,win,eq,mk,lim⟩ := large_dimension h big hC
  have ep := (eps_bounds h).1
  have conv : ∀ n : ℕ, 0 < n → fits c ε n → n ≤ (M+1)^50 := by
    intro z hz f
    have p : (z:ℝ) ≤ (1/ε)^C := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
      exact f.trans (mul_le_mul_of_nonneg_right hc (by linarith [log_room h]))
    exact_mod_cast p.trans lim
  obtain ⟨tree,ht⟩ := wide_upper hk win h (conv _ Fintype.card_pos m) (conv _ Fintype.card_pos n)
  have lo : 2^width (2*k) ≤ (K+1)^(9*C) := win.1.trans eq.le
  have b := (rate_band (by omega : 1 ≤ 9*C) (by omega : 4 ≤ 2*k) h lo (mk.trans win.2)).1
  refine ⟨tree,fun A data => ⟨(ht A data).1,?_⟩⟩
  have p : ((play A tree).2:ℝ) ≤ 4294967296*64*(cost K (2*k):ℝ) := by
    exact_mod_cast (ht A data).2
  refine p.trans ?_
  unfold upperConst
  push_cast at b ⊢
  linarith only [b]

#print axioms force_all
#print axioms small_side
#print axioms lower_queries
#print axioms upper_queries
end H6.Bounds

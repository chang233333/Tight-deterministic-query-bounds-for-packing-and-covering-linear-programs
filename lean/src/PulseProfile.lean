import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! All times in a block have the same expectation under one mixture. -/
noncomputable section
namespace H6.Pulse
open Finset

def invH (p σ : ℝ) (l k : ℕ) := if k < l then max (p^k) σ else 1
def amp (p σ : ℝ) (l t k : ℕ) :=
  if t ≤ k then p^(k-t) / invH p σ l k else 0
def wt (p σ : ℝ) (l k : ℕ) :=
  if k < l then (1-p) * invH p σ l k else 1
def mass (p σ : ℝ) (l : ℕ) := ∑ k ∈ range (l+1), wt p σ l k

variable {p σ d : ℝ} {l t k : ℕ}

theorem invH_pos (hp : 0 < p) (σ : ℝ) (l k : ℕ) :
    0 < invH p σ l k := by
  unfold invH
  split
  · exact lt_of_lt_of_le (pow_pos hp k) (le_max_left _ _)
  · exact zero_lt_one

theorem amp_pos (hp : 0 < p) (σ : ℝ) (l : ℕ) (ht : t ≤ k) :
    0 < amp p σ l t k := by
  rw [amp, if_pos ht]
  exact div_pos (pow_pos hp _) (invH_pos hp _ _ _)

theorem amp_nonneg (hp : 0 < p) (σ : ℝ) (l t k : ℕ) :
    0 ≤ amp p σ l t k := by
  by_cases h : t ≤ k
  · exact (amp_pos hp σ l h).le
  · simp [amp, h]

theorem amp_endpoints (hp : 0 < p) (hp' : p < 1) (σ : ℝ) (hk : k ≤ l) :
    amp p σ l 0 k ≤ 1 ∧ amp p σ l l k ≤ 1 := by
  rcases hk.eq_or_lt with h|h
  · subst k
    simp [amp, invH, pow_le_one₀ hp.le hp'.le]
  · constructor
    · simp only [amp, Nat.zero_le, if_true, Nat.sub_zero]
      rw [div_le_iff₀ (invH_pos hp σ l k), one_mul, invH, if_pos h]
      exact le_max_left _ _
    · simp [amp, not_le.mpr h]

theorem amp_step (hp : (d+1)*p = d) (ht : t < k) (σ : ℝ) (l : ℕ) :
    d * amp p σ l (t+1) k = (d+1) * amp p σ l t k := by
  have he : k-t = k-(t+1)+1 := by omega
  rw [amp, if_pos (by omega : t + 1 ≤ k), amp, if_pos ht.le, he, pow_succ]
  calc
    _ = ((d+1)*p)*(p^(k-(t+1))/invH p σ l k) := by rw [hp]
    _ = _ := by ring

theorem wt_pos (hp : 0 < p) (hp' : p < 1) (σ : ℝ) (l k : ℕ) :
    0 < wt p σ l k := by
  unfold wt
  split
  · exact mul_pos (sub_pos.mpr hp') (invH_pos hp _ _ _)
  · exact zero_lt_one

theorem wt_step (hp : 0 < p) (σ : ℝ) (ht : t < l) (k : ℕ) :
    wt p σ l k * amp p σ l t k =
      p * (wt p σ l k * amp p σ l (t+1) k) + if k = t then 1-p else 0 := by
  rcases lt_trichotomy k t with h|h|h
  · simp [amp, not_le.mpr h, show ¬ t+1 ≤ k by omega, h.ne]
  · subst k
    have hh := invH_pos hp σ l t
    simp only [amp, le_refl, if_true, Nat.sub_self, pow_zero, Nat.not_succ_le_self,
      if_false, wt, if_pos ht, mul_zero, zero_add]
    field_simp
  · have he : k-t = k-(t+1)+1 := by omega
    rw [amp, if_pos h.le, he, pow_succ, amp, if_pos (by omega : t+1 ≤ k), if_neg h.ne']
    ring

theorem flat (hp : 0 < p) (σ : ℝ) (ht : t ≤ l) :
    ∑ k ∈ range (l+1), wt p σ l k * amp p σ l t k = 1 := by
  induction ht using Nat.decreasingInduction with
  | self =>
    rw [sum_range_succ]
    have hz : ∑ k ∈ range l, wt p σ l k * amp p σ l l k = 0 := by
      apply sum_eq_zero
      intro k hk
      simp [amp, not_le.mpr (mem_range.mp hk)]
    rw [hz]
    simp [amp, invH, wt]
  | of_succ t ht ih =>
    simp_rw [wt_step hp σ ht]
    rw [sum_add_distrib, ← mul_sum, ih, sum_ite_eq', if_pos (mem_range.mpr (by omega))]
    ring

theorem geom (p : ℝ) (l : ℕ) :
    (1-p) * ∑ k ∈ range l, p^k = 1-p^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem mass_between (hp : 0 < p) (hp' : p < 1) (hs : 0 ≤ σ)
    (hl : (1-p)*l*σ ≤ 2) :
    1 ≤ mass p σ l ∧ mass p σ l ≤ 4 := by
  unfold mass
  rw [sum_range_succ, show wt p σ l l = 1 by simp [wt]]
  constructor
  · exact le_add_of_nonneg_left (sum_nonneg fun k _ => (wt_pos hp hp' σ l k).le)
  · have h : ∑ k ∈ range l, wt p σ l k ≤
        ∑ k ∈ range l, (1-p)*(p^k+σ) := by
      refine sum_le_sum fun k hk => ?_
      rw [wt, if_pos (mem_range.mp hk), invH, if_pos (mem_range.mp hk)]
      exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right hs)
        (le_add_of_nonneg_left (pow_pos hp k).le)) (sub_nonneg.mpr hp'.le)
    rw [← mul_sum, sum_add_distrib, mul_add, geom, sum_const, card_range, nsmul_eq_mul] at h
    nlinarith [pow_pos hp l]

theorem mixture (hp : 0 < p) (σ : ℝ) (ht : t ≤ l) :
    ∑ k ∈ range (l+1), wt p σ l k / mass p σ l * amp p σ l t k =
      1 / mass p σ l := by
  simp_rw [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul, flat hp σ ht]

#print axioms invH_pos
#print axioms amp_pos
#print axioms amp_nonneg
#print axioms amp_endpoints
#print axioms amp_step
#print axioms wt_pos
#print axioms wt_step
#print axioms flat
#print axioms geom
#print axioms mass_between
#print axioms mixture
end H6.Pulse

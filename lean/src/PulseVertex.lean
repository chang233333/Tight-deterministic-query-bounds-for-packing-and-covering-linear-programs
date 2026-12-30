import PulseProfile
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A direction in a box orthogonal to all actual past queries with
a quantitative lower bound on the number of upper endpoints. -/
noncomputable section
namespace H6.Pulse
open Finset

variable {I R : Type} [Fintype R]

theorem kernelOn (S : Finset I) (Q : R → I → ℝ) (h : Fintype.card R < S.card) :
    ∃ g : I → ℝ, (∀ i, i ∉ S → g i = 0) ∧
      (∀ t, ∑ i ∈ S, g i * Q t i = 0) ∧ ∃ i ∈ S, g i ≠ 0 := by
  classical
  let f : ↥S → R → ℝ := fun i t => Q t i
  have hn : ¬LinearIndependent ℝ f := by
    intro hi
    have hl := hi.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe] at hl
    exact (not_le.mpr h) hl
  obtain ⟨v,hv,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let g := fun x => if h' : x ∈ S then v ⟨x,h'⟩ else 0
  refine ⟨g, fun x hx => by simp [g,hx], ?_, i, i.2, by simpa [g,i.2] using hi⟩
  intro t
  rw [← sum_finset_coe]
  have ht := congrFun hv t
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, g] using ht

def inner (S : Finset I) (B A : ℝ) (x : I → ℝ) :=
  S.filter fun i => -B < x i ∧ x i < A

def stepTo (B A x g : ℝ) :=
  if 0 < g then (A-x)/g else (x+B)/(-g)

theorem boundary {B A x g : ℝ} (hl : -B < x) (hr : x < A) (hg : g ≠ 0) :
    0 < stepTo B A x g ∧
    (∀ u₀ : ℝ, 0 ≤ u₀ → u₀ ≤ stepTo B A x g →
      -B ≤ x + u₀*g ∧ x + u₀*g ≤ A) ∧
    (x + stepTo B A x g*g = A ∨ x + stepTo B A x g*g = -B) := by
  unfold stepTo
  rcases lt_or_gt_of_ne hg with h|h
  · rw [if_neg (not_lt.mpr h.le)]
    have hn := neg_pos.mpr h
    refine ⟨div_pos (by linarith) hn, ?_, Or.inr ?_⟩
    · intro u hu he
      rw [le_div_iff₀ hn] at he
      constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hu h.le]
    · field_simp
      ring
  · rw [if_pos h]
    refine ⟨div_pos (by linarith) h, ?_, Or.inl ?_⟩
    · intro u hu he
      rw [le_div_iff₀ h] at he
      constructor <;> nlinarith [mul_nonneg hu h.le]
    · field_simp

def inBox (S : Finset I) (Q : R → I → ℝ) (B A : ℝ) (x : I → ℝ) :=
  (∀ i ∈ S, -B ≤ x i ∧ x i ≤ A) ∧
  (∀ i, i ∉ S → x i = 0) ∧ (∀ t, ∑ i ∈ S, x i * Q t i = 0)

theorem pushToEnd (S : Finset I) (Q : R → I → ℝ) {B A : ℝ} {x : I → ℝ}
    (hx : inBox S Q B A x) (h : Fintype.card R < (inner S B A x).card) :
    ∃ y : I → ℝ, inBox S Q B A y ∧ (inner S B A y).card < (inner S B A x).card := by
  classical
  let T := inner S B A x
  obtain ⟨g,hg,hq,i,hi,hn⟩ := kernelOn T Q h
  let U := T.filter fun j => g j ≠ 0
  let f := fun j => stepTo B A (x j) (g j)
  obtain ⟨a,ha,hm⟩ := exists_min_image U f ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  have hat := (mem_filter.mp ha).1
  have hax := (mem_filter.mp hat).2
  have hb := boundary hax.1 hax.2 (mem_filter.mp ha).2
  let y := fun j => x j + f a * g j
  have hxy : ∀ j, j ∉ T → y j = x j := fun j hj => by simp [y, hg j hj]
  have hs : T ⊆ S := filter_subset _ _
  refine ⟨y, ⟨?_, ?_, ?_⟩, card_lt_card ⟨?_, ?_⟩⟩
  · intro j hj
    by_cases hz : g j = 0
    · simpa [y,hz] using hx.1 j hj
    have ht : j ∈ T := Classical.byContradiction fun ht => hz (hg j ht)
    have hxt := (mem_filter.mp ht).2
    exact (boundary hxt.1 hxt.2 hz).2.1 (f a) hb.1.le (hm j (mem_filter.mpr ⟨ht,hz⟩))
  · intro j hj
    rw [hxy j (fun ht => hj (hs ht)), hx.2.1 j hj]
  · intro t
    have ht : ∑ j ∈ S, g j * Q t j = 0 := by
      rw [← sum_subset hs (fun j _ hj => by simp [hg j hj]), hq t]
    simp only [y, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, ht, hx.2.2 t, mul_zero, add_zero]
  · intro j hj
    by_contra hno
    have hy := (mem_filter.mp hj).2
    rw [hxy j hno] at hy
    exact hno (mem_filter.mpr ⟨(mem_filter.mp hj).1,hy⟩)
  · intro hback
    have he := (mem_filter.mp (hback hat)).2
    rcases hb.2.2 with r|r
    · exact (ne_of_lt he.2) r
    · exact (ne_of_gt he.1) r

theorem existsSmallInner (S : Finset I) (Q : R → I → ℝ) {B A : ℝ} (hb : 0 < B)
    (ha : 0 < A) :
    ∃ x : I → ℝ, inBox S Q B A x ∧ (inner S B A x).card ≤ Fintype.card R := by
  classical
  let P : ℕ → Prop := fun n => ∃ x, inBox S Q B A x ∧ (inner S B A x).card = n
  have h : ∃ n, P n := by
    refine ⟨_,fun _ => 0,⟨fun _ _ => ⟨neg_nonpos.mpr hb.le,ha.le⟩, fun _ _ => rfl,
      fun _ => by simp⟩,rfl⟩
  obtain ⟨x,hx,hcard⟩ := Nat.find_spec h
  refine ⟨x,hx,?_⟩
  by_contra hn
  have he := lt_of_not_ge hn
  obtain ⟨y,hy,hl⟩ := pushToEnd S Q hx he
  rw [hcard] at hl
  exact Nat.find_min h hl ⟨y,hy,rfl⟩

def upper (S : Finset I) (A : ℝ) (x : I → ℝ) := S.filter fun i => x i = A

theorem countUpper (S : Finset I) {B A : ℝ}
    {x : I → ℝ} (hx : ∀ i ∈ S, -B ≤ x i ∧ x i ≤ A) (hz : ∑ i ∈ S, x i = 0) :
    B * S.card ≤ (A+B)*((upper S A x).card + ((inner S B A x).card : ℝ)) := by
  have hp : ∀ i ∈ S, x i+B ≤ (A+B)*((if x i=A then 1 else 0 : ℝ) +
      (if -B < x i ∧ x i < A then 1 else 0 : ℝ)) := by
    intro i hi
    obtain ⟨h,h'⟩ := hx i hi
    split_ifs with h1 h2 h3
    · linarith
    · linarith
    · linarith
    · have he : x i < A := lt_of_le_of_ne h' h1
      have hl : ¬ -B < x i := fun ht => h3 ⟨ht,he⟩
      linarith
  have hs := sum_le_sum hp
  rw [sum_add_distrib, hz, zero_add, sum_const, nsmul_eq_mul, mul_comm, ← mul_sum,
      sum_add_distrib, sum_boole, sum_boole] at hs
  exact hs

theorem chooseBox (S : Finset I) (Q : R → I → ℝ) {B A : ℝ} (hb : 0 < B)
    (ha : 0 < A) :
    ∃ x : I → ℝ, inBox S Q B A x ∧ (∑ i ∈ S, x i = 0) ∧
      S.card / (1 + A/B) - (Fintype.card R + 1 : ℝ) ≤ (upper S A x).card := by
  let Q' : Option R → I → ℝ := fun t => Option.elim t (fun _ => 1) Q
  obtain ⟨x,hx,hi⟩ := existsSmallInner S Q' hb ha
  have hz : ∑ i ∈ S, x i = 0 := by simpa [Q'] using hx.2.2 none
  refine ⟨x,⟨hx.1,hx.2.1,fun t => hx.2.2 (some t)⟩,hz,?_⟩
  have hl := countUpper S hx.1 hz
  rw [Fintype.card_option] at hi
  have hle : ((inner S B A x).card : ℝ) ≤ (Fintype.card R : ℝ) + 1 := by exact_mod_cast hi
  have hfac : 1 + A/B = (A+B)/B := by field_simp; ring
  rw [hfac, div_div_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < A+B)]
  nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ A+B)]

#print axioms kernelOn
#print axioms boundary
#print axioms pushToEnd
#print axioms existsSmallInner
#print axioms countUpper
#print axioms chooseBox
end H6.Pulse

import MirrorVector
import Mathlib.Data.Finset.Powerset

/-! Exact water level for a correction, using only local x and z. -/
noncomputable section
namespace H6.Mirror
open Finset Pulse
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Game I J} {c : Config}

variable [DecidableEq I] [Nonempty I] {x z : I → ℝ}

def coeff (x : I → ℝ) (S : Finset I) := ∑ i, if i ∈ S then x i else 0
def offset (x z : I → ℝ) (S : Finset I) := ∑ i, if i ∈ S then 0 else x i * z i
def root (x z : I → ℝ) (S : Finset I) := (2 - offset x z S) / coeff x S
def capped (x z : I → ℝ) (b : ℝ) := dot x (fun i => min (z i) b)

def nonemptySets (I : Type) [Fintype I] [DecidableEq I] :=
  (univ : Finset I).powerset.erase ∅

theorem has_univ : (univ : Finset I) ∈ nonemptySets I :=
  mem_erase.mpr ⟨univ_nonempty.ne_empty,mem_powerset.mpr (Subset.rfl)⟩

def level (x z : I → ℝ) : ℝ :=
  ((nonemptySets I).image (root x z)).max'
    (show ((nonemptySets I).image (root x z)).Nonempty from
      ⟨_,mem_image_of_mem _ has_univ⟩)

def alpha (x z : I → ℝ) : ℝ := (level x z)⁻¹

omit [Nonempty I] in
theorem coeff_pos (px : Pos x) {S : Finset I} (hs : S ∈ nonemptySets I) :
    0 < coeff x S := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1
  apply lt_of_lt_of_le (px i)
  have lo : NN (fun j => if j ∈ S then x j else 0) := fun j => by
    by_cases hj : j ∈ S <;> simp [hj,(px j).le]
  simpa [hi,coeff,mass] using single lo i

omit [Nonempty I] in
theorem line (x z : I → ℝ) (b : ℝ) (S : Finset I) :
    offset x z S + b * coeff x S =
      dot x (fun i => if i ∈ S then b else z i) := by
  unfold offset coeff dot
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi,mul_comm]

theorem level_pos (px : Pos x) (z : I → ℝ) : 0 < level x z := by
  have h : root x z univ ≤ level x z :=
    le_max' _ _ (mem_image_of_mem _ has_univ)
  apply lt_of_lt_of_le _ h
  unfold root
  apply div_pos _ (coeff_pos px has_univ)
  simp [offset]

theorem level_exact (px : Pos x) (h : 2 < dot x z) :
    capped x z (level x z) = 2 := by
  let b := level x z
  have bind : ∃ S ∈ nonemptySets I, root x z S = b :=
    mem_image.mp (max'_mem ((nonemptySets I).image (root x z)) _)
  obtain ⟨S,hs,eq⟩ := bind
  apply le_antisymm
  · have tight : offset x z S + b * coeff x S = 2 := by
      have hh := (div_eq_iff (coeff_pos px hs).ne').mp eq
      linarith
    rw [← tight,line]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by by_cases hi : i ∈ S <;> simp [hi,b]) (px i).le
  · let T := univ.filter (fun i => b ≤ z i)
    have act : capped x z b = offset x z T + b * coeff x T := by
      rw [line]
      unfold capped
      have eqv : (fun i => min (z i) b) = fun i => if i ∈ T then b else z i := by
        funext i
        by_cases e : b ≤ z i
        · simp [T,e,min_eq_right e]
        simp [T,e,min_eq_left (le_of_not_ge e)]
      rw [eqv]
    change 2 ≤ capped x z b
    rw [act]
    by_cases empty : T = ∅
    · rw [empty]
      simpa [coeff,offset,dot] using h.le
    have ht : T ∈ nonemptySets I := mem_erase.mpr ⟨empty,mem_powerset.mpr (subset_univ _)⟩
    have hb : root x z T ≤ b := le_max' _ _ (mem_image_of_mem _ ht)
    have le := (div_le_iff₀ (coeff_pos px ht)).mp hb
    linarith

theorem bracket {b z : ℝ} (pb : 0 < b) (pz : 0 ≤ z) :
    min z b / 2 ≤ z / (1+b⁻¹*z) ∧ z / (1+b⁻¹*z) ≤ min z b := by
  have pr : 0 < 1+b⁻¹*z := by positivity
  have eq : z / (1+b⁻¹*z) = z*b/(b+z) := by field_simp
  have p : 0 < b+z := by positivity
  rw [eq,le_div_iff₀ p,div_le_iff₀ p]
  rcases le_total z b with le|le
  · rw [min_eq_left le]
    constructor <;> nlinarith
  rw [min_eq_right le]
  constructor <;> nlinarith

def shrink (x z : I → ℝ) (a : ℝ) : I → ℝ := fun i => x i / (1+a*z i)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem shrink_pos (px : Pos x) (nz : NN z) {a : ℝ} (pa : 0 < a) :
    Pos (shrink x z a) := fun i =>
  div_pos (px i) (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg pa.le (nz i)))

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem shrink_le (px : Pos x) (nz : NN z) {a : ℝ} (pa : 0 < a) (i : I) :
    shrink x z a i ≤ x i := by
  apply div_le_self (px i).le
  exact le_add_of_nonneg_right (mul_nonneg pa.le (nz i))

theorem correction (px : Pos x) (nz : NN z) (large : 2 < dot x z) :
    0 < alpha x z ∧
    1 ≤ dot (shrink x z (alpha x z)) z ∧
    dot (shrink x z (alpha x z)) z ≤ 2 ∧
    mass (shrink x z (alpha x z)) + alpha x z ≤ mass x := by
  let a := alpha x z
  have pb := level_pos px z
  have pa : 0 < a := inv_pos.mpr pb
  let f := shrink x z a
  have lo : (∑ i, x i * min (z i) (level x z)) ≤ 2 * dot f z := by
    unfold dot
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (bracket pb (nz i)).1 (px i).le
    change _ ≤ 2 * (x i / (1 + (level x z)⁻¹ * z i) * z i)
    rw [div_mul_eq_mul_div,mul_div_assoc]
    linarith
  have hi : dot f z ≤ (∑ i, x i * min (z i) (level x z)) := by
    apply sum_le_sum
    intro i _
    change x i / (1 + (level x z)⁻¹ * z i) * z i ≤ _
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (bracket pb (nz i)).2 (px i).le
  have hit := level_exact px large
  unfold capped dot at hit
  have paid : 1 ≤ dot f z := by linarith only [lo,hit]
  refine ⟨pa,paid,hi.trans hit.le,?_⟩
  have eq : mass f + a * dot f z = mass x := by
    unfold mass dot
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have nz' : 0 < 1 + a*z i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg pa.le (nz i))
    change x i / (1+a*z i) + a*(x i / (1+a*z i) * z i) = x i
    field_simp
    ring
  change mass f + a ≤ mass x
  linarith [mul_le_mul_of_nonneg_left paid pa.le]

#print axioms has_univ
#print axioms coeff_pos
#print axioms line
#print axioms level_pos
#print axioms level_exact
#print axioms bracket
#print axioms shrink_pos
#print axioms shrink_le
#print axioms correction
end H6.Mirror

import MirrorScalar
import PulseGame
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Notation for real vectors. No bound on entries, and no column
positivity beyond nonnegativity. -/
noncomputable section
namespace H6.Mirror
open Finset Pulse

variable {I J : Type} [Fintype I] [Fintype J]

def mass (x : I → ℝ) : ℝ := ∑ i, x i
def NN (x : I → ℝ) := ∀ i, 0 ≤ x i
def Pos (x : I → ℝ) := ∀ i, 0 < x i
def size (I : Type) [Fintype I] : ℝ := Fintype.card I
def sumRow (A : Game I J) := right A (fun _ => 1)
structure Data (A : Game I J) : Prop where
  nn : ∀ i j, 0 ≤ A i j
  row : ∀ i, 0 < sumRow A i

structure Config where
  r : ℝ
  η : ℝ
  q : ℕ
  large : 4 ≤ r
  pos : 0 < η
  cap : η * r^2 ≤ 1/32

def degree (c : Config) := c.q + 1
def Fits (c : Config) (J : Type) [Fintype J] := size J ≤ c.r^c.q

variable {c : Config} {A : Game I J} {x y : I → ℝ}

theorem Config.rpos (c : Config) : 0 < c.r := by linarith [c.large]
theorem Config.one (c : Config) : 1 ≤ c.r^2 := by nlinarith [c.large]
theorem Config.small (c : Config) : c.η ≤ 1/16 := by
  have := mul_le_mul_of_nonneg_left c.one c.pos.le
  linarith [c.cap]

theorem size_one (I : Type) [Fintype I] [Nonempty I] : 1 ≤ size I := by
  unfold size
  exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)

theorem size_pos (I : Type) [Fintype I] [Nonempty I] : 0 < size I :=
  lt_of_lt_of_le (by norm_num) (size_one I)

omit [Fintype I] in
theorem Pos.nn (p : Pos x) : NN x := fun i => (p i).le

theorem mass_const (c : ℝ) : mass (fun _ : I => c) = size I * c := by
  simp [mass,size]

theorem mass_le (h : ∀ i, x i ≤ y i) : mass x ≤ mass y :=
  sum_le_sum fun i _ => h i

theorem mass_pos [Nonempty I] (p : Pos x) : 0 < mass x :=
  sum_pos (fun i _ => p i) univ_nonempty

theorem mass_nn (p : NN x) : 0 ≤ mass x :=
  sum_nonneg (fun i _ => p i)

theorem single (p : NN x) (i : I) : x i ≤ mass x :=
  single_le_sum (f:=x) (fun j _ => p j) (mem_univ i)

theorem mass_scale (a : ℝ) (x : I → ℝ) :
    mass (fun i => a * x i) = a * mass x := by simp [mass,mul_sum]

theorem mass_add (x y : I → ℝ) (a : ℝ) :
    mass (fun i => x i + a * y i) = mass x + a * mass y := by
  simp [mass,mul_sum,sum_add_distrib]

theorem dot_nn (a : NN x) (b : NN y) : 0 ≤ dot x y :=
  sum_nonneg fun i _ => mul_nonneg (a i) (b i)

theorem dot_le {z : I → ℝ} (a : NN z) (b : ∀ i, x i ≤ y i) :
    dot x z ≤ dot y z :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (b i) (a i)

theorem dot_scl (a : ℝ) (x y : I → ℝ) :
    dot (fun i => a*x i) y = a * dot x y := by
  rw [dot_flip,dot_scale,dot_flip]

theorem dot_acc (x y z : I → ℝ) (a : ℝ) :
    dot (fun i => x i + a*y i) z = dot x z + a*dot y z := by
  rw [dot_flip,dot_add,dot_scale,dot_flip z x,dot_flip z y]

omit [Fintype J] in
theorem left_acc (A : Game I J) (x y : I → ℝ) (a : ℝ) (j : J) :
    left A (fun i => x i + a*y i) j = left A x j + a*left A y j :=
  dot_acc _ _ _ _

omit [Fintype I] in
theorem right_acc (A : Game I J) (x y : J → ℝ) (a : ℝ) (i : I) :
    right A (fun j => x j + a*y j) i = right A x i + a*right A y i :=
  dot_acc _ _ _ _

theorem load_nn (data : Data A) (p : NN x) : NN (left A x) :=
  fun j => dot_nn p (fun i => data.nn i j)

omit [Fintype I] in
theorem pay_nn {z : J → ℝ} (data : Data A) (p : NN z) : NN (right A z) :=
  fun i => dot_nn p (data.nn i)

theorem load_le (data : Data A) (h : ∀ i, x i ≤ y i) (j : J) :
    left A x j ≤ left A y j := dot_le (fun i => data.nn i j) h

theorem load_scl (data : Data A) (a : ℝ) (h : ∀ i, x i ≤ a*y i) (j : J) :
    left A x j ≤ a*left A y j := by
  rw [← show left A (fun i => a*y i) j = a*left A y j from dot_scl _ _ _]
  exact load_le data h j

theorem load_sum (A : Game I J) (x : I → ℝ) :
    mass (left A x) = dot x (sumRow A) := by
  rw [sumRow,← exchange]
  simp [mass,dot]

/-- Weighted Cauchy, also when the total weight vanishes. -/
theorem variance {w : I → ℝ} (a : NN w) (f : I → ℝ) :
    (dot w f)^2 ≤ mass w * dot w (fun i => f i ^ 2) := by
  by_cases h : 0 < mass w
  · have z : 0 ≤ ∑ i, w i * (mass w * f i - dot w f)^2 :=
      sum_nonneg fun i _ => mul_nonneg (a i) (sq_nonneg _)
    have e (i : I) : w i * (mass w * f i - dot w f)^2 =
        mass w ^ 2 * (w i * f i ^ 2) -
        2 * mass w * dot w f * (w i * f i) +
        dot w f ^ 2 * w i := by ring
    simp_rw [e] at z
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at z
    apply le_of_mul_le_mul_left _ h
    unfold dot mass at *
    nlinarith only [z]
  have wz : w = fun _ => 0 := funext fun i => le_antisymm
    ((single a i).trans (le_of_not_gt h)) (a i)
  simp [wz,dot,mass]

#print axioms Config.rpos
#print axioms Config.one
#print axioms Config.small
#print axioms size_one
#print axioms size_pos
#print axioms Pos.nn
#print axioms mass_const
#print axioms mass_le
#print axioms mass_pos
#print axioms mass_nn
#print axioms single
#print axioms mass_scale
#print axioms mass_add
#print axioms dot_nn
#print axioms dot_le
#print axioms dot_scl
#print axioms dot_acc
#print axioms left_acc
#print axioms right_acc
#print axioms load_nn
#print axioms pay_nn
#print axioms load_le
#print axioms load_scl
#print axioms load_sum
#print axioms variance
end H6.Mirror

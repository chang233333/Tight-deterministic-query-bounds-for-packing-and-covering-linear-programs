import PulseBlock

/-! The deterministic query model, a prefix fixed point, and the actual
two-output gap. There is no assumption that the output lies in a span. -/
noncomputable section
namespace H6.Pulse
open Finset

abbrev Game (I J : Type) := I → J → ℝ
abbrev Script (I J : Type) := ℕ → ((I → ℝ) × (J → ℝ))
def Positive {I J : Type} (A : Game I J) := ∀ i j, 0 < A i j

variable {I J : Type} [Fintype I] [Fintype J]

def dot (x y : I → ℝ) := ∑ i, x i * y i
def Pr (x : I → ℝ) := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1
def left (A : Game I J) (x : I → ℝ) (j : J) := dot x (fun i => A i j)
def right (A : Game I J) (y : J → ℝ) (i : I) := dot y (A i)

theorem dot_flip (x y : I → ℝ) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_add (w x y : I → ℝ) :
    dot w (fun i => x i + y i) = dot w x + dot w y := by
  simp only [dot, mul_add, sum_add_distrib]

theorem dot_sub (w x y : I → ℝ) :
    dot w (fun i => x i - y i) = dot w x - dot w y := by
  simp only [dot, mul_sub, sum_sub_distrib]

theorem dot_const (w : I → ℝ) (hw : Pr w) (c : ℝ) : dot w (fun _ => c) = c := by
  rw [dot, ← sum_mul, hw.2, one_mul]

theorem dot_scale (w x : I → ℝ) (c : ℝ) :
    dot w (fun i => c * x i) = c * dot w x := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem dot_mul (w x : I → ℝ) (c : ℝ) :
    dot w (fun i => x i * c) = dot w x * c := by
  simp only [dot, mul_assoc, sum_mul]

theorem dot_sum {α : Type} (w : I → ℝ) (f : α → I → ℝ) (S : Finset α) :
    dot w (fun i => ∑ a ∈ S, f a i) = ∑ a ∈ S, dot w (f a) := by
  unfold dot
  simp_rw [mul_sum]
  exact sum_comm

theorem dot_one (x : I → ℝ) (hx : Pr x) (g : I → ℝ) {a : ℝ}
    (h : ∀ i, g i ≤ a) : dot x g ≤ a := by
  calc
    _ ≤ dot x (fun _ => a) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx.1 i)
    _ = _ := dot_const _ hx _

theorem exchange (A : Game I J) (x : I → ℝ) (y : J → ℝ) :
    dot y (left A x) = dot x (right A y) := by
  simp only [left,right,dot,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- If the left certificate sees only the final hidden signal while
the right certificate is flat, an actual pair of coordinates violates the target. -/
theorem gap (A : Game I J) {x u : I → ℝ} {y v h : J → ℝ} {B L α ε : ℝ}
    (hx : Pr x) (hu : Pr u) (hy : Pr y) (hv : Pr v)
    (hL : ∀ j, left A x j = B + α * h j)
    (hR : ∀ i, right A y i = L)
    (hidden : dot v h = 0) (he : (1+ε)*B < L) :
    ∃ i j, (1+ε) * right A v i < left A u j := by
  have low : dot x (right A v) = B := by
    rw [← exchange, funext hL, dot_add, dot_const _ hv, dot_scale, hidden]
    ring
  have high : dot y (left A u) = L := by
    rw [exchange, funext hR, dot_const _ hu]
  by_contra hn
  have h1 : ∀ i, L ≤ (1+ε)*right A v i := by
    intro i
    rw [← high]
    exact dot_one y hy _ fun j => le_of_not_gt (fun hj => hn ⟨i,j,hj⟩)
  have h2 : dot x (fun _ => L) ≤ dot x (fun i => (1+ε)*right A v i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hx.1 i)
  rw [dot_const _ hx, dot_scale, low] at h2
  exact not_le.mpr he h2

def response (A : Game I J) (q : (I → ℝ) × (J → ℝ)) :=
  (left A q.1, right A q.2)

/-- A strategy evaluated on each full matrix. Answers in earlier
positions are its only source of information about the matrix. -/
structure Protocol (I J : Type) [Fintype I] [Fintype J] (last : ℕ) where
  ask : Game I J → Script I J
  valid : ∀ A, Positive A → Pr (ask A last).1 ∧ Pr (ask A last).2
  causal : ∀ A B, Positive A → Positive B → ∀ t ≤ last,
    (∀ q < t, response A (ask A q) = response B (ask A q)) →
      ask A t = ask B t

def LocalAnswers (make : Script I J → Game I J) (last : ℕ) :=
  ∀ X Y : Script I J, ∀ t < last, (∀ q ≤ t, X q = Y q) →
    response (make X) (X t) = response (make Y) (X t)

/-- A transcript agreeing with a single completed matrix on all
queries and the final output. The construction needs no continuity. -/
theorem fixedRun {last : ℕ} (P : Protocol I J last) (make : Script I J → Game I J)
    (pos : ∀ X, Positive (make X)) (hl : LocalAnswers make last) :
    ∃ X : Script I J, ∀ t ≤ last, X t = P.ask (make X) t := by
  have step : ∀ s ≤ last+1, ∃ X, ∀ t < s, X t = P.ask (make X) t := by
    intro s
    induction s with
    | zero => exact fun _ => ⟨fun _ => (0,0),fun _ ht => False.elim (Nat.not_lt_zero _ ht)⟩
    | succ s ih =>
      intro hs
      obtain ⟨X,hX⟩ := ih (by omega)
      let Y : Script I J := fun i => if i=s then P.ask (make X) s else X i
      have hy : ∀ t < s, X t = Y t := fun t ht => by simp [Y, ht.ne]
      refine ⟨Y,?_⟩
      intro t ht
      have hxy : Y t = P.ask (make X) t := by
        rcases (Nat.lt_succ_iff.mp ht).eq_or_lt with h|h
        · subst t; simp [Y]
        · rw [← hy t h,hX t h]
      rw [hxy]
      apply P.causal _ _ (pos X) (pos Y) t (by omega)
      intro q hq
      rw [← hX q (by omega)]
      exact hl X Y q (by omega) fun j hj => hy j (by omega)
  obtain ⟨X,hX⟩ := step (last+1) le_rfl
  exact ⟨X, fun t ht => hX t (by omega)⟩

#print axioms dot_flip
#print axioms dot_add
#print axioms dot_sub
#print axioms dot_const
#print axioms dot_scale
#print axioms dot_mul
#print axioms dot_sum
#print axioms dot_one
#print axioms exchange
#print axioms gap
#print axioms fixedRun
end H6.Pulse

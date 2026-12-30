import MirrorVector

/-! Regular step, including the full prediction remainder. -/
noncomputable section
namespace H6.Mirror
open Finset Pulse
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Game I J} {c : Config}

def signal (c : Config) (s : I → ℝ) := fun i => c.η*(1-s i)
def value (c : Config) (g : J → ℝ) := fun j => c.η*(g j-1)
def update (x s : I → ℝ) := fun i => x i * rate (s i)
def predict (c : Config) (x : I → ℝ) (s : I → ℝ) := update x (signal c s)
def price (c : Config) (y : J → ℝ) (g : J → ℝ) := update y (value c g)
def err (y h : J → ℝ) := fun j => y j * (rate (h j)-1)^2

variable {x s : I → ℝ} {y h : J → ℝ}

omit [Fintype I] in
theorem signal_bound (c : Config) (nn : NN s) (i : I) :
    signal c s i ≤ c.η := by
  unfold signal
  nlinarith [c.pos,nn i]

omit [Fintype I] in
theorem predict_pos (c : Config) (px : Pos x) (nn : NN s) :
    Pos (predict c x s) := fun i =>
  mul_pos (px i) (rate_pos ((signal_bound c nn i).trans c.small))

omit [Fintype I] in
theorem predict_le (c : Config) (px : Pos x) (nn : NN s) (i : I) :
    predict c x s i ≤ 3/2*x i := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (rate_le ((signal_bound c nn i).trans c.small)) (px i).le

def Regular (c : Config) (g : J → ℝ) : Prop := ∀ j, g j ≤ c.r^2
def Bounded (h : J → ℝ) : Prop := ∀ j, -(1/16) ≤ h j ∧ h j ≤ 1/16

theorem price_budget (data : Data A) (px : Pos x) (nn : NN s)
    (good : Regular c (left A x)) (j : J) :
    c.η * left A (predict c x s) j ≤ 3/64 := by
  have le := load_scl data (3/2) (predict_le c px nn) j
  have bound := mul_le_mul_of_nonneg_left (good j) c.pos.le
  linarith [c.cap,mul_le_mul_of_nonneg_left le c.pos.le]

theorem bounded (data : Data A) (px : Pos x) (nn : NN s)
    (good : Regular c (left A x)) :
    Bounded (value c (left A (predict c x s))) := by
  intro j
  have pos := load_nn data (predict_pos c px nn).nn j
  have lim := price_budget data px nn good j
  unfold value
  constructor <;> linarith [mul_nonneg c.pos.le pos,c.small,c.pos]

omit [Fintype J] in
theorem update_pos (py : Pos y) (bd : Bounded h) : Pos (update y h) :=
  fun j => mul_pos (py j) (rate_pos (bd j).2)

omit [Fintype I] in
theorem row_cost (c : Config) (data : Data A) (px : Pos x)
    (py : Pos y) (bd : Bounded h) (i : I) :
    predict c x (right A (update y h)) i - x i ≤
       predict c x (right A y) i * signal c (right A (update y h)) i +
       2*c.η*predict c x (right A y) i * right A (err y h) i := by
  let S := right A y i
  let T := right A (update y h) i
  let B := right A (err y h) i
  let w := fun j => y j*A i j
  let f := fun j => rate (h j)-1
  have ps : 0 ≤ S := pay_nn data py.nn i
  have pt : 0 ≤ T := pay_nn data (update_pos py bd).nn i
  have pb : 0 ≤ B := pay_nn data (show NN (err y h) from
    fun j => mul_nonneg (py j).le (sq_nonneg _)) i
  have rel : 3/4*S ≤ T := by
    change 3/4*dot y (A i) ≤ dot (update y h) (A i)
    rw [← dot_scl]
    apply dot_le (data.nn i)
    intro j
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (rate_ge (bd j).1 (bd j).2) (py j).le
  have sw : NN w := fun j => mul_nonneg (py j).le (data.nn i j)
  have diff : dot w f = T-S := by
    change _ = dot (update y h) (A i) - dot y (A i)
    unfold dot
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold w f update; ring
  have sq : dot w (fun j => f j ^ 2) = B := by
    change _ = dot (err y h) (A i)
    exact sum_congr rfl fun j _ => by unfold w f err; ring
  have cs := variance sw f
  rw [diff,sq,show mass w = S by rfl] at cs
  have hp := c.pos
  have hl := c.small
  have lo : c.η*S ≤ den (c.η*(1-S))^2 := by
    unfold den
    nlinarith [sq_nonneg (c.η*(1-S))]
  have hi : 3/4*den (c.η*(1-S)) ≤ den (c.η*(1-T)) := by
    unfold den
    linarith [mul_le_mul_of_nonneg_left rel hp.le]
  apply scalar_cost (x:=x i) (s:=c.η*(1-S)) (t:=c.η*(1-T)) (S:=S) (C:=B)
    (px i) (by nlinarith) (by nlinarith) hi hp pb lo
  linarith only [mul_le_mul_of_nonneg_left cs (sq_nonneg c.η)]

omit [Fintype J] in
theorem col_cost {g : J → ℝ} (c : Config) (py : Pos y) (bd : Bounded h)
    (pay : ∀ j, c.η * g j ≤ 3/64) (ng : NN g) (j : J) :
    update y h j - y j + 2*c.η*(err y h j*g j) ≤ update y h j * h j := by
  have low := rate_ge (bd j).1 (bd j).2
  have sq := rate_square (bd j).1 (bd j).2
  have sub : 2*c.η*(err y h j*g j) ≤ update y h j * (h j)^2 / 4 := by
    have pg := ng j
    have pe := c.pos
    have pyj := py j
    have a := mul_le_mul_of_nonneg_left sq
      (show 0 ≤ 2*c.η*y j*g j by positivity)
    have b := mul_le_mul_of_nonneg_right (pay j) (show 0 ≤ 4*y j*(h j)^2 by positivity)
    have d := mul_le_mul_of_nonneg_right low (show 0 ≤ y j*(h j)^2/4 by positivity)
    unfold err update
    linarith only [a,b,d]
  unfold update at *
  linarith only [sub,reserve (y j) (bd j).2]


theorem pairing (c : Config) (A : Game I J) (p : I → ℝ) (w : J → ℝ) :
    dot p (signal c (right A w)) + dot w (value c (left A p)) =
      c.η * (mass p - mass w) := by
  unfold signal value
  rw [dot_scale,dot_scale,dot_sub,dot_sub,exchange]
  rw [show dot p (fun _ => 1) = mass p by simp [dot,mass],
      show dot w (fun _ => 1) = mass w by simp [dot,mass]]
  ring

theorem energy (data : Data A) (px : Pos x) (py : Pos y)
    (good : Regular c (left A x)) :
    let p := predict c x (right A y)
    let w := price c y (left A p)
    let x' := predict c x (right A w)
    mass x' + mass w ≤ mass x + mass y + c.η * (mass p - mass w) := by
  let p := predict c x (right A y)
  let g := left A p
  let h := value c g
  let w := update y h
  let x' := predict c x (right A w)
  let t := signal c (right A w)
  have na := pay_nn data py.nn
  have bd : Bounded h := bounded data px na good
  have gl : NN g := load_nn data (predict_pos c px na).nn
  have sumR : mass x' - mass x ≤ dot p t + 2*c.η * dot p (right A (err y h)) := by
    unfold mass dot
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc (2*c.η)]
    exact row_cost c data px py bd i
  have sumC : mass w - mass y + 2*c.η * dot (err y h) (left A p) ≤ dot w h := by
    unfold mass dot
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j _ => col_cost c py bd (price_budget data px na good) gl j
  have eq : dot p t + dot w h = c.η * (mass p - mass w) := pairing c A p w
  rw [exchange] at sumC
  change mass x' + mass w ≤ mass x + mass y + c.η * (mass p - mass w)
  linarith only [sumR,sumC,eq]

#print axioms signal_bound
#print axioms predict_pos
#print axioms predict_le
#print axioms price_budget
#print axioms bounded
#print axioms update_pos
#print axioms row_cost
#print axioms col_cost
#print axioms pairing
#print axioms energy
end H6.Mirror

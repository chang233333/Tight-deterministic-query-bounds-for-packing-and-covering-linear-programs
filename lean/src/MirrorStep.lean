import MirrorMoment
import MirrorRoot

/-! A single account for arbitrary sequences of legal predictions and repairs. -/
noncomputable section
namespace H6.Mirror
open Finset Pulse
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Game I J} {c : Config}

structure State (I J : Type) where
  x : I → ℝ
  y : J → ℝ
  P : I → ℝ
  C : J → ℝ
  count : ℕ

variable [Nonempty I] [Nonempty J] [DecidableEq I]
variable {s : State I J}

def init (d : I → ℝ) (L : ℝ) (J : Type) [Fintype J] : State I J :=
  ⟨fun i => 1 / (size I * d i),fun _ => L / size J,fun _ => 0,fun _ => 0,0⟩

def advance (c : Config) (s : State I J) (p : I → ℝ) (w : J → ℝ)
    (row : I → ℝ) : State I J :=
  ⟨predict c s.x row,w,fun i => s.P i + c.η * p i,
    fun j => s.C j + c.η * w j,s.count+1⟩

def fix (s : State I J) (v : J → ℝ) (z : I → ℝ) : State I J :=
  let a := alpha s.x z
  ⟨shrink s.x z a,s.y,s.P,fun j => s.C j + a * v j,s.count⟩

def regularStep (c : Config) (A : Game I J) (s : State I J) : State I J :=
  let p := predict c s.x (right A s.y)
  let w := price c s.y (left A p)
  advance c s p w (right A w)

def repairStep (c : Config) (A : Game I J) (s : State I J) : State I J :=
  let v := mix c (left A s.x)
  fix s v (right A v)

def time (c : Config) (t : ℕ) := (t:ℝ)*c.η
def growth (c : Config) (t : ℕ) := 2 * (degree c:ℝ) * time c t
def charge (c : Config) := Real.log (c.r/3)

theorem charge_pos (c : Config) : 0 < charge c :=
  Real.log_pos (by linarith [c.large] : 1 < c.r/3)

theorem time_succ (c : Config) (n : ℕ) : time c (n+1) = time c n + c.η := by
  simp [time,add_mul]

theorem growth_succ (c : Config) (n : ℕ) :
    growth c (n+1) = growth c n + 2 * degree c * c.η := by
  unfold growth
  rw [time_succ,mul_add]

structure Account (c : Config) (A : Game I J) (L : ℝ) (s : State I J) (u : ℕ) : Prop where
  px : Pos s.x
  py : Pos s.y
  np : NN s.P
  nc : NN s.C
  balance : mass s.x + mass s.y + mass s.C ≤ 2*L + mass s.P
  row : ∀ i, time c s.count + Real.log ((init (sumRow A) L J).x i) ≤
    right A s.C i + Real.log (s.x i)
  col : ∀ j, left A s.P j + Real.log (L / size J) ≤
    time c s.count + Real.log (s.y j)
  countFix : Real.log (pot c (left A s.x)) + u * charge c ≤
    Real.log (size J) + growth c s.count

variable {u : ℕ} {L : ℝ}

omit [Nonempty I] [Nonempty J] [DecidableEq I] in
theorem regular_step (data : Data A) (acc : Account c A L s u)
    (safe : Regular c (left A s.x)) : Account c A L (regularStep c A s) u := by
  let p := predict c s.x (right A s.y)
  let g := left A p
  let w := price c s.y g
  let t := right A w
  let x' := predict c s.x t
  have ny := pay_nn data acc.py.nn
  have pp : Pos p := predict_pos c acc.px ny
  have bd : Bounded (value c g) := bounded data acc.px ny safe
  have pw : Pos w := update_pos acc.py bd
  have nt : NN t := pay_nn data pw.nn
  have ep := c.pos
  refine ⟨predict_pos c acc.px nt,pw,
    fun i => add_nonneg (acc.np i) (mul_nonneg ep.le (pp i).le),
    fun j => add_nonneg (acc.nc j) (mul_nonneg ep.le (pw j).le),?_,?_,?_,?_⟩
  · have cost : mass x' + mass w ≤ mass s.x + mass s.y + c.η * (mass p - mass w) :=
      energy data acc.px acc.py safe
    change mass x' + mass w + mass (fun j => s.C j + c.η*w j) ≤
      2*L + mass (fun i => s.P i + c.η*p i)
    rw [mass_add,mass_add]
    linarith only [acc.balance,cost]
  · intro i
    have hs := (signal_bound c nt i).trans c.small
    have lower := log_lower hs
    change c.η*(1-right A w i) ≤ Real.log (rate (signal c t i)) at lower
    change time c (s.count+1) + _ ≤
      right A (fun j => s.C j + c.η*w j) i +
      Real.log (s.x i * rate (signal c t i))
    rw [right_acc,Real.log_mul (acc.px i).ne' (rate_pos hs).ne',time_succ]
    linarith only [acc.row i,lower]
  · intro j
    have hs := (bd j).2
    have lower := log_lower hs
    change c.η*(left A p j - 1) ≤ Real.log (rate (value c g j)) at lower
    change left A (fun i => s.P i + c.η*p i) j + _ ≤
      time c (s.count+1) + Real.log (s.y j * rate (value c g j))
    rw [left_acc,Real.log_mul (acc.py j).ne' (rate_pos hs).ne',time_succ]
    linarith only [acc.col j,lower]
  · change Real.log (pot c (left A (predict c s.x t))) + u * charge c ≤
      Real.log (size J) + growth c (s.count+1)
    rw [growth_succ]
    linarith only [acc.countFix,movement data c acc.px nt]

omit [Nonempty J] in
theorem repair_step (data : Data A) (fit : Fits c J) (acc : Account c A L s u)
    (over : ¬ Regular c (left A s.x)) : Account c A L (repairStep c A s) (u+1) := by
  let g := left A s.x
  let v := mix c g
  let z := right A v
  let a := alpha s.x z
  let x' := shrink s.x z a
  have ng : NN g := load_nn data acc.px.nn
  have pv : Pr v := mix_simplex c ng over
  have nz : NN z := pay_nn data pv.1
  have high : 2 < dot s.x z := by
    unfold z
    rw [← exchange]
    exact overload ng fit over
  obtain ⟨pa,_,upper,payment⟩ := correction acc.px nz high
  have px' : Pos x' := shrink_pos acc.px nz pa
  refine ⟨px',acc.py,acc.np,
    fun j => add_nonneg (acc.nc j) (mul_nonneg pa.le (pv.1 j)),?_,?_,acc.col,?_⟩
  · change mass x' + mass s.y + mass (fun j => s.C j + a*v j) ≤ 2*L + mass s.P
    rw [mass_add,show mass v = 1 from pv.2]
    change mass x' + a ≤ mass s.x at payment
    linarith only [payment,acc.balance]
  · intro i
    have hp : 0 < 1 + a*z i :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg pa.le (nz i))
    have pay := Real.log_le_sub_one_of_pos hp
    change time c s.count + _ ≤ right A (fun j => s.C j + a*v j) i +
      Real.log (s.x i / (1+a*z i))
    rw [right_acc,Real.log_div (acc.px i).ne' hp.ne']
    change _ ≤ right A s.C i + a*z i + _
    linarith only [pay,acc.row i]
  · have paid : dot (mix c g) (left A x') ≤ 2 := by
      rw [exchange]
      exact upper
    have dec : ∀ j, left A x' j ≤ g j := load_le data (shrink_le acc.px nz pa)
    have shrinkage : Real.log (pot c (left A x')) + charge c ≤ Real.log (pot c (left A s.x)) :=
      contraction ng fit over (load_nn data px'.nn) dec paid
    change Real.log (pot c (left A x')) + ((u+1 : ℕ) : ℝ) * charge c ≤
      Real.log (size J) + growth c s.count
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [shrinkage,acc.countFix]

#print axioms charge_pos
#print axioms time_succ
#print axioms growth_succ
#print axioms regular_step
#print axioms repair_step
end H6.Mirror

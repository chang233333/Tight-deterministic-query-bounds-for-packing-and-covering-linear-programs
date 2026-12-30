import MirrorEnd

/-! A decision tree that can ask only one matrix-vector product per node.
Each continuation receives a vector, never the matrix. -/
noncomputable section
namespace H6.Mirror
open Finset Pulse
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : Game I J} {c : Config}

open scoped Classical

abbrev Output (I J : Type) := (I → ℝ) × (J → ℝ)

inductive Plan (I J : Type) : Type where
  | ret (out : Output I J)
  | row (y : J → ℝ) (next : (I → ℝ) → Plan I J)
  | col (x : I → ℝ) (next : (J → ℝ) → Plan I J)

def addCalls (n : ℕ) (a : Output I J × ℕ) := (a.1, a.2+n)

def play (A : Game I J) : Plan I J → Output I J × ℕ
  | .ret out => (out,0)
  | .row y next => addCalls 1 (play A (next (right A y)))
  | .col x next => addCalls 1 (play A (next (left A x)))

variable [DecidableEq I] [Nonempty I] [Nonempty J]

def loop (c : Config) (T : ℕ) :
    ℕ → State I J → (I → ℝ) → (J → ℝ) → Plan I J
  | 0,s,_,_ => .ret (answer s)
  | f+1,s,d,g =>
    if Regular c g then
      if s.count < T then
        let p := predict c s.x d
        .col p fun G =>
          let w := price c s.y G
          .row w fun t =>
            let s' := advance c s p w t
            .col s'.x fun g' => loop c T f s' t g'
      else .ret (answer s)
    else
      let v := mix c g
      .row v fun z =>
        let s' := fix s v z
        .col s'.x fun g' => loop c T f s' d g'

def solve (c : Config) (T U : ℕ) : Plan I J :=
  .row (fun _ => 1) fun d =>
    let L := base d
    loop c T (T+U) (init d L J) (fun i => L / size J * d i) (fun _ => 0)

def Allows (c : Config) (J : Type) [Fintype J] (T U : ℕ) : Prop :=
  Real.log (size J) + growth c T ≤ U * charge c

variable {s : State I J} {L ε : ℝ} {T U u : ℕ}

omit [Nonempty I] [Nonempty J] [DecidableEq I] in
theorem fix_limit (data : Data A) (acc : Account c A L s u) (leftT : s.count ≤ T)
    (allowance : Allows c J T U) :
    u ≤ U ∧ (¬ Regular c (left A s.x) → u < U) := by
  have cp := charge_pos c
  have tm : time c s.count ≤ time c T :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr leftT) c.pos.le
  have gr : growth c s.count ≤ growth c T :=
    mul_le_mul_of_nonneg_left tm (by positivity)
  have nonneg : 0 ≤ Real.log (pot c (left A s.x)) :=
    Real.log_nonneg (le_max_left _ _)
  unfold Allows at allowance
  constructor
  · have le : (u:ℝ)*charge c ≤ U * charge c := by
      linarith only [nonneg,acc.countFix,gr,allowance]
    exact Nat.cast_le.mp (le_of_mul_le_mul_right le cp)
  · intro over
    have hi := (above c (load_nn data acc.px.nn) over).1
    have pos : 0 < Real.log (pot c (left A s.x)) :=
      Real.log_pos (lt_of_lt_of_le (by linarith only [hi,c.large]) (le_max_right _ _))
    have lt : (u:ℝ)*charge c < U * charge c := by
      linarith only [pos,acc.countFix,gr,allowance]
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right lt cp.le)

omit [Nonempty J] in
theorem normal_run {g : J → ℝ} (f : ℕ) (ok : Regular c g)
    (before : s.count < T) (A : Game I J) :
    let s' := regularStep c A s
    play A (loop c T (f+1) s (right A s.y) g) =
      addCalls 3 (play A (loop c T f s' (right A s'.y) (left A s'.x))) := by
  rw [loop,if_pos ok,if_pos before]
  simp only [play,addCalls,regularStep,advance,Nat.add_assoc]

omit [Nonempty J] in
theorem repair_run (f T : ℕ) (A : Game I J)
    (bad : ¬ Regular c (left A s.x)) :
    let s' := repairStep c A s
    play A (loop c T (f+1) s (right A s.y) (left A s.x)) =
      addCalls 2 (play A (loop c T f s' (right A s'.y) (left A s'.x))) := by
  rw [loop,if_neg bad]
  simp only [play,addCalls,repairStep,fix,Nat.add_assoc]

theorem loop_correct (data : Data A) (fit : Fits c J)
    (horizon : Horizon c I J ε T) (allowance : Allows c J T U)
    (scale : UnitScale A L) (f : ℕ) (g : J → ℝ)
    (cache : g = left A s.x ∨ (Regular c g ∧ Regular c (left A s.x)))
    (acc : Account c A L s u) (leftT : s.count ≤ T)
    (room : T+U ≤ f+s.count+u) :
    let run := play A (loop c T f s (right A s.y) g)
    Solves A ε run.1 ∧ run.2 + 3*s.count + 2*u ≤ 3*T + 2*U := by
  induction f generalizing s u g with
  | zero =>
    obtain ⟨le,lt⟩ := fix_limit data acc leftT allowance
    have done : s.count = T := by omega
    have good : Regular c (left A s.x) := by
      by_contra bad
      have := lt bad
      omega
    rw [loop,play]
    rw [← done] at horizon
    exact ⟨endpoint data scale acc horizon good,by simp; omega⟩
  | succ f ih =>
    obtain ⟨le,lt⟩ := fix_limit data acc leftT allowance
    by_cases ok : Regular c g
    · have good : Regular c (left A s.x) := cache.elim
        (fun h => h ▸ ok) And.right
      by_cases before : s.count < T
      · have next := regular_step data acc good
        have eq : (regularStep c A s).count = s.count + 1 := rfl
        have hnext := ih (s:=regularStep c A s) (u:=u)
          _ (.inl rfl) next (by omega) (by omega)
        rw [normal_run f ok before]
        exact ⟨hnext.1,by simp only [addCalls]; have := hnext.2; omega⟩
      · have done : s.count = T := by omega
        rw [loop,if_pos ok,if_neg before,play]
        rw [← done] at horizon
        exact ⟨endpoint data scale acc horizon good,by simp; omega⟩
    · have eqg : g = left A s.x := cache.resolve_right (fun h => ok h.1)
      subst g
      have next := repair_step data fit acc ok
      have eq : (repairStep c A s).count = s.count := rfl
      have hnext := ih (s:=repairStep c A s) (u:=u+1)
        _ (.inl rfl) next (by omega) (by omega)
      rw [repair_run f T A ok]
      exact ⟨hnext.1,by simp only [addCalls]; have := hnext.2; omega⟩

/-- One and the same decision tree works for every nonnegative input
with strictly positive row sums. T counts predictions, U caps all repairs. -/
theorem finite_upper (fit : Fits c J) (horizon : Horizon c I J ε T)
    (allowance : Allows c J T U) (A : Game I J) (data : Data A) :
    let run := play A (solve c T U)
    Solves A ε run.1 ∧ run.2 ≤ 1+3*T+2*U := by
  have scale := init_scale data
  have acc := init_account c data scale
  have ok : Regular c (fun _ : J => 0) := fun _ => (sq_nonneg _)
  have res := loop_correct data fit horizon allowance scale (T+U) _
    (.inr ⟨ok,initial_good c data⟩) acc (by simp [initial,init]) (by simp [initial,init])
  have eq : (fun i => base (sumRow A) / size J * sumRow A i) =
      right A (initial A).y := by
    funext i
    exact (dot_scl (base (sumRow A) / size J) (fun _ => 1) (A i) |>.symm.trans
      (by simp [initial,init,right,dot]))
  rw [solve,play]
  change Solves A ε (play A (loop c T (T+U) (initial A)
    (fun i => base (sumRow A) / size J * sumRow A i) (fun _ => 0))).1 ∧
    (play A (loop c T (T+U) (initial A)
    (fun i => base (sumRow A) / size J * sumRow A i) (fun _ => 0))).2+1 ≤ _
  rw [eq]
  exact ⟨res.1,by have h := res.2; simp only [initial,init] at h ⊢; omega⟩

#print axioms fix_limit
#print axioms normal_run
#print axioms repair_run
#print axioms loop_correct
#print axioms finite_upper
end H6.Mirror

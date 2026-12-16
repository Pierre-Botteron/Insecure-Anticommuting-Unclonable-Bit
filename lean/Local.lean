import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact local calculation for the constant attack.
The four coordinates denote 1, sqrt(6), i, i sqrt(6). All amplitudes in
the two off-diagonal blocks are multiplied by 4. -/
namespace Attack
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
structure Quad where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def sc (x : Int) : Quad := ⟨x,0,0,0⟩
def cj (x : Quad) : Quad := ⟨x.a,x.b,-x.c,-x.d⟩
def plus (x y : Quad) : Quad := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def times (x y : Quad) : Quad :=
  ⟨x.a*y.a+6*x.b*y.b-x.c*y.c-6*x.d*y.d,
   x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,
   x.a*y.c+6*x.b*y.d+x.c*y.a+6*x.d*y.b,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩
def eval (r i : ℂ) (x : Quad) : ℂ := x.a+x.b*r+i*(x.c+x.d*r)

theorem eval_plus (r i : ℂ) (x y : Quad) :
    eval r i (plus x y) = eval r i x + eval r i y := by
  simp [eval, plus]; ring

theorem eval_times (r i : ℂ) (hr : r^2 = 6) (hi : i^2 = -1) (x y : Quad) :
    eval r i (times x y) = eval r i x * eval r i y := by
  simp [eval, times]
  ring_nf
  rw [hr,hi]
  ring

def sumQ (l : List α) (f : α → Quad) := (l.map f).foldr plus (sc 0)

def block (s : Int) : Nat → Nat → Quad
  | 0,0 => ⟨0,0,4,0⟩
  | 1,1 => sc (2*s)
  | 1,2 => ⟨0,1,0,0⟩
  | 1,3 => ⟨0,-s,0,0⟩
  | 2,1 => ⟨0,-s,0,0⟩
  | 2,2 => sc 3
  | 2,3 => sc s
  | 3,1 => ⟨0,-1,0,0⟩
  | 3,2 => sc (-s)
  | 3,3 => sc (-3)
  | 4,5 => sc (4*s)
  | 5,4 => sc 4
  | _,_ => sc 0

def checkUnitary (s : Int) : Bool :=
  (List.range 6).all fun j => (List.range 6).all fun k =>
    let dot := fun u v => sumQ (List.range 6) fun h => times (u h) (cj (v h))
    let goal := sc (if j = k then 16 else 0)
    dot (block s j) (block s k) == goal &&
      dot (fun h => block s h j) (fun h => block s h k) == goal

theorem both_blocks : checkUnitary 1 = true ∧ checkUnitary (-1) = true := by
  decide +kernel

-- Index of (d,v) in the order of the appendix.
def idx (d v : Nat) : Nat := if d = 0 then v else 1 + d + 2*v
def bits := [0,1,2,3]
def wire (a u v : Nat) := idx (u*(a+1)) v
-- Transition from bit b to its complement. The first index is the output.
def entry (s : Int) (b row col : Nat) :=
  if b = 0 then cj (block s col row) else block s row col

-- The two low bits of t encode which tests act (D, L, or both).
def testSign (t : Nat) (a b : Bool) : Int :=
  let α : Int := if a then -1 else 1
  let β : Int := if b then -1 else 1
  if t = 1 then α else if t = 2 then β else -(α * β)

def contract (t : Nat) (signs : Bool → Bool → Int) : Quad :=
  sumQ bits fun ab =>
    let a := ab/2
    let b := ab%2
    let a' := if t = 1 then a else 1-a
    let b' := if t = 2 then b else 1-b
    let sign := signs (a != 0) (b != 0)
    times (sc sign) (sumQ bits fun uv => sumQ bits fun xy =>
      let u := uv/2
      let v := uv%2
      let x := xy/2
      let y := xy%2
      let j := wire a u v
      let j' := wire a' x y
      let k := wire b v u
      let k' := wire b' y x
      let m := if t = 2 then sc (if j = j' then 4 else 0) else entry 1 b j' j
      let n := if t = 1 then sc (if k = k' then 4 else 0) else entry (-1) a k' k
      times m n)

def localSum (t : Nat) := contract t (testSign t)

-- Sixteen initial amplitudes 1/4, two matrices scaled by four.
theorem d_sum : localSum 1 = sc 48 := by decide +kernel
theorem l_sum : localSum 2 = sc 48 := by decide +kernel
theorem dl_sum : localSum 3 = sc 192 := by decide +kernel

noncomputable def moment (t : Nat) : ℝ := ((localSum t).a : ℝ) / 256

theorem moments : moment 1 = 3/16 ∧ moment 2 = 3/16 ∧ moment 3 = 3/4 := by
  unfold moment
  rw [d_sum,l_sum,dl_sum]
  norm_num [sc]
end Attack

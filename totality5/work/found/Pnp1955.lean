/-
  T330 piece 1955. found/Pnp1955 -- a linear natural-number normalizer with literal coefficients and the tactic
  nat_lin (route (a)-2, tool for the concrete checker H10): goals lhs = rhs built from +, numerals, Nat.succ and
  products with a numeral on one side; other subterms are atoms. A sum is read as a constant and a coefficient
  vector over the atoms; constants and coefficients stay Nat literals, so the kernel adds them in binary. The
  general normalizer lib_nat writes a constant c as c unit monomials and sorts them, which makes the length
  equations of the generated checker layouts (constants near 2000) very slow in the kernel.

  LE, evalL, addV, scaleV, unitV, dot, nfL, dot_addV, dot_scaleV, dot_unitV, eval_nfL, soundL, asgL, nat_lin.
  Written with ASCII forms only. CIC dependence: none.
-/
import lib.Semi
import Lean

namespace Found.Pnp1955

set_option autoImplicit false

/-- Linear expressions over atoms. -/
inductive LE where
  | var : Nat -> LE
  | const : Nat -> LE
  | add : LE -> LE -> LE
  | smulL : Nat -> LE -> LE
  | smulR : LE -> Nat -> LE

def evalL (rho : Nat -> Nat) : LE -> Nat
  | .var i => rho i
  | .const c => c
  | .add a b => evalL rho a + evalL rho b
  | .smulL c a => c * evalL rho a
  | .smulR a c => evalL rho a * c

/-- Pointwise sum of coefficient vectors. -/
def addV : List Nat -> List Nat -> List Nat
  | [], v => v
  | u :: us, [] => u :: us
  | u :: us, v :: vs => (u + v) :: addV us vs

def scaleV (c : Nat) : List Nat -> List Nat
  | [] => []
  | u :: us => c * u :: scaleV c us

/-- The vector of atom n. -/
def unitV : Nat -> List Nat
  | 0 => [1]
  | n + 1 => 0 :: unitV n

/-- Sum of coefficient times atom, atoms counted from i. -/
def dot (rho : Nat -> Nat) : List Nat -> Nat -> Nat
  | [], _ => 0
  | c :: v, i => c * rho i + dot rho v (i + 1)

def nfL : LE -> Nat × List Nat
  | .var i => (0, unitV i)
  | .const c => (c, [])
  | .add a b => ((nfL a).1 + (nfL b).1, addV (nfL a).2 (nfL b).2)
  | .smulL c a => (c * (nfL a).1, scaleV c (nfL a).2)
  | .smulR a c => (c * (nfL a).1, scaleV c (nfL a).2)

theorem dot_addV (rho : Nat -> Nat) : forall (u v : List Nat) (i : Nat),
    dot rho (addV u v) i = dot rho u i + dot rho v i
  | [], v, i => (Nat.zero_add _).symm
  | u :: us, [], i => (Nat.add_zero _).symm
  | u :: us, v :: vs, i => by
    show (u + v) * rho i + dot rho (addV us vs) (i + 1) = (u * rho i + dot rho us (i + 1)) + (v * rho i + dot rho vs (i + 1))
    rw [dot_addV rho us vs (i + 1)]
    lib_nat

theorem dot_scaleV (rho : Nat -> Nat) (c : Nat) : forall (u : List Nat) (i : Nat),
    dot rho (scaleV c u) i = c * dot rho u i
  | [], i => (Nat.mul_zero c).symm
  | u :: us, i => by
    show c * u * rho i + dot rho (scaleV c us) (i + 1) = c * (u * rho i + dot rho us (i + 1))
    rw [dot_scaleV rho c us (i + 1)]
    lib_nat

theorem dot_unitV (rho : Nat -> Nat) : forall (n i : Nat), dot rho (unitV n) i = rho (i + n)
  | 0, i => by
    show 1 * rho i + 0 = rho (i + 0)
    rw [Nat.one_mul, Nat.add_zero, Nat.add_zero]
  | n + 1, i => by
    show 0 * rho i + dot rho (unitV n) (i + 1) = rho (i + (n + 1))
    rw [Nat.zero_mul, Nat.zero_add, dot_unitV rho n (i + 1), Nat.add_assoc, Nat.add_comm 1 n]

theorem eval_nfL (rho : Nat -> Nat) : forall e, evalL rho e = (nfL e).1 + dot rho (nfL e).2 0
  | .var i => by
    show rho i = 0 + dot rho (unitV i) 0
    rw [dot_unitV, Nat.zero_add, Nat.zero_add]
  | .const c => (Nat.add_zero c).symm
  | .add a b => by
    show evalL rho a + evalL rho b = ((nfL a).1 + (nfL b).1) + dot rho (addV (nfL a).2 (nfL b).2) 0
    rw [dot_addV, eval_nfL rho a, eval_nfL rho b]
    lib_nat
  | .smulL c a => by
    show c * evalL rho a = c * (nfL a).1 + dot rho (scaleV c (nfL a).2) 0
    rw [dot_scaleV, eval_nfL rho a]
    lib_nat
  | .smulR a c => by
    show evalL rho a * c = c * (nfL a).1 + dot rho (scaleV c (nfL a).2) 0
    rw [dot_scaleV, eval_nfL rho a]
    lib_nat

/-- Soundness: equal normal forms give equal values. -/
theorem soundL (rho : Nat -> Nat) (a b : LE) (h : nfL a = nfL b) : evalL rho a = evalL rho b := by
  rw [eval_nfL rho a, eval_nfL rho b, h]

def asgL : List Nat -> Nat -> Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => asgL l i

namespace Tac
open Lean Meta Elab Tactic

partial def reify (e : Expr) : StateT (Array Expr) MetaM (LE × Expr) := do
  let e ← instantiateMVars e
  let atom : StateT (Array Expr) MetaM (LE × Expr) := do
    let as ← get
    let i ← match as.findIdx? (· == e) with
      | some i => pure i
      | none => do set (as.push e); pure as.size
    return (.var i, mkApp (mkConst ``LE.var) (mkNatLit i))
  let lit? (x : Expr) : Option Nat :=
    match x.rawNatLit? with
    | some k => some k
    | none => match x.getAppFnArgs with
      | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit?
      | _ => none
  if let some k := lit? e then return (.const k, mkApp (mkConst ``LE.const) (mkNatLit k))
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) => do
    let (x, ex) ← reify a
    let (y, ey) ← reify b
    return (.add x y, mkApp2 (mkConst ``LE.add) ex ey)
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) =>
    match lit? a, lit? b with
    | some c, _ => do
      let (y, ey) ← reify b
      return (.smulL c y, mkApp2 (mkConst ``LE.smulL) (mkNatLit c) ey)
    | none, some c => do
      let (x, ex) ← reify a
      return (.smulR x c, mkApp2 (mkConst ``LE.smulR) ex (mkNatLit c))
    | none, none => atom
  | (``Nat.succ, #[a]) => do
    let (x, ex) ← reify a
    return (.add x (.const 1), mkApp2 (mkConst ``LE.add) ex (mkApp (mkConst ``LE.const) (mkNatLit 1)))
  | _ => atom

/-- `nat_lin`: closes linear natural-number equalities by comparing normal forms with literal coefficients. -/
elab "nat_lin" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "nat_lin: goal is not an equality"
  unless ← isDefEq ty (mkConst ``Nat) do throwError "nat_lin: not a Nat equality"
  let ((a, ea), as1) ← (reify lhs).run #[]
  let ((b, eb), as2) ← (reify rhs).run as1
  unless decide (nfL a = nfL b) do throwError "nat_lin: normal forms differ"
  let natT := mkConst ``Nat
  let lst ← mkListLit natT as2.toList
  let rho := mkApp (mkConst ``asgL) lst
  let nfa := mkApp (mkConst ``nfL) ea
  let nfb := mkApp (mkConst ``nfL) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``soundL) #[rho, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end Tac

theorem test1 (a b c : Nat) : a + (12 + (2 * b + (c + 1938))) = 2 * b + a + c + 1950 := by nat_lin

theorem test2 (a b : Nat) (f : Nat -> Nat) : f a * 3 + (b * b + 7) = 2 * f a + b * b + f a + 7 := by nat_lin

end Found.Pnp1955

#print axioms Found.Pnp1955.evalL
#print axioms Found.Pnp1955.addV
#print axioms Found.Pnp1955.scaleV
#print axioms Found.Pnp1955.unitV
#print axioms Found.Pnp1955.dot
#print axioms Found.Pnp1955.nfL
#print axioms Found.Pnp1955.dot_addV
#print axioms Found.Pnp1955.dot_scaleV
#print axioms Found.Pnp1955.dot_unitV
#print axioms Found.Pnp1955.eval_nfL
#print axioms Found.Pnp1955.soundL
#print axioms Found.Pnp1955.asgL
#print axioms Found.Pnp1955.test1
#print axioms Found.Pnp1955.test2

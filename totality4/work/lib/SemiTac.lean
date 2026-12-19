/-
  lib/SemiTac.lean — T46 shared library: the tactic lib_semi for equalities in an arbitrary commutative semiring
  (the normal forms and the soundness theorem of lib/Semi; lib_nat is the case of the natural numbers).
    Reads K.add, K.mul, K.zero, K.one, cst K n and pw K a n with a numeral n, for K : CSemi R; every other term is an atom.
    No subtraction is needed, so it also applies where lib_ring (for commutative rings) does not.
    ex1 ... ex6  tests, with a rejected false equality
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi

namespace LibSemiTac
open LibSemi
open Lean Meta Elab Tactic

partial def reify (K : Expr) (e : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
  let e := (← instantiateMVars e).consumeMData
  let atom : StateT (Array Expr) MetaM (E × Expr) := do
    let as ← get
    let i ← match as.findIdx? (· == e) with
      | some i => pure i
      | none => do set (as.push e); pure as.size
    return (.var i, mkApp (mkConst ``E.var) (mkNatLit i))
  let zero : E × Expr := (.const 0, mkApp (mkConst ``E.const) (mkNatLit 0))
  let bin (f : E → E → E) (n : Name) (a b : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
    let (x, ex) ← reify K a
    let (y, ey) ← reify K b
    return (f x y, mkApp2 (mkConst n) ex ey)
  match e.getAppFnArgs with
  | (``CSemi.add, #[_, K', a, b]) => if ← isDefEq K K' then bin .add ``E.add a b else atom
  | (``CSemi.mul, #[_, K', a, b]) => if ← isDefEq K K' then bin .mul ``E.mul a b else atom
  | (``CSemi.zero, #[_, K']) => if ← isDefEq K K' then return zero else atom
  | (``CSemi.one, #[_, K']) =>
    if ← isDefEq K K' then return (.pow zero.1 0, mkApp2 (mkConst ``E.pow) zero.2 (mkNatLit 0)) else atom
  | (``cst, #[_, K', n]) => do
    if ← isDefEq K K' then
      match ← liftM (m := MetaM) (evalNat n).run with
      | some k => return (.const k, mkApp (mkConst ``E.const) (mkNatLit k))
      | none => atom
    else atom
  | (``pw, #[_, K', a, n]) => do
    if ← isDefEq K K' then
      match ← liftM (m := MetaM) (evalNat n).run with
      | some k =>
        let (x, ex) ← reify K a
        return (.pow x k, mkApp2 (mkConst ``E.pow) ex (mkNatLit k))
      | none => atom
    else atom
  | _ => atom

/-- The semiring of the first operation found. -/
def findK (e : Expr) : Option Expr :=
  (e.find? fun s => match s.getAppFnArgs with
    | (``CSemi.add, #[_, _, _, _]) | (``CSemi.mul, #[_, _, _, _]) | (``CSemi.zero, #[_, _]) | (``CSemi.one, #[_, _]) => true
    | _ => false).map (fun s => s.getAppArgs[1]!)

/-- `lib_semi`: closes equalities in a commutative semiring `K : CSemi R` by comparing normal forms. -/
elab "lib_semi" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "lib_semi: goal is not an equality"
  let some K := findK t | throwError "lib_semi: no CSemi operation found"
  let ((a, ea), as1) ← (reify K lhs).run #[]
  let ((b, eb), as2) ← (reify K rhs).run as1
  unless decide (nf a = nf b) do throwError "lib_semi: normal forms differ"
  let lst ← mkListLit ty as2.toList
  let ρ := mkApp3 (mkConst ``asg) ty (mkApp2 (mkConst ``CSemi.zero) ty K) lst
  let nfa := mkApp (mkConst ``nf) ea
  let nfb := mkApp (mkConst ``nf) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``sound) #[ty, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

section Tests
variable {R : Type} (K : CSemi R) (a b c d : R) (f : R → R)

theorem ex1 : K.mul (K.add a b) (K.add a b) = K.add (K.mul a a) (K.add (K.mul (cst K 2) (K.mul a b)) (K.mul b b)) := by lib_semi

theorem ex2 : K.add (K.mul K.one a) (K.mul K.zero b) = a := by lib_semi

theorem ex3 : pw K (K.add a K.one) 3 = K.add (pw K a 3) (K.add (K.mul (cst K 3) (pw K a 2)) (K.add (K.mul (cst K 3) a) K.one)) := by lib_semi

theorem ex4 : K.mul (f (K.add a b)) (K.add c d) = K.add (K.mul d (f (K.add a b))) (K.mul c (f (K.add a b))) := by lib_semi

theorem ex5 (x y : Nat) : natS.mul (natS.add x y) x = natS.add (natS.mul x x) (natS.mul y x) := by lib_semi

/-- The product of two sums of two squares, with both sides moved so that no subtraction occurs. -/
theorem ex6 : K.add (pw K (K.add (K.mul a c) (K.mul b d)) 2) (pw K (K.add (K.mul a d) (K.mul b c)) 2)
    = K.add (K.mul (K.add (pw K a 2) (pw K b 2)) (K.add (pw K c 2) (pw K d 2)))
        (K.mul (cst K 4) (K.mul (K.mul a b) (K.mul c d))) := by lib_semi

/-- Rejects a false equality. -/
example : True := by
  have : K.mul a b = K.add a b ∨ True := by
    fail_if_success (apply Or.inl; lib_semi)
    exact Or.inr trivial
  trivial

end Tests

end LibSemiTac

#print axioms LibSemiTac.ex1
#print axioms LibSemiTac.ex2
#print axioms LibSemiTac.ex3
#print axioms LibSemiTac.ex4
#print axioms LibSemiTac.ex5
#print axioms LibSemiTac.ex6

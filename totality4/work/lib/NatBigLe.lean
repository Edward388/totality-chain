/-
  lib/NatBigLe.lean — T46 shared library: the tactic lib_natb_le for natural-number inequalities with large numeral
  coefficients, with hypotheses and multipliers (normal forms of lib/NatBig).
    le_cancel     a + c ≤ b + c  ->  a ≤ b
    sound_le      nf b = addT (nf a) d  ->  ev a ≤ ev b
    use_hyp       A ≤ B, L + B ≤ R + A  ->  L ≤ R
    lib_natb_le                        a ≤ b or a < b when every coefficient of a is at most that of b
    lib_natb_le [h1, ..., hr]          the same after adding the hypotheses (≤, <, ≥, > or =)
    lib_natb_le [h1, ..., hr] [c1, ..., cr]    the hypothesis hi multiplied by ci
  Lean 4 core only (the tactic uses `import Lean`), proofs by hand, no axioms.
-/
import lib.NatBig

namespace LibNatBigLe
open LibSemi (E leL)
open LibNatBig

theorem le_cancel (a b : Nat) : ∀ c, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => le_cancel a b c (Nat.le_of_succ_le_succ h)

/-- **Coefficientwise comparison, with the difference d as certificate.** -/
theorem sound_le (r : Nat → Nat) (a b : E) (d : T) (h : nf b = addT (nf a) d) : ev r a ≤ ev r b := by
  rw [← nf_ev r a, ← nf_ev r b, h, addT_ev]; exact Nat.le_add_right _ _

/-- **Use of a hypothesis.** -/
theorem use_hyp {A B L R : Nat} (h : A ≤ B) (k : L + B ≤ R + A) : L ≤ R :=
  le_cancel L R B (Nat.le_trans k (Nat.add_le_add_left h R))

namespace Tac
open Lean Meta Elab Tactic

/-- Coefficientwise difference q − p of sorted normal forms (none unless p ≤ q). -/
partial def diffT : T → T → Option T
  | [], q => some q
  | _ :: _, [] => none
  | x :: p, y :: q =>
    if x.1 == y.1 then
      if x.2 ≤ y.2 then (diffT p q).map (fun d => if x.2 == y.2 then d else (y.1, y.2 - x.2) :: d) else none
    else if leL y.1 x.1 then (diffT (x :: p) q).map (y :: ·)
    else none

/-- Sides of a ≤ b, a < b (as a + 1 ≤ b), b ≥ a, b > a or a = b. -/
def sides (t : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  match t.getAppFnArgs with
  | (``LE.le, #[_, _, a, b]) | (``Nat.le, #[a, b]) => return some (a, b, false)
  | (``LT.lt, #[_, _, a, b]) | (``Nat.lt, #[a, b]) => return some (mkApp2 (mkConst ``Nat.add) a (mkNatLit 1), b, false)
  | (``GE.ge, #[_, _, b, a]) => return some (a, b, false)
  | (``GT.gt, #[_, _, b, a]) => return some (mkApp2 (mkConst ``Nat.add) a (mkNatLit 1), b, false)
  | (``Eq, #[_, a, b]) => return some (a, b, true)
  | _ => return none

def clean (t : Expr) : MetaM Expr := do
  return (← zetaReduce (← instantiateMVars t)).consumeMData

def natLe (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.le) a b
def natAdd (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.add) a b

/-- Proof of a ≤ b by normal forms. -/
def proveLe (a b : Expr) : MetaM Expr := do
  let ((x, ex), as1) ← (LibSemi.Tac.reify a).run #[]
  let ((y, ey), as2) ← (LibSemi.Tac.reify b).run as1
  let some d := diffT (nf x) (nf y) | throwError "lib_natb_le: a coefficient on the left is larger than on the right"
  let lst ← mkListLit (mkConst ``Nat) as2.toList
  let rho := mkApp3 (mkConst ``LibSemi.asg) (mkConst ``Nat) (mkNatLit 0) lst
  let nfb := mkApp (mkConst ``nf) ey
  let de := toExpr d
  let h ← mkExpectedTypeHint (← mkEqRefl nfb) (← mkEq nfb (mkApp2 (mkConst ``addT) (mkApp (mkConst ``nf) ex) de))
  mkExpectedTypeHint (mkAppN (mkConst ``sound_le) #[rho, ex, ey, de, h]) (natLe a b)

def run (hs cs : Array Syntax) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let t ← clean (← g.getType)
  let some (a, b, false) ← sides t | throwError "lib_natb_le: goal is not of the form a ≤ b or a < b"
  unless cs.isEmpty || cs.size == hs.size do throwError "lib_natb_le: one multiplier for each hypothesis"
  let mut acc : Option (Expr × Expr × Expr) := none
  for i in [0:hs.size] do
    let pf ← elabTerm hs[i]! none
    let some (x, y, iseq) ← sides (← clean (← inferType pf)) | throwError "lib_natb_le: hypothesis is not an (in)equality"
    unless ← isDefEq (← inferType x) (mkConst ``Nat) do throwError "lib_natb_le: hypothesis is not about Nat"
    let pf := if iseq then mkApp3 (mkConst ``Nat.le_of_eq) x y pf else pf
    let (x, y, pf) ← if h : i < cs.size then do
        let c ← elabTermEnsuringType cs[i] (mkConst ``Nat)
        pure (mkApp2 (mkConst ``Nat.mul) c x, mkApp2 (mkConst ``Nat.mul) c y, ← mkAppOptM ``Nat.mul_le_mul_left #[x, y, c, pf])
      else pure (x, y, pf)
    acc ← match acc with
      | none => pure (some (x, y, pf))
      | some (u, v, q) => do pure (some (natAdd u x, natAdd v y, ← mkAppOptM ``Nat.add_le_add #[u, v, x, y, q, pf]))
  let pf ← match acc with
    | none => proveLe a b
    | some (u, v, q) => do
      let k ← proveLe (natAdd a v) (natAdd b u)
      pure (mkAppN (mkConst ``use_hyp) #[u, v, a, b, ← mkExpectedTypeHint q (natLe u v), k])
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

/-- `lib_natb_le`, `lib_natb_le [h, ...]`, `lib_natb_le [h, ...] [c, ...]`. -/
elab "lib_natb_le" : tactic => run #[] #[]
elab "lib_natb_le" " [" hs:term,* "]" : tactic => run (hs.getElems.map (·.raw)) #[]
elab "lib_natb_le" " [" hs:term,* "]" " [" cs:term,* "]" : tactic => run (hs.getElems.map (·.raw)) (cs.getElems.map (·.raw))

end Tac

/-! ## Tests -/

theorem le1 (z y : Nat) : 30240 * z + 5 * y ≤ 30241 * z + 100000 * y + 7 := by lib_natb_le

theorem le2 (x : Nat) : 5000 * x < (x + 100) ^ 2 * 25 + 1 := by lib_natb_le

theorem le3 (a b c : Nat) (h1 : a ≤ b) (h2 : b < c) : 1000 * a + 1000 ≤ 1000 * c := by lib_natb_le [h1, h2] [1000, 1000]

theorem le4 (a b x : Nat) (h1 : 3 * a ≤ 2 * b) (h2 : b = 7 * x) : 3 * a ≤ 14 * x := by lib_natb_le [h1, h2] [1, 2]

theorem le5 (a b c d : Nat) (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by lib_natb_le [h1, h2] [c, b]

theorem le7 (a b c : Nat) (h1 : b ≥ a) (h2 : c > b) : 500 * c ≥ 500 * a + 500 := by lib_natb_le [h1, h2] [500, 500]

/-- Rejects inequalities that do not hold. -/
theorem le6 : True := by
  have h : ∀ a b : Nat, a ≤ b → True := by
    intro a b h
    fail_if_success (have : 1001 * a ≤ 1000 * a := by lib_natb_le)
    fail_if_success (have : b ≤ a := by lib_natb_le [h])
    fail_if_success (have : a < b := by lib_natb_le [h])
    trivial
  exact h 0 0 (Nat.le_refl 0)

end LibNatBigLe

#print axioms LibNatBigLe.le_cancel
#print axioms LibNatBigLe.sound_le
#print axioms LibNatBigLe.use_hyp
#print axioms LibNatBigLe.le1
#print axioms LibNatBigLe.le2
#print axioms LibNatBigLe.le3
#print axioms LibNatBigLe.le4
#print axioms LibNatBigLe.le5
#print axioms LibNatBigLe.le7
#print axioms LibNatBigLe.le6

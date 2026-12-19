/-
  lib/NatBig.lean — T46 shared library: the tactic lib_natb for natural-number polynomial identities with large numeral
  coefficients. lib_nat (lib/Semi) writes a coefficient c as c equal monomials; here a normal form is a sorted list of
  pairs (monomial, coefficient), so coefficients cost one arithmetic operation.
    evT           value of a normal form;  insT_ev, addT_ev, mulM_ev, mulT_ev, powT_ev, nf_ev
    sound         equal normal forms give equal values
    lib_natb      closes a = b in Nat for expressions in +, *, numerals and numeral powers
  Lean 4 core only (the tactic uses `import Lean`), proofs by hand, no axioms.
-/
import lib.Semi

namespace LibNatBig
open LibSemi

/-- Value of an expression, numerals as themselves. -/
def ev (r : Nat → Nat) : E → Nat
  | .var i => r i
  | .const c => c
  | .add a b => ev r a + ev r b
  | .mul a b => ev r a * ev r b
  | .pow a n => ev r a ^ n

abbrev T := List (List Nat × Nat)

def evM (r : Nat → Nat) : List Nat → Nat
  | [] => 1
  | x :: l => r x * evM r l

def evT (r : Nat → Nat) : T → Nat
  | [] => 0
  | x :: t => x.2 * evM r x.1 + evT r t

def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: l, y :: m => cond (Nat.beq x y) (eqL l m) false

theorem eqL_eq : ∀ l m, eqL l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: l, y :: m, h => by
    have key : ∀ b, Nat.beq x y = b → cond b (eqL l m) false = true → x :: l = y :: m := fun b => by
      cases b with
      | false => exact fun _ h' => Bool.noConfusion h'
      | true => exact fun e h' => by rw [Nat.eq_of_beq_eq_true e, eqL_eq l m h']
    exact key _ rfl h

/-- Merge of two sorted monomials by insertion. -/
def mulL : List Nat → List Nat → List Nat
  | [], m => m
  | x :: l, m => insN x (mulL l m)

def insT (m : List Nat) (c : Nat) : T → T
  | [] => [(m, c)]
  | y :: t => cond (eqL m y.1) ((y.1, c + y.2) :: t) (cond (leL m y.1) ((m, c) :: y :: t) (y :: insT m c t))

def addT : T → T → T
  | [], q => q
  | x :: p, q => insT x.1 x.2 (addT p q)

def mulM (m : List Nat) (c : Nat) : T → T
  | [] => []
  | y :: t => insT (mulL m y.1) (c * y.2) (mulM m c t)

def mulT : T → T → T
  | [], _ => []
  | x :: p, q => addT (mulM x.1 x.2 q) (mulT p q)

def powT (p : T) : Nat → T
  | 0 => [([], 1)]
  | n + 1 => mulT (powT p n) p

def nf : E → T
  | .var i => [([i], 1)]
  | .const c => cond (Nat.beq c 0) [] [([], c)]
  | .add a b => addT (nf a) (nf b)
  | .mul a b => mulT (nf a) (nf b)
  | .pow a n => powT (nf a) n

variable (r : Nat → Nat)

theorem insN_ev (x : Nat) : ∀ l, evM r (insN x l) = r x * evM r l
  | [] => rfl
  | y :: l => by
    show evM r (cond (Nat.ble x y) (x :: y :: l) (y :: insN x l)) = r x * (r y * evM r l)
    cases Nat.ble x y with
    | true => rfl
    | false =>
      show r y * evM r (insN x l) = _
      rw [insN_ev x l]; generalize evM r l = z; generalize r x = a; generalize r y = b; lib_nat

theorem mulL_ev (m : List Nat) : ∀ l, evM r (mulL l m) = evM r l * evM r m
  | [] => (Nat.one_mul _).symm
  | x :: l => by
    show evM r (insN x (mulL l m)) = r x * evM r l * evM r m
    rw [insN_ev, mulL_ev m l]; generalize evM r l = a; generalize evM r m = b; generalize r x = c; lib_nat

theorem insT_ev (m : List Nat) (c : Nat) : ∀ t, evT r (insT m c t) = c * evM r m + evT r t
  | [] => rfl
  | y :: t => by
    have key : ∀ b, eqL m y.1 = b →
        evT r (cond b ((y.1, c + y.2) :: t) (cond (leL m y.1) ((m, c) :: y :: t) (y :: insT m c t))) = c * evM r m + (y.2 * evM r y.1 + evT r t) := fun b => by
      cases b with
      | true =>
        intro e
        rw [eqL_eq m y.1 e]
        show (c + y.2) * evM r y.1 + evT r t = _
        generalize evM r y.1 = a; generalize evT r t = b; generalize y.2 = d; lib_nat
      | false =>
        intro _
        cases leL m y.1 with
        | true => rfl
        | false =>
          show y.2 * evM r y.1 + evT r (insT m c t) = _
          rw [insT_ev m c t]; generalize y.2 * evM r y.1 = a; generalize evT r t = b; generalize c * evM r m = d; lib_nat
    exact key _ rfl

theorem addT_ev (q : T) : ∀ p, evT r (addT p q) = evT r p + evT r q
  | [] => (Nat.zero_add _).symm
  | x :: p => by
    show evT r (insT x.1 x.2 (addT p q)) = x.2 * evM r x.1 + evT r p + evT r q
    rw [insT_ev, addT_ev q p]; exact (Nat.add_assoc _ _ _).symm

theorem mulM_ev (m : List Nat) (c : Nat) : ∀ t, evT r (mulM m c t) = c * evM r m * evT r t
  | [] => rfl
  | y :: t => by
    show evT r (insT (mulL m y.1) (c * y.2) (mulM m c t)) = c * evM r m * (y.2 * evM r y.1 + evT r t)
    rw [insT_ev, mulM_ev m c t, mulL_ev]
    generalize evM r m = a; generalize evM r y.1 = b; generalize evT r t = d; generalize y.2 = e; lib_nat

theorem mulT_ev (q : T) : ∀ p, evT r (mulT p q) = evT r p * evT r q
  | [] => (Nat.zero_mul _).symm
  | x :: p => by
    show evT r (addT (mulM x.1 x.2 q) (mulT p q)) = (x.2 * evM r x.1 + evT r p) * evT r q
    rw [addT_ev, mulM_ev, mulT_ev q p]
    generalize x.2 * evM r x.1 = a; generalize evT r p = b; generalize evT r q = c; lib_nat

theorem powT_ev (p : T) : ∀ n, evT r (powT p n) = evT r p ^ n
  | 0 => rfl
  | n + 1 => by
    show evT r (mulT (powT p n) p) = evT r p ^ n * evT r p
    rw [mulT_ev, powT_ev p n]

/-- **The normal form has the value of the expression.** -/
theorem nf_ev : ∀ e, evT r (nf e) = ev r e
  | .var i => by show 1 * (r i * 1) + 0 = r i; generalize r i = a; lib_nat
  | .const c => by
    match c with
    | 0 => rfl
    | c + 1 => exact Nat.mul_one (c + 1)
  | .add a b => by show evT r (addT (nf a) (nf b)) = _; rw [addT_ev, nf_ev a, nf_ev b]; rfl
  | .mul a b => by show evT r (mulT (nf a) (nf b)) = _; rw [mulT_ev, nf_ev a, nf_ev b]; rfl
  | .pow a n => by show evT r (powT (nf a) n) = _; rw [powT_ev, nf_ev a]; rfl

/-- **Soundness.** -/
theorem sound (a b : E) (h : nf a = nf b) : ev r a = ev r b := by
  rw [← nf_ev r a, ← nf_ev r b, h]

namespace Tac
open Lean Meta Elab Tactic

/-- `lib_natb`: natural-number polynomial identities, large numeral coefficients allowed. -/
elab "lib_natb" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "lib_natb: goal is not an equality"
  unless ← isDefEq ty (mkConst ``Nat) do throwError "lib_natb: not a Nat equality"
  let ((a, ea), as1) ← (LibSemi.Tac.reify lhs).run #[]
  let ((b, eb), as2) ← (LibSemi.Tac.reify rhs).run as1
  unless nf a == nf b do throwError "lib_natb: normal forms differ"
  let natT := mkConst ``Nat
  let lst ← mkListLit natT as2.toList
  let rho := mkApp3 (mkConst ``LibSemi.asg) natT (mkNatLit 0) lst
  let nfa := mkApp (mkConst ``nf) ea
  let nfb := mkApp (mkConst ``nf) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``sound) #[rho, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end Tac

/-! ## Tests -/

theorem big1 (c x s z : Nat) : 14 * c * (x * x) * (30 * s) + 30240 * z = 210 * (144 * z + 2 * c * (x * x) * s) := by lib_natb

theorem big2 (k : Nat) : (k + 100) ^ 4 + 7 = k ^ 4 + 400 * k ^ 3 + 60000 * (k * k) + 4000000 * k + 100000007 := by lib_natb

/-- Rejects a false equality. -/
theorem big3 : True := by
  have h : ∀ _a : Nat, True := by
    intro a
    fail_if_success (have : 1000 * a = 1001 * a := by lib_natb)
    trivial
  exact h 0

end LibNatBig

#print axioms LibNatBig.eqL_eq
#print axioms LibNatBig.insN_ev
#print axioms LibNatBig.mulL_ev
#print axioms LibNatBig.insT_ev
#print axioms LibNatBig.addT_ev
#print axioms LibNatBig.mulM_ev
#print axioms LibNatBig.mulT_ev
#print axioms LibNatBig.powT_ev
#print axioms LibNatBig.nf_ev
#print axioms LibNatBig.sound
#print axioms LibNatBig.big1
#print axioms LibNatBig.big2
#print axioms LibNatBig.big3

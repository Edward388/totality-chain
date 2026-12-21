/-
  lib/SemiC.lean — T46 shared library: the natural-number tactic lib_natc, a variant of lib_nat (lib/Semi) whose normal
  form keeps a numeral as one coefficient instead of c unit monomials. Monomials carry a coefficient (PC = list of
  (monomial, coefficient)); products multiply coefficients with Nat.mul, equal monomials are merged with Nat.add and
  zero coefficients dropped, so goals with large numerals (a + 513 = …) stay small for the kernel. Same goals and the
  same reader (LibSemi.Tac.reify) as lib_nat; soundness soundC in every commutative semiring.
    cst_add, cst_mul, cst_one, PC, mulMonoC, mulPC, powPC, nf0C, insC, sortC, addIn, combC, dropZ, nfC, evalPC,
    beqL_eq, soundC, lib_natc
  Lean 4 core only (tactic uses import Lean), proofs by hand, no axioms.
-/
import lib.Semi

namespace LibSemiC
open LibSemi

abbrev PC := List (List Nat × Nat)

def mulMonoC (t : List Nat × Nat) (q : PC) : PC := q.map (fun u => (sortN (t.1 ++ u.1), t.2 * u.2))

def mulPC : PC → PC → PC
  | [], _ => []
  | t :: p, q => mulMonoC t q ++ mulPC p q

def powPC (p : PC) : Nat → PC
  | 0 => [([], 1)]
  | n + 1 => mulPC (powPC p n) p

def nf0C : E → PC
  | .var i => [([i], 1)]
  | .const c => [([], c)]
  | .add a b => nf0C a ++ nf0C b
  | .mul a b => mulPC (nf0C a) (nf0C b)
  | .pow a n => powPC (nf0C a) n

def insC (x : List Nat × Nat) : PC → PC
  | [] => [x]
  | y :: l => cond (leL x.1 y.1) (x :: y :: l) (y :: insC x l)

def sortC : PC → PC
  | [] => []
  | x :: l => insC x (sortC l)

def beqL : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: l, y :: m => Nat.beq x y && beqL l m

def addIn (x : List Nat × Nat) : PC → PC
  | [] => [x]
  | y :: l => cond (beqL x.1 y.1) ((x.1, x.2 + y.2) :: l) (x :: y :: l)

def combC : PC → PC
  | [] => []
  | x :: l => addIn x (combC l)

def dropZ : PC → PC
  | [] => []
  | x :: l => cond (Nat.beq x.2 0) (dropZ l) (x :: dropZ l)

def nfC (e : E) : PC := dropZ (combC (sortC (nf0C e)))

section Sound
variable {R : Type} (K : CSemi R)

theorem cst_add (a : Nat) : ∀ b : Nat, cst K (a + b) = K.add (cst K a) (cst K b)
  | 0 => (add_zero' K _).symm
  | b + 1 => by
    show K.add (cst K (a + b)) K.one = K.add (cst K a) (K.add (cst K b) K.one)
    rw [cst_add a b, K.add_assoc]

theorem cst_one : cst K 1 = K.one := K.zero_add _

theorem cst_mul (a : Nat) : ∀ b : Nat, cst K (a * b) = K.mul (cst K a) (cst K b)
  | 0 => (mul_zero' K _).symm
  | b + 1 => by
    show cst K (a * b + a) = K.mul (cst K a) (K.add (cst K b) K.one)
    rw [cst_add, cst_mul a b, K.distrib, mul_one']

def evalPC (ρ : Nat → R) : PC → R
  | [] => K.zero
  | t :: p => K.add (K.mul (cst K t.2) (evalM K ρ t.1)) (evalPC ρ p)

theorem evalPC_append (ρ : Nat → R) : ∀ p q, evalPC K ρ (p ++ q) = K.add (evalPC K ρ p) (evalPC K ρ q)
  | [], q => (K.zero_add _).symm
  | t :: p, q => by
    show K.add _ (evalPC K ρ (p ++ q)) = K.add (K.add _ (evalPC K ρ p)) (evalPC K ρ q)
    rw [evalPC_append ρ p q, K.add_assoc]

theorem mul4 (a b c d : R) : K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := by
  rw [K.mul_assoc, mul_left_comm' K b c d, ← K.mul_assoc]

theorem evalPC_mulMono (ρ : Nat → R) (t : List Nat × Nat) : ∀ q,
    evalPC K ρ (mulMonoC t q) = K.mul (K.mul (cst K t.2) (evalM K ρ t.1)) (evalPC K ρ q)
  | [] => (mul_zero' K _).symm
  | u :: q => by
    show K.add (K.mul (cst K (t.2 * u.2)) (evalM K ρ (sortN (t.1 ++ u.1)))) (evalPC K ρ (mulMonoC t q)) =
      K.mul (K.mul (cst K t.2) (evalM K ρ t.1)) (K.add (K.mul (cst K u.2) (evalM K ρ u.1)) (evalPC K ρ q))
    rw [evalM_sortN, evalM_append, cst_mul, evalPC_mulMono ρ t q, K.distrib, mul4 K (cst K t.2) (evalM K ρ t.1)]

theorem evalPC_mulPC (ρ : Nat → R) : ∀ p q, evalPC K ρ (mulPC p q) = K.mul (evalPC K ρ p) (evalPC K ρ q)
  | [], q => (K.zero_mul _).symm
  | t :: p, q => by
    show evalPC K ρ (mulMonoC t q ++ mulPC p q) = K.mul (K.add _ (evalPC K ρ p)) (evalPC K ρ q)
    rw [evalPC_append, evalPC_mulMono, evalPC_mulPC ρ p q, right_distrib']

theorem evalPC_powPC (ρ : Nat → R) (p : PC) : ∀ n, evalPC K ρ (powPC p n) = pw K (evalPC K ρ p) n
  | 0 => by
    show K.add (K.mul (cst K 1) K.one) K.zero = K.one
    rw [add_zero', mul_one', cst_one]
  | n + 1 => by
    show evalPC K ρ (mulPC (powPC p n) p) = K.mul (pw K (evalPC K ρ p) n) (evalPC K ρ p)
    rw [evalPC_mulPC, evalPC_powPC ρ p n]

theorem eval_nf0C (ρ : Nat → R) : ∀ e, eval K ρ e = evalPC K ρ (nf0C e)
  | .var i => by
    show ρ i = K.add (K.mul (cst K 1) (K.mul (ρ i) K.one)) K.zero
    rw [add_zero', mul_one', cst_one, K.one_mul]
  | .const c => by
    show cst K c = K.add (K.mul (cst K c) K.one) K.zero
    rw [add_zero', mul_one']
  | .add a b => by
    show K.add (eval K ρ a) (eval K ρ b) = evalPC K ρ (nf0C a ++ nf0C b)
    rw [evalPC_append, eval_nf0C ρ a, eval_nf0C ρ b]
  | .mul a b => by
    show K.mul (eval K ρ a) (eval K ρ b) = evalPC K ρ (mulPC (nf0C a) (nf0C b))
    rw [evalPC_mulPC, eval_nf0C ρ a, eval_nf0C ρ b]
  | .pow a n => by
    show pw K (eval K ρ a) n = evalPC K ρ (powPC (nf0C a) n)
    rw [evalPC_powPC, eval_nf0C ρ a]

theorem evalPC_insC (ρ : Nat → R) (x : List Nat × Nat) : ∀ p,
    evalPC K ρ (insC x p) = K.add (K.mul (cst K x.2) (evalM K ρ x.1)) (evalPC K ρ p)
  | [] => rfl
  | y :: l => by
    show evalPC K ρ (cond (leL x.1 y.1) (x :: y :: l) (y :: insC x l)) = _
    cases leL x.1 y.1 with
    | true => rfl
    | false =>
      show K.add _ (evalPC K ρ (insC x l)) = K.add _ (K.add _ (evalPC K ρ l))
      rw [evalPC_insC ρ x l, add_left_comm']

theorem evalPC_sortC (ρ : Nat → R) : ∀ p, evalPC K ρ (sortC p) = evalPC K ρ p
  | [] => rfl
  | x :: l => by
    show evalPC K ρ (insC x (sortC l)) = K.add _ (evalPC K ρ l)
    rw [evalPC_insC, evalPC_sortC ρ l]

theorem beqL_eq : ∀ a b : List Nat, beqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: l, y :: m, h => by
    have h' : (Nat.beq x y && beqL l m) = true := h
    cases hx : Nat.beq x y with
    | false => rw [hx] at h'; exact nomatch h'
    | true =>
      rw [hx] at h'
      rw [Nat.eq_of_beq_eq_true hx, beqL_eq l m h']

theorem evalPC_addIn (ρ : Nat → R) (x : List Nat × Nat) : ∀ p,
    evalPC K ρ (addIn x p) = K.add (K.mul (cst K x.2) (evalM K ρ x.1)) (evalPC K ρ p)
  | [] => rfl
  | y :: l => by
    show evalPC K ρ (cond (beqL x.1 y.1) ((x.1, x.2 + y.2) :: l) (x :: y :: l)) = _
    cases hb : beqL x.1 y.1 with
    | false => rfl
    | true =>
      show K.add (K.mul (cst K (x.2 + y.2)) (evalM K ρ x.1)) (evalPC K ρ l) =
        K.add (K.mul (cst K x.2) (evalM K ρ x.1)) (K.add (K.mul (cst K y.2) (evalM K ρ y.1)) (evalPC K ρ l))
      rw [← beqL_eq x.1 y.1 hb, cst_add, right_distrib', K.add_assoc]

theorem evalPC_combC (ρ : Nat → R) : ∀ p, evalPC K ρ (combC p) = evalPC K ρ p
  | [] => rfl
  | x :: l => by
    show evalPC K ρ (addIn x (combC l)) = K.add _ (evalPC K ρ l)
    rw [evalPC_addIn, evalPC_combC ρ l]

theorem evalPC_dropZ (ρ : Nat → R) : ∀ p, evalPC K ρ (dropZ p) = evalPC K ρ p
  | [] => rfl
  | x :: l => by
    show evalPC K ρ (cond (Nat.beq x.2 0) (dropZ l) (x :: dropZ l)) = K.add _ (evalPC K ρ l)
    cases hz : Nat.beq x.2 0 with
    | true =>
      show evalPC K ρ (dropZ l) = _
      rw [evalPC_dropZ ρ l, Nat.eq_of_beq_eq_true hz]
      show _ = K.add (K.mul K.zero (evalM K ρ x.1)) (evalPC K ρ l)
      rw [K.zero_mul, K.zero_add]
    | false =>
      show K.add _ (evalPC K ρ (dropZ l)) = _
      rw [evalPC_dropZ ρ l]

theorem evalPC_nfC (ρ : Nat → R) (e : E) : evalPC K ρ (nfC e) = eval K ρ e := by
  unfold nfC
  rw [evalPC_dropZ, evalPC_combC, evalPC_sortC, eval_nf0C]

/-- **Soundness.** -/
theorem soundC (ρ : Nat → R) (a b : E) (h : nfC a = nfC b) : eval K ρ a = eval K ρ b := by
  rw [← evalPC_nfC K ρ a, ← evalPC_nfC K ρ b, h]

end Sound

namespace TacC
open Lean Meta Elab Tactic

/-- lib_natc: as lib_nat, with numerals kept as coefficients. -/
elab "lib_natc" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "lib_natc: goal is not an equality"
  unless ← isDefEq ty (mkConst ``Nat) do throwError "lib_natc: not a Nat equality"
  let ((a, ea), as1) ← (LibSemi.Tac.reify lhs).run #[]
  let ((b, eb), as2) ← (LibSemi.Tac.reify rhs).run as1
  unless decide (nfC a = nfC b) do throwError "lib_natc: normal forms differ"
  let natT := mkConst ``Nat
  let K := mkConst ``natS
  let lst ← mkListLit natT as2.toList
  let ρ := mkApp3 (mkConst ``asg) natT (mkNatLit 0) lst
  let nfa := mkApp (mkConst ``nfC) ea
  let nfb := mkApp (mkConst ``nfC) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``soundC) #[natT, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end TacC

theorem exC1 (a b c d e f g : Nat) : a + b + c + d + e + f + g + 513 = g + f + e + d + c + b + a + 500 + 13 := by lib_natc

theorem exC2 (a b : Nat) : (a + 1000) * (b + 3) = a * b + 3 * a + 1000 * b + 3000 := by lib_natc

theorem exC3 (a b c : Nat) : (a + b) * (a + b) + 2 * c = a * a + 2 * (a * b + c) + b ^ 2 := by lib_natc

end LibSemiC

#print axioms LibSemiC.cst_add
#print axioms LibSemiC.cst_one
#print axioms LibSemiC.cst_mul
#print axioms LibSemiC.evalPC_append
#print axioms LibSemiC.mul4
#print axioms LibSemiC.evalPC_mulMono
#print axioms LibSemiC.evalPC_mulPC
#print axioms LibSemiC.evalPC_powPC
#print axioms LibSemiC.eval_nf0C
#print axioms LibSemiC.evalPC_insC
#print axioms LibSemiC.evalPC_sortC
#print axioms LibSemiC.beqL_eq
#print axioms LibSemiC.evalPC_addIn
#print axioms LibSemiC.evalPC_combC
#print axioms LibSemiC.evalPC_dropZ
#print axioms LibSemiC.evalPC_nfC
#print axioms LibSemiC.soundC
#print axioms LibSemiC.exC1
#print axioms LibSemiC.exC2
#print axioms LibSemiC.exC3

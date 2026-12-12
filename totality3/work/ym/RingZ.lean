/-
  ym/RingZ — a commutative-ring identity checker with Nat-pair coefficients (`ring_z` tactic).
  `lib_ring` expands every integer coefficient c into |c| unit monomials, so identities with coefficients in the
  hundreds (D·D certificates of G44 (A)) cost minutes in the kernel. Here a term is (p, q, m) with value
  (castN p − castN q)·m: constants stay single terms, products multiply the pairs, and the check is
      every coefficient of collect (nf0 (a − b)) has p = q        (Nat.beq, GMP-accelerated in the kernel).
  No canonical form, no Int arithmetic, no subtraction on Nat. Same expression type and reification as lib_ring.
  Lean 4 core only, no axioms.
-/
import lib.RingTac

namespace RingZ

open DetChain LibRing

/-- a term (p, q, m) stands for (p − q)·m -/
abbrev TZ := Nat × Nat × List Nat
abbrev PZ := List TZ

def mulTZ (a b : TZ) : TZ := (a.1 * b.1 + a.2.1 * b.2.1, a.1 * b.2.1 + a.2.1 * b.1, sortN (a.2.2 ++ b.2.2))

def mulPZ : PZ → PZ → PZ
  | [], _ => []
  | a :: p, q => q.map (mulTZ a) ++ mulPZ p q

def negPZ (p : PZ) : PZ := p.map (fun t => (t.2.1, t.1, t.2.2))

def powPZ (p : PZ) : Nat → PZ
  | 0 => [(1, 0, [])]
  | n + 1 => mulPZ (powPZ p n) p

def constZ : Int → PZ
  | .ofNat n => [(n, 0, [])]
  | .negSucc n => [(0, n + 1, [])]

def nf0 : E → PZ
  | .var i => [(1, 0, [i])]
  | .zero => []
  | .one => [(1, 0, [])]
  | .const c => constZ c
  | .add a b => nf0 a ++ nf0 b
  | .mul a b => mulPZ (nf0 a) (nf0 b)
  | .neg a => negPZ (nf0 a)
  | .sub a b => nf0 a ++ negPZ (nf0 b)
  | .pow a n => powPZ (nf0 a) n

/-- add a term into an association list keyed by the (sorted) monomial -/
def ins (t : TZ) : PZ → PZ
  | [] => [t]
  | u :: p => cond (eqL t.2.2 u.2.2) ((t.1 + u.1, t.2.1 + u.2.1, u.2.2) :: p) (u :: ins t p)

def collect : PZ → PZ
  | [] => []
  | t :: p => ins t (collect p)

def allZ : PZ → Bool
  | [] => true
  | t :: p => Nat.beq t.1 t.2.1 && allZ p

/-- the check run by `ring_z` -/
def check (a b : E) : Bool := allZ (collect (nf0 (.sub a b)))

section Sound
variable {R : Type} (K : CRing R)

theorem castN_add (a : Nat) : ∀ b, castN K (a + b) = K.add (castN K a) (castN K b)
  | 0 => by show castN K a = K.add (castN K a) K.zero; lib_ring
  | b + 1 => by
    show K.add K.one (castN K (a + b)) = K.add (castN K a) (K.add K.one (castN K b))
    rw [castN_add a b]; lib_ring

theorem castN_mul (a : Nat) : ∀ b, castN K (a * b) = K.mul (castN K a) (castN K b)
  | 0 => by show K.zero = K.mul (castN K a) K.zero; lib_ring
  | b + 1 => by
    show castN K (a * b + a) = K.mul (castN K a) (K.add K.one (castN K b))
    rw [castN_add, castN_mul a b]; lib_ring

def evalTZ (ρ : Nat → R) (t : TZ) : R := K.mul (sub K (castN K t.1) (castN K t.2.1)) (evalM K ρ t.2.2)

def evalPZ (ρ : Nat → R) : PZ → R
  | [] => K.zero
  | t :: p => K.add (evalTZ K ρ t) (evalPZ ρ p)

theorem evalPZ_append (ρ : Nat → R) : ∀ p q, evalPZ K ρ (p ++ q) = K.add (evalPZ K ρ p) (evalPZ K ρ q)
  | [], q => by show evalPZ K ρ q = K.add K.zero (evalPZ K ρ q); lib_ring
  | t :: p, q => by
    show K.add (evalTZ K ρ t) (evalPZ K ρ (p ++ q)) = K.add (K.add (evalTZ K ρ t) (evalPZ K ρ p)) (evalPZ K ρ q)
    rw [evalPZ_append ρ p q]; lib_ring

theorem evalTZ_mul (ρ : Nat → R) (a b : TZ) : evalTZ K ρ (mulTZ a b) = K.mul (evalTZ K ρ a) (evalTZ K ρ b) := by
  show K.mul (sub K (castN K (a.1 * b.1 + a.2.1 * b.2.1)) (castN K (a.1 * b.2.1 + a.2.1 * b.1)))
      (evalM K ρ (sortN (a.2.2 ++ b.2.2))) = K.mul (K.mul (sub K (castN K a.1) (castN K a.2.1)) (evalM K ρ a.2.2))
        (K.mul (sub K (castN K b.1) (castN K b.2.1)) (evalM K ρ b.2.2))
  rw [evalM_sortN, evalM_append, castN_add, castN_add, castN_mul, castN_mul, castN_mul, castN_mul]
  lib_ring

theorem evalPZ_map_mul (ρ : Nat → R) (a : TZ) : ∀ q, evalPZ K ρ (q.map (mulTZ a)) = K.mul (evalTZ K ρ a) (evalPZ K ρ q)
  | [] => by show K.zero = K.mul (evalTZ K ρ a) K.zero; lib_ring
  | u :: q => by
    show K.add (evalTZ K ρ (mulTZ a u)) (evalPZ K ρ (q.map (mulTZ a))) = K.mul (evalTZ K ρ a) (K.add (evalTZ K ρ u) (evalPZ K ρ q))
    rw [evalTZ_mul, evalPZ_map_mul ρ a q]; lib_ring

theorem evalPZ_mulPZ (ρ : Nat → R) : ∀ p q, evalPZ K ρ (mulPZ p q) = K.mul (evalPZ K ρ p) (evalPZ K ρ q)
  | [], q => by show K.zero = K.mul K.zero (evalPZ K ρ q); lib_ring
  | a :: p, q => by
    show evalPZ K ρ (q.map (mulTZ a) ++ mulPZ p q) = K.mul (K.add (evalTZ K ρ a) (evalPZ K ρ p)) (evalPZ K ρ q)
    rw [evalPZ_append, evalPZ_map_mul, evalPZ_mulPZ ρ p q]; lib_ring

theorem evalPZ_negPZ (ρ : Nat → R) : ∀ p, evalPZ K ρ (negPZ p) = K.neg (evalPZ K ρ p)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | t :: p => by
    show K.add (K.mul (sub K (castN K t.2.1) (castN K t.1)) (evalM K ρ t.2.2)) (evalPZ K ρ (negPZ p))
      = K.neg (K.add (K.mul (sub K (castN K t.1) (castN K t.2.1)) (evalM K ρ t.2.2)) (evalPZ K ρ p))
    rw [evalPZ_negPZ ρ p]; lib_ring

theorem evalPZ_powPZ (ρ : Nat → R) (p : PZ) : ∀ n, evalPZ K ρ (powPZ p n) = pw K (evalPZ K ρ p) n
  | 0 => by show K.add (K.mul (sub K (K.add K.one K.zero) K.zero) K.one) K.zero = K.one; lib_ring
  | n + 1 => by
    show evalPZ K ρ (mulPZ (powPZ p n) p) = K.mul (pw K (evalPZ K ρ p) n) (evalPZ K ρ p)
    rw [evalPZ_mulPZ, evalPZ_powPZ ρ p n]

theorem evalPZ_constZ (ρ : Nat → R) : ∀ c, evalPZ K ρ (constZ c) = castZ K c
  | .ofNat n => by show K.add (K.mul (sub K (castN K n) K.zero) K.one) K.zero = castN K n; lib_ring
  | .negSucc n => by
    show K.add (K.mul (sub K K.zero (castN K (n + 1))) K.one) K.zero = K.neg (castN K (n + 1)); lib_ring

theorem eval_nf0 (ρ : Nat → R) : ∀ e, eval K ρ e = evalPZ K ρ (nf0 e)
  | .var i => by show ρ i = K.add (K.mul (sub K (K.add K.one K.zero) K.zero) (K.mul (ρ i) K.one)) K.zero; lib_ring
  | .zero => rfl
  | .one => by show K.one = K.add (K.mul (sub K (K.add K.one K.zero) K.zero) K.one) K.zero; lib_ring
  | .const c => (evalPZ_constZ K ρ c).symm
  | .add a b => by
    show K.add (eval K ρ a) (eval K ρ b) = evalPZ K ρ (nf0 a ++ nf0 b)
    rw [evalPZ_append, ← eval_nf0 ρ a, ← eval_nf0 ρ b]
  | .mul a b => by
    show K.mul (eval K ρ a) (eval K ρ b) = evalPZ K ρ (mulPZ (nf0 a) (nf0 b))
    rw [evalPZ_mulPZ, ← eval_nf0 ρ a, ← eval_nf0 ρ b]
  | .neg a => by
    show K.neg (eval K ρ a) = evalPZ K ρ (negPZ (nf0 a))
    rw [evalPZ_negPZ, ← eval_nf0 ρ a]
  | .sub a b => by
    show sub K (eval K ρ a) (eval K ρ b) = evalPZ K ρ (nf0 a ++ negPZ (nf0 b))
    rw [evalPZ_append, evalPZ_negPZ, ← eval_nf0 ρ a, ← eval_nf0 ρ b]; rfl
  | .pow a n => by
    show pw K (eval K ρ a) n = evalPZ K ρ (powPZ (nf0 a) n)
    rw [evalPZ_powPZ, ← eval_nf0 ρ a]

theorem evalPZ_ins (ρ : Nat → R) (t : TZ) : ∀ p, evalPZ K ρ (ins t p) = K.add (evalTZ K ρ t) (evalPZ K ρ p)
  | [] => rfl
  | u :: p => by
    show evalPZ K ρ (cond (eqL t.2.2 u.2.2) ((t.1 + u.1, t.2.1 + u.2.1, u.2.2) :: p) (u :: ins t p))
      = K.add (evalTZ K ρ t) (K.add (evalTZ K ρ u) (evalPZ K ρ p))
    cases h : eqL t.2.2 u.2.2 with
    | true =>
      show K.add (K.mul (sub K (castN K (t.1 + u.1)) (castN K (t.2.1 + u.2.1))) (evalM K ρ u.2.2)) (evalPZ K ρ p)
        = K.add (K.mul (sub K (castN K t.1) (castN K t.2.1)) (evalM K ρ t.2.2))
            (K.add (K.mul (sub K (castN K u.1) (castN K u.2.1)) (evalM K ρ u.2.2)) (evalPZ K ρ p))
      rw [eqL_eq _ _ h, castN_add, castN_add]; lib_ring
    | false =>
      show K.add (evalTZ K ρ u) (evalPZ K ρ (ins t p)) = K.add (evalTZ K ρ t) (K.add (evalTZ K ρ u) (evalPZ K ρ p))
      rw [evalPZ_ins ρ t p]; lib_ring

theorem evalPZ_collect (ρ : Nat → R) : ∀ p, evalPZ K ρ (collect p) = evalPZ K ρ p
  | [] => rfl
  | t :: p => by
    show evalPZ K ρ (ins t (collect p)) = K.add (evalTZ K ρ t) (evalPZ K ρ p)
    rw [evalPZ_ins, evalPZ_collect ρ p]

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact absurd h (by intro e; cases e)
  | true => rfl

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact absurd h (by intro e; cases e)
  | true => exact h

theorem evalPZ_allZ (ρ : Nat → R) : ∀ p, allZ p = true → evalPZ K ρ p = K.zero
  | [], _ => rfl
  | t :: p, h => by
    show K.add (K.mul (sub K (castN K t.1) (castN K t.2.1)) (evalM K ρ t.2.2)) (evalPZ K ρ p) = K.zero
    rw [beq_eq' _ _ (and_l h), evalPZ_allZ ρ p (and_r h)]; lib_ring

/-- **soundness**: if every collected coefficient of a − b vanishes, a and b have the same value in every ring -/
theorem sound (ρ : Nat → R) (a b : E) (h : check a b = true) : eval K ρ a = eval K ρ b := by
  have z : eval K ρ (.sub a b) = K.zero := by
    rw [eval_nf0, ← evalPZ_collect]; exact evalPZ_allZ K ρ _ h
  have e : eval K ρ a = K.add (eval K ρ (.sub a b)) (eval K ρ b) := by
    show eval K ρ a = K.add (sub K (eval K ρ a) (eval K ρ b)) (eval K ρ b); lib_ring
  rw [e, z]; lib_ring

end Sound

end RingZ

namespace RingZ.Tac
open Lean Meta Elab Tactic LibRing LibRing.Tac

/-- `ring_z`: closes a CRing equality like `lib_ring`, with coefficients kept as numbers (fast for large coefficients). -/
elab "ring_z" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, rhs) := t.eq? | throwError "ring_z: the goal is not an equality"
  let some (R, K) := (findK lhs).orElse (fun _ => findK rhs)
    | throwError "ring_z: no CRing operation found"
  let ((a, ea), as1) ← (reify lhs).run #[]
  let ((b, eb), as2) ← (reify rhs).run as1
  unless RingZ.check a b do
    throwError "ring_z: the two sides differ as integer polynomials"
  let lst ← mkListLit R as2.toList
  let ρ := mkApp3 (mkConst ``LibRing.asg) R K lst
  let chk := mkApp2 (mkConst ``RingZ.check) ea eb
  let h ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq chk (mkConst ``Bool.true))
  let pf := mkAppN (mkConst ``RingZ.sound) #[R, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end RingZ.Tac

section Tests
open DetChain LibRing
variable {R : Type} (K : CRing R)

theorem RingZ.test1 (x y : R) : K.mul (sub K x y) (K.add x y) = sub K (K.mul x x) (K.mul y y) := by ring_z

theorem RingZ.test2 (x y : R) :
    K.mul (castN K 296) (K.mul (sub K x y) (sub K x y))
      = K.add (K.mul (castN K 296) (K.mul x x)) (sub K (K.mul (castN K 296) (K.mul y y)) (K.mul (castN K 592) (K.mul x y))) := by
  ring_z

theorem RingZ.test3 (x : R) : K.add (sub K (K.mul (castZ K 2) x) (K.mul (castZ K 5) x)) (K.mul (castZ K 3) x) = K.zero := by ring_z

end Tests

#print axioms RingZ.castN_add
#print axioms RingZ.castN_mul
#print axioms RingZ.evalTZ_mul
#print axioms RingZ.evalPZ_mulPZ
#print axioms RingZ.eval_nf0
#print axioms RingZ.evalPZ_ins
#print axioms RingZ.evalPZ_collect
#print axioms RingZ.evalPZ_allZ
#print axioms RingZ.sound
#print axioms RingZ.test1
#print axioms RingZ.test2
#print axioms RingZ.test3

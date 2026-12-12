/-
  ym/RingZT — the `ring_z` identity check with the coefficient collection done in a binary search tree.
  RingZ.collect inserts each of the n raw terms into an association list by a linear scan (O(n·m) monomial
  comparisons for m distinct monomials), which dominates the kernel cost of large certificates (LCL14n9:
  n ≈ 13,000 raw terms, m ≈ 1,400).  Here the terms go into a tree ordered by a numeric hash of the monomial
  (ties to the right), so one insertion compares about log m monomials; identical monomials follow the same
  path and are merged at their node.  Soundness needs only that insertion preserves the value:
      evalT (insT t T) = evalTZ t + evalT T,   allT T = true ⇒ evalT T = 0,
      sound :  checkT a b = true  ⇒  eval ρ a = eval ρ b.
  Same reification and term normal form (RingZ.nf0) as `ring_z`.  Lean 4 core only, no axioms.
-/
import ym.RingZ

namespace RingZT

open DetChain LibRing RingZ

/-- a numeric hash of a monomial (sorted atom list) -/
def hashL : List Nat → Nat
  | [] => 7
  | i :: l => (hashL l * 1000003 + i + 1) % 2305843009213693951

inductive TT where
  | leaf : TT
  | node : TT → TZ → TT → TT

/-- insert a term, merging it into the node with the same monomial -/
def insT (t : TZ) (h : Nat) : TT → TT
  | .leaf => .node .leaf t .leaf
  | .node l u r =>
    cond (eqL t.2.2 u.2.2) (.node l (t.1 + u.1, t.2.1 + u.2.1, u.2.2) r)
      (cond (Nat.blt h (hashL u.2.2)) (.node (insT t h l) u r) (.node l u (insT t h r)))

def build : PZ → TT
  | [] => .leaf
  | t :: p => insT t (hashL t.2.2) (build p)

def allT : TT → Bool
  | .leaf => true
  | .node l u r => allT l && (Nat.beq u.1 u.2.1 && allT r)

/-- the check run by `ring_zt` -/
def checkT (a b : E) : Bool := allT (build (RingZ.nf0 (.sub a b)))

section Sound
variable {R : Type} (K : CRing R)

def evalT (ρ : Nat → R) : TT → R
  | .leaf => K.zero
  | .node l u r => K.add (evalT ρ l) (K.add (evalTZ K ρ u) (evalT ρ r))

theorem evalT_insT (ρ : Nat → R) (t : TZ) (h : Nat) :
    ∀ T, evalT K ρ (insT t h T) = K.add (evalTZ K ρ t) (evalT K ρ T)
  | .leaf => by
    show K.add K.zero (K.add (evalTZ K ρ t) K.zero) = K.add (evalTZ K ρ t) K.zero
    rw [K.zero_add]
  | .node l u r => by
    show evalT K ρ (cond (eqL t.2.2 u.2.2) (.node l (t.1 + u.1, t.2.1 + u.2.1, u.2.2) r)
        (cond (Nat.blt h (hashL u.2.2)) (.node (insT t h l) u r) (.node l u (insT t h r))))
      = K.add (evalTZ K ρ t) (K.add (evalT K ρ l) (K.add (evalTZ K ρ u) (evalT K ρ r)))
    cases e : eqL t.2.2 u.2.2 with
    | true =>
      show K.add (evalT K ρ l) (K.add (K.mul (sub K (castN K (t.1 + u.1)) (castN K (t.2.1 + u.2.1))) (evalM K ρ u.2.2))
          (evalT K ρ r))
        = K.add (K.mul (sub K (castN K t.1) (castN K t.2.1)) (evalM K ρ t.2.2))
            (K.add (evalT K ρ l) (K.add (K.mul (sub K (castN K u.1) (castN K u.2.1)) (evalM K ρ u.2.2)) (evalT K ρ r)))
      rw [eqL_eq _ _ e, castN_add, castN_add]
      generalize evalT K ρ l = A; generalize evalT K ρ r = B; generalize evalM K ρ u.2.2 = M
      lib_ring
    | false =>
      cases e2 : Nat.blt h (hashL u.2.2) with
      | true =>
        show K.add (evalT K ρ (insT t h l)) (K.add (evalTZ K ρ u) (evalT K ρ r))
          = K.add (evalTZ K ρ t) (K.add (evalT K ρ l) (K.add (evalTZ K ρ u) (evalT K ρ r)))
        rw [evalT_insT ρ t h l]
        generalize evalT K ρ l = A; generalize evalT K ρ r = B
        generalize evalTZ K ρ u = U; generalize evalTZ K ρ t = V
        lib_ring
      | false =>
        show K.add (evalT K ρ l) (K.add (evalTZ K ρ u) (evalT K ρ (insT t h r)))
          = K.add (evalTZ K ρ t) (K.add (evalT K ρ l) (K.add (evalTZ K ρ u) (evalT K ρ r)))
        rw [evalT_insT ρ t h r]
        generalize evalT K ρ l = A; generalize evalT K ρ r = B
        generalize evalTZ K ρ u = U; generalize evalTZ K ρ t = V
        lib_ring

theorem evalT_build (ρ : Nat → R) : ∀ p, evalT K ρ (build p) = evalPZ K ρ p
  | [] => rfl
  | t :: p => by
    show evalT K ρ (insT t (hashL t.2.2) (build p)) = K.add (evalTZ K ρ t) (evalPZ K ρ p)
    rw [evalT_insT, evalT_build ρ p]

theorem evalT_allT (ρ : Nat → R) : ∀ T, allT T = true → evalT K ρ T = K.zero
  | .leaf, _ => rfl
  | .node l u r, h => by
    have hl : allT l = true := and_l h
    have hu : Nat.beq u.1 u.2.1 = true := and_l (and_r h)
    have hr : allT r = true := and_r (and_r h)
    show K.add (evalT K ρ l) (K.add (K.mul (sub K (castN K u.1) (castN K u.2.1)) (evalM K ρ u.2.2)) (evalT K ρ r)) = K.zero
    rw [evalT_allT ρ l hl, evalT_allT ρ r hr, beq_eq' _ _ hu]
    generalize evalM K ρ u.2.2 = M; generalize castN K u.2.1 = c
    lib_ring

/-- **soundness**: if every tree-collected coefficient of a − b vanishes, a and b agree in every ring -/
theorem sound (ρ : Nat → R) (a b : E) (h : checkT a b = true) : eval K ρ a = eval K ρ b := by
  have z : eval K ρ (.sub a b) = K.zero := by
    rw [RingZ.eval_nf0, ← evalT_build]; exact evalT_allT K ρ _ h
  have e : eval K ρ a = K.add (eval K ρ (.sub a b)) (eval K ρ b) := by
    show eval K ρ a = K.add (sub K (eval K ρ a) (eval K ρ b)) (eval K ρ b); lib_ring
  rw [e, z]; lib_ring

end Sound

end RingZT

namespace RingZT.Tac
open Lean Meta Elab Tactic LibRing LibRing.Tac

/-- `ring_zt`: `ring_z` with tree collection (for identities with many thousands of raw terms). -/
elab "ring_zt" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, rhs) := t.eq? | throwError "ring_zt: the goal is not an equality"
  let some (R, K) := (findK lhs).orElse (fun _ => findK rhs)
    | throwError "ring_zt: no CRing operation found"
  let ((a, ea), as1) ← (reify lhs).run #[]
  let ((b, eb), as2) ← (reify rhs).run as1
  unless RingZT.checkT a b do
    throwError "ring_zt: the two sides differ as integer polynomials"
  let lst ← mkListLit R as2.toList
  let ρ := mkApp3 (mkConst ``LibRing.asg) R K lst
  let chk := mkApp2 (mkConst ``RingZT.checkT) ea eb
  let h ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq chk (mkConst ``Bool.true))
  let pf := mkAppN (mkConst ``RingZT.sound) #[R, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end RingZT.Tac

section Tests
open DetChain LibRing
variable {R : Type} (K : CRing R)

theorem RingZT.test1 (x y : R) : K.mul (sub K x y) (K.add x y) = sub K (K.mul x x) (K.mul y y) := by ring_zt

theorem RingZT.test2 (x y : R) :
    K.mul (castN K 296) (K.mul (sub K x y) (sub K x y))
      = K.add (K.mul (castN K 296) (K.mul x x)) (sub K (K.mul (castN K 296) (K.mul y y)) (K.mul (castN K 592) (K.mul x y))) := by
  ring_zt

theorem RingZT.test3 (x : R) : K.add (sub K (K.mul (castZ K 2) x) (K.mul (castZ K 5) x)) (K.mul (castZ K 3) x) = K.zero := by ring_zt

end Tests

#print axioms RingZT.evalT_insT
#print axioms RingZT.evalT_build
#print axioms RingZT.evalT_allT
#print axioms RingZT.sound
#print axioms RingZT.test1
#print axioms RingZT.test2
#print axioms RingZT.test3

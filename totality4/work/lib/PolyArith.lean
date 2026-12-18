/-
  lib/PolyArith.lean — T46 shared library: arithmetic of coefficient-list polynomials (Horner evaluation of
  lib/PolyShift) and comparison certificates.
    mulL, ev_mulL        ev (p · q) x = ev p x · ev q x
    negL1, subL, ev_negL1, ev_subL     negation and difference
    powL, ev_powL        ev (p^n) x = (ev p x)^n
    compL, ev_compL      ev (p ∘ q) x = ev p (ev q x)
    le_of_sub_nn, lechk_sound   tchk (q − p) on a bisection tree  ⇒  p ≤ q on [l, h]
    ex_le                x^2 ≤ x + 1/4 on [0, 1] (one split at 1/2; checked by rfl)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyShift2

namespace LibPolyArith
open DetChain YMChain LibORingBnd LibRing LibPolyShift LibPolyTree

section
variable {R : Type} (K : DetChain.CRing R)

def mulL : List R → List R → List R
  | [], _ => []
  | a :: p, q => addL K (smulL K a q) (K.zero :: mulL p q)

/-- **Products.** -/
theorem ev_mulL (x : R) (q : List R) : ∀ p, ev K (mulL K p q) x = K.mul (ev K p x) (ev K q x)
  | [] => by show K.zero = K.mul K.zero (ev K q x); lib_ring
  | a :: p => by
    show ev K (addL K (smulL K a q) (K.zero :: mulL K p q)) x = K.mul (K.add a (K.mul x (ev K p x))) (ev K q x)
    rw [ev_addL, ev_smulL]
    show K.add (K.mul a (ev K q x)) (K.add K.zero (K.mul x (ev K (mulL K p q) x))) = _
    rw [ev_mulL x q p]; lib_ring

def negL1 (p : List R) : List R := smulL K (K.neg K.one) p
def subL (p q : List R) : List R := addL K p (negL1 K q)

theorem ev_negL1 (x : R) (p : List R) : ev K (negL1 K p) x = K.neg (ev K p x) := by
  show ev K (smulL K (K.neg K.one) p) x = _
  rw [ev_smulL]; lib_ring

/-- **Differences.** -/
theorem ev_subL (x : R) (p q : List R) : ev K (subL K p q) x = K.add (ev K p x) (K.neg (ev K q x)) := by
  show ev K (addL K p (negL1 K q)) x = _
  rw [ev_addL, ev_negL1]

def powL (p : List R) : Nat → List R
  | 0 => [K.one]
  | n + 1 => mulL K (powL p n) p

/-- **Powers.** -/
theorem ev_powL (x : R) (p : List R) : ∀ n, ev K (powL K p n) x = LibRing.pw K (ev K p x) n
  | 0 => by show K.add K.one (K.mul x K.zero) = K.one; lib_ring
  | n + 1 => by
    show ev K (mulL K (powL K p n) p) x = K.mul (LibRing.pw K (ev K p x) n) (ev K p x)
    rw [ev_mulL, ev_powL x p n]

def compL (q : List R) : List R → List R
  | [] => []
  | c :: cs => addL K [c] (mulL K q (compL q cs))

/-- **Composition.** -/
theorem ev_compL (x : R) (q : List R) : ∀ p, ev K (compL K q p) x = ev K p (ev K q x)
  | [] => rfl
  | c :: cs => by
    show ev K (addL K [c] (mulL K q (compL K q cs))) x = K.add c (K.mul (ev K q x) (ev K cs (ev K q x)))
    rw [ev_addL, ev_mulL, ev_compL x q cs]
    show K.add (K.add c (K.mul x K.zero)) _ = _
    lib_ring
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem le_of_sub_nn {a b : R} (h : O.le K.zero (K.add b (K.neg a))) : O.le a b :=
  le_congr K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ (O.le_refl a) h)
end

open LibRat LibRatORing LibLDLCheck LibPolyCells

/-- **Comparison certificate over Q.** -/
theorem lechk_sound (p q : List Q) (t : BTree Q) (l h : Q) (hc : tchk (subL ratR q p) t l h = true) :
    ∀ x, ratO.le l x → ratO.le x h → ratO.le (ev ratR p x) (ev ratR q x) := fun x h0 h1 =>
  le_of_sub_nn ratR ratO (by
    have := tchk_sound _ t l h hc x h0 h1
    rw [ev_subL] at this; exact this)

/-- **Example: x^2 ≤ x + 1/4 on [0, 1].** -/
theorem ex_le : ∀ x, ratO.le ratR.zero x → ratO.le x ratR.one →
    ratO.le (ev ratR (powL ratR [ratR.zero, ratR.one] 2) x) (ev ratR [mkQ 1 3, ratR.one] x) :=
  lechk_sound _ _ (BTree.node (mkQ 1 1) BTree.leaf BTree.leaf) _ _ rfl

end LibPolyArith

#print axioms LibPolyArith.ev_mulL
#print axioms LibPolyArith.ev_negL1
#print axioms LibPolyArith.ev_subL
#print axioms LibPolyArith.ev_powL
#print axioms LibPolyArith.ev_compL
#print axioms LibPolyArith.le_of_sub_nn
#print axioms LibPolyArith.lechk_sound
#print axioms LibPolyArith.ex_le

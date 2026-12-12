/-
  lang/LinFac — the factor theorem as a coefficient identity (LGL P2d-0, T4, Tr20b: splitting fields). Over a
  commutative ring, synthetic division (lib/Poly.divLin a p = (q, r)) satisfies
      p ≡ (x − a) q + r   coefficientwise,                                                         (div_ext)
  so a root a of p gives p ≡ (x − a) q and mk p = (x − a) · mk q in polRing.                     (factor_ext, factor_mk)
    lin0, linS, div_ext, factor_ext, factor_mk
  Lean 4 core plus lib/Poly and found/Mot58–60; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselDeg
import lib.Poly

namespace LinFac

open DetChain
open LibPoly (ev divLin)
open Found.Mot57 (coef Ext ext_trans)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq)
open HenselDeg (mk_mul)

variable {R : Type} (K : CRing R)

theorem lin0 (a : R) (q : List R) : coef K (mulR K [K.neg a, K.one] q) 0 = K.mul (K.neg a) (coef K q 0) := by
  show coef K (addR K (scal K (K.neg a) q) (K.zero :: mulR K [K.one] q)) 0 = _
  rw [coef_add, coef_scal]
  show K.add (K.mul (K.neg a) (coef K q 0)) K.zero = _
  lib_ring

theorem linS (a : R) (q : List R) (j : Nat) :
    coef K (mulR K [K.neg a, K.one] q) (j + 1) = K.add (K.mul (K.neg a) (coef K q (j + 1))) (coef K q j) := by
  show coef K (addR K (scal K (K.neg a) q) (K.zero :: mulR K [K.one] q)) (j + 1) = _
  rw [coef_add, coef_scal]
  show K.add _ (coef K (mulR K [K.one] q) j) = _
  rw [Found.Mot59.one_mul K q j]

/-- **p ≡ (x − a) q + r.** -/
theorem div_ext (a : R) : ∀ p : List R,
    Ext K p (addR K (mulR K [K.neg a, K.one] (divLin K a p).1) [(divLin K a p).2])
  | [] => fun i => by
    show K.zero = coef K (addR K (mulR K [K.neg a, K.one] []) [K.zero]) i
    rw [coef_add]
    cases i with
    | zero =>
      rw [lin0]
      show K.zero = K.add (K.mul (K.neg a) K.zero) K.zero
      lib_ring
    | succ j =>
      rw [linS]
      show K.zero = K.add (K.add (K.mul (K.neg a) K.zero) K.zero) K.zero
      lib_ring
  | [c] => fun i => by
    show coef K [c] i = coef K (addR K (mulR K [K.neg a, K.one] []) [c]) i
    rw [coef_add]
    cases i with
    | zero =>
      rw [lin0]
      show c = K.add (K.mul (K.neg a) K.zero) c
      lib_ring
    | succ j =>
      rw [linS]
      show K.zero = K.add (K.add (K.mul (K.neg a) K.zero) K.zero) K.zero
      lib_ring
  | c :: d :: p => fun i => by
    have ih := div_ext a (d :: p)
    show coef K (c :: d :: p) i = coef K (addR K (mulR K [K.neg a, K.one]
      ((divLin K a (d :: p)).2 :: (divLin K a (d :: p)).1)) [K.add c (K.mul a (divLin K a (d :: p)).2)]) i
    rw [coef_add]
    cases i with
    | zero =>
      rw [lin0]
      show c = K.add (K.mul (K.neg a) (divLin K a (d :: p)).2) (K.add c (K.mul a (divLin K a (d :: p)).2))
      lib_ring
    | succ j =>
      rw [linS]
      show coef K (d :: p) j = K.add (K.add (K.mul (K.neg a) (coef K (divLin K a (d :: p)).1 j))
        (coef K ((divLin K a (d :: p)).2 :: (divLin K a (d :: p)).1) j)) (coef K [] j)
      rw [ih j, coef_add]
      cases j with
      | zero =>
        rw [lin0]
        show K.add (K.mul (K.neg a) (coef K (divLin K a (d :: p)).1 0)) (divLin K a (d :: p)).2
          = K.add (K.add (K.mul (K.neg a) (coef K (divLin K a (d :: p)).1 0)) (divLin K a (d :: p)).2) K.zero
        lib_ring
      | succ k =>
        rw [linS]
        show K.add (K.add (K.mul (K.neg a) (coef K (divLin K a (d :: p)).1 (k + 1))) (coef K (divLin K a (d :: p)).1 k))
            K.zero
          = K.add (K.add (K.mul (K.neg a) (coef K (divLin K a (d :: p)).1 (k + 1))) (coef K (divLin K a (d :: p)).1 k))
            K.zero
        rfl

/-- **the factor theorem**: p(a) = 0 ⇒ p ≡ (x − a) q. -/
theorem factor_ext (a : R) (p : List R) (h : ev K p a = K.zero) :
    Ext K p (mulR K [K.neg a, K.one] (divLin K a p).1) := fun i => by
  rw [div_ext K a p i, coef_add, LibPoly.remainder, h]
  cases i with
  | zero =>
    show K.add _ K.zero = _
    lib_ring
  | succ j =>
    show K.add _ K.zero = _
    lib_ring

theorem factor_mk (Z : ZTest K) (a : R) (p : List R) (h : ev K p a = K.zero) :
    mk K Z p = (polRing K Z).mul (mk K Z [K.neg a, K.one]) (mk K Z (divLin K a p).1) :=
  (mk_eq K Z _ _ (factor_ext K a p h)).trans (mk_mul K Z _ _)

end LinFac

#print axioms LinFac.lin0
#print axioms LinFac.linS
#print axioms LinFac.div_ext
#print axioms LinFac.factor_ext
#print axioms LinFac.factor_mk

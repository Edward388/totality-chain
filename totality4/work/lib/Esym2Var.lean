/-
  lib/Esym2Var.lean — T46 shared library: the second elementary symmetric sum against p_1².

    esym_zero_   e_0 = 1
    esym1_psum   e_1 = p_1
    p1_sq        p_1² = p_2 + 2 e_2
    pairSq_nn    pairSq l ≥ 0 (ordered ring)
    e2_var_eq    n = m + 1:  2 n e_2 + pairSq l = m p_1²
    e2_var       n = m + 1:  2 n e_2 ≤ (n − 1) p_1²      (Maclaurin for k = 2, no sign conditions)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumVar
import lib.PsumCS

namespace LibEsym2Var
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumVar

variable {R : Type} (K : CRing R)

theorem esym_zero_ : ∀ l : List R, esym K l 0 = K.one
  | [] => rfl
  | _ :: _ => rfl

theorem esym1_psum : ∀ l : List R, esym K l 1 = psum K l 1
  | [] => rfl
  | a :: l => by
    show K.add (esym K l 1) (K.mul a (esym K l 0)) = K.add (K.mul K.one a) (psum K l 1)
    rw [esym1_psum l, esym_zero_ K l]; lib_ring

theorem p1_sq : ∀ l : List R,
    K.mul (psum K l 1) (psum K l 1) = K.add (psum K l 2) (K.add (esym K l 2) (esym K l 2))
  | [] => by show K.mul K.zero K.zero = K.add K.zero (K.add K.zero K.zero); lib_ring
  | a :: l => by
    show K.mul (K.add (K.mul K.one a) (psum K l 1)) (K.add (K.mul K.one a) (psum K l 1)) =
      K.add (K.add (K.mul (K.mul K.one a) a) (psum K l 2))
        (K.add (K.add (esym K l 2) (K.mul a (esym K l 1))) (K.add (esym K l 2) (K.mul a (esym K l 1))))
    have e : K.mul (K.add (K.mul K.one a) (psum K l 1)) (K.add (K.mul K.one a) (psum K l 1)) =
        K.add (K.mul (psum K l 1) (psum K l 1)) (K.add (K.mul a a) (K.add (K.mul a (psum K l 1)) (K.mul a (psum K l 1)))) := by
      lib_ring
    rw [e, p1_sq l, esym1_psum K l]; lib_ring

variable (O : ORing K)

theorem rowSq_nn (a : R) : ∀ l : List R, O.le K.zero (rowSq K a l)
  | [] => O.le_refl _
  | b :: l => congr_le K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (LibPsumCS.sq_nn_ K O (sub K a b)) (rowSq_nn a l))

theorem pairSq_nn : ∀ l : List R, O.le K.zero (pairSq K l)
  | [] => O.le_refl _
  | a :: l => congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (rowSq_nn K O a l) (pairSq_nn l))

theorem e2_var_eq (l : List R) (m : Nat) (hm : l.length = m + 1) :
    K.add (K.mul (castN K (m + 1)) (K.add (esym K l 2) (esym K l 2))) (pairSq K l) =
      K.mul (castN K m) (K.mul (psum K l 1) (psum K l 1)) := by
  have hv : pairSq K l = K.add (K.mul (castN K l.length) (psum K l 2)) (K.neg (K.mul (psum K l 1) (psum K l 1))) := by
    rw [psum_var K l]; lib_ring
  have hc : castN K (m + 1) = K.add K.one (castN K m) := rfl
  rw [hv, hm, hc, p1_sq K l]; lib_ring

theorem e2_var (l : List R) (m : Nat) (hm : l.length = m + 1) :
    O.le (K.mul (castN K (m + 1)) (K.add (esym K l 2) (esym K l 2)))
      (K.mul (castN K m) (K.mul (psum K l 1) (psum K l 1))) := by
  rw [← e2_var_eq K l m hm]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl (K.mul (castN K (m + 1)) (K.add (esym K l 2) (esym K l 2)))) (pairSq_nn K O l))

end LibEsym2Var

#print axioms LibEsym2Var.esym1_psum
#print axioms LibEsym2Var.p1_sq
#print axioms LibEsym2Var.pairSq_nn
#print axioms LibEsym2Var.e2_var_eq
#print axioms LibEsym2Var.e2_var

#print axioms LibEsym2Var.esym_zero_
#print axioms LibEsym2Var.rowSq_nn

/-
  lib/Rearr2.lean — T46 shared library: the two-term rearrangement inequality (ordered ring).

    rearr2        a ≤ b, c ≤ d:  a d + b c ≤ a c + b d
    rearr2_swap   for pairs p, q with p.x ≤ q.x and q.y ≤ p.y, exchanging the second coordinates
                  does not decrease Σ x y:  Σxy(p :: q :: l) ≤ Σxy((p.x, q.y) :: (q.x, p.y) :: l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CauchySchwarz
import lib.ChebPow

namespace LibRearr2
open DetChain LibRing YMChain LibPascalLC LibCS

variable {R : Type} (K : CRing R) (O : ORing K)

theorem rearr2 (a b c d : R) (hab : O.le a b) (hcd : O.le c d) :
    O.le (K.add (K.mul a d) (K.mul b c)) (K.add (K.mul a c) (K.mul b d)) := by
  have h := O.mul_nonneg _ _ (LibChebPow.sub_nn K O hab) (LibChebPow.sub_nn K O hcd)
  exact congr_le K O (by lib_ring) (by unfold sub; lib_ring)
    (O.add_le_add _ _ _ _ h (O.le_refl (K.add (K.mul a d) (K.mul b c))))

theorem rearr2_swap (p q : R × R) (l : List (R × R)) (h1 : O.le p.1 q.1) (h2 : O.le q.2 p.2) :
    O.le (sC K (p :: q :: l)) (sC K ((p.1, q.2) :: (q.1, p.2) :: l)) := by
  show O.le (K.add (K.mul p.1 p.2) (K.add (K.mul q.1 q.2) (sC K l)))
    (K.add (K.mul p.1 q.2) (K.add (K.mul q.1 p.2) (sC K l)))
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ (rearr2 K O p.1 q.1 q.2 p.2 h1 h2) (O.le_refl (sC K l)))

end LibRearr2

#print axioms LibRearr2.rearr2
#print axioms LibRearr2.rearr2_swap

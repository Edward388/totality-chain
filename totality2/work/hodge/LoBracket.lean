/-
  hodge/LoBracket.lean — HODGE goal HC-T1c-e4f (onto, lower case, bracket branch): for a unit direction d with
  ρ = Re(u d) ≥ 0, c ≥ 0, c² ≤ 2 and a bisection bracket lo ≤ hi of the squared test (hodge/LoMod), the wedge
  defect X = fd(hi)·u − fn(hi)·conj(d) satisfies
    |X|² ≤ 32 (hi − lo) + 2 (fd(hi) ι)²        (ι = Im(u d))
  (hodge/LoMod.lo_mod gives the modulus part, hodge/LoWedge.lo_close the split).
    bracket_x    the statement
    bracket_scaled   bracket_x and x_scaled together (fd ≤ 2 from LoMod.fd_le)
    x_scaled     with P = 2^k ≥ 1, P²ι² ≤ 4U and fd² ≤ 4:  P·|X|² ≤ 32 P (hi − lo) + 32 U
  Lean 4 core plus hodge/LoMod, hodge/LoWedge. Proofs by hand.
-/
import hodge.LoMod
import hodge.LoWedge

namespace LoBracket
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle OctBis OctBis2 OctBisSq LoMod LoWedge

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

/-- **The bracket branch: the defect is bounded by the width and the direction error.** -/
theorem bracket_x (u d : GQ) (c lo hi : Q) (hd : nd d = ratR.one) (hρ : ratPos.nn (rho u d))
    (hc : ratPos.nn c) (hc2 : ratPos.nn (A q2 (N (M c c))))
    (hlo : ratPos.nn lo) (hw : ratPos.nn (A hi (N lo))) (eh : EndOk c hi)
    (hl : ratPos.nn (A (M (A (M u.1 u.1) (M u.2 u.2)) (M (fd c lo) (fd c lo))) (N (M (fn c lo) (fn c lo)))))
    (hh : ratPos.nn (A (M (fn c hi) (fn c hi)) (N (M (A (M u.1 u.1) (M u.2 u.2)) (M (fd c hi) (fd c hi)))))) :
    ratPos.nn (A (A (M (M q2 (M q2 (M q2 (M q2 q2)))) (A hi (N lo)))
      (A (M (M (fd c hi) (iota u d)) (M (fd c hi) (iota u d))) (M (M (fd c hi) (iota u d)) (M (fd c hi) (iota u d)))))
      (N (xn u d (fd c hi) (fn c hi)))) := by
  have hm := lo_mod c (A (M u.1 u.1) (M u.2 u.2)) lo hi hc hc2 hlo hw eh hl hh
  have hT0 : ratPos.nn (M (M q2 (M q2 (M q2 (M q2 q2)))) (A hi (N lo))) :=
    ratPos.nn_mul _ _ (ratPos.nn_mul _ _ q2_nn (ratPos.nn_mul _ _ q2_nn (ratPos.nn_mul _ _ q2_nn
      (ratPos.nn_mul _ _ q2_nn q2_nn)))) hw
  apply lo_close u d (fd c hi) (fn c hi) _ _ hd (ratPos.nn_mul _ _ (fd_nn c hi hc2) hρ) (fn_nn c hi hc)
  · have e : A (M (M q2 (M q2 (M q2 (M q2 q2)))) (A hi (N lo)))
        (N (A (M (M (fd c hi) (fd c hi)) (A (M u.1 u.1) (M u.2 u.2))) (N (M (fn c hi) (fn c hi)))))
        = A (M (M q2 (M q2 (M q2 (M q2 q2)))) (A hi (N lo)))
          (A (M (fn c hi) (fn c hi)) (N (M (A (M u.1 u.1) (M u.2 u.2)) (M (fd c hi) (fd c hi))))) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ hT0 hh
  · have e : A (M (M q2 (M q2 (M q2 (M q2 q2)))) (A hi (N lo)))
        (A (M (M (fd c hi) (fd c hi)) (A (M u.1 u.1) (M u.2 u.2))) (N (M (fn c hi) (fn c hi))))
        = A (M (M q2 (M q2 (M q2 (M q2 q2)))) (A hi (N lo)))
          (N (A (M (fn c hi) (fn c hi)) (N (M (A (M u.1 u.1) (M u.2 u.2)) (M (fd c hi) (fd c hi)))))) := by lib_ring
    rw [e]
    exact hm
  · have e : A (M (M (fd c hi) (iota u d)) (M (fd c hi) (iota u d)))
        (N (M (M (fd c hi) (iota u d)) (M (fd c hi) (iota u d)))) = ratR.zero := by lib_ring
    rw [e]
    exact ratPos.nn_zero

/-- **The bracket bound scaled by P = 2^k** (2 written as 1 + 1, so lib_ring sees the number). -/
theorem x_scaled (P W F I0 U X : Q) (hP : ratPos.nn (A P (N ratR.one)))
    (hb : ratPos.nn (A (A (M (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (A ratR.one ratR.one))))) W) (A (M (M F I0) (M F I0)) (M (M F I0) (M F I0)))) (N X)))
    (hι : ratPos.nn (A (M (M (A ratR.one ratR.one) (A ratR.one ratR.one)) U) (N (M (M P P) (M I0 I0)))))
    (hF : ratPos.nn (A (M (A ratR.one ratR.one) (A ratR.one ratR.one)) (N (M F F)))) :
    ratPos.nn (A (A (M (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M P W)) (M (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (A ratR.one ratR.one))))) U)) (N (M P X))) := by
  have two_nn : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ P1OctBox.one_nn P1OctBox.one_nn
  have hPn : ratPos.nn P := by
    have e : P = A (A P (N ratR.one)) ratR.one := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ hP P1OctBox.one_nn
  have hI : ratPos.nn (M I0 I0) := ratPos.nn_sq I0
  have c3 : ratPos.nn (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (A ratR.one ratR.one))) := ratPos.nn_mul _ _ two_nn (ratPos.nn_mul _ _ two_nn two_nn)
  have e : A (A (M (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M P W)) (M (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (A ratR.one ratR.one))))) U)) (N (M P X))
      = A (A (A (M P (A (A (M (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (A ratR.one ratR.one))))) W) (A (M (M F I0) (M F I0)) (M (M F I0) (M F I0)))) (N X)))
              (M (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (A ratR.one ratR.one))) (A (M (M (A ratR.one ratR.one) (A ratR.one ratR.one)) U) (N (M (M P P) (M I0 I0))))))
            (M (M (A ratR.one ratR.one) (M (A ratR.one ratR.one) (A ratR.one ratR.one))) (M (M P (M I0 I0)) (A P (N ratR.one)))))
          (M (A ratR.one ratR.one) (M (A (M (A ratR.one ratR.one) (A ratR.one ratR.one)) (N (M F F))) (M P (M I0 I0)))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hPn hb) (ratPos.nn_mul _ _ c3 hι))
    (ratPos.nn_mul _ _ c3 (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hPn hI) hP)))
    (ratPos.nn_mul _ _ two_nn (ratPos.nn_mul _ _ hF (ratPos.nn_mul _ _ hPn hI)))

/-- 4 as castN (the form of hodge/LoDir6.lo_dir) is 2·2. -/
theorem four_eq : LibRing.castN ratR 4 = M (A ratR.one ratR.one) (A ratR.one ratR.one) := by
  show ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) = _
  lib_ring

/-- **The bracket branch scaled by P = 2^k**, with the direction error in the form of hodge/LoDir6.lo_dir. -/
theorem bracket_scaled (u d : GQ) (c lo hi P : Q) (hd : nd d = ratR.one) (hρ : ratPos.nn (rho u d))
    (hc : ratPos.nn c) (hc2 : ratPos.nn (A q2 (N (M c c))))
    (hlo : ratPos.nn lo) (hw : ratPos.nn (A hi (N lo))) (eh : EndOk c hi)
    (hl : ratPos.nn (A (M (A (M u.1 u.1) (M u.2 u.2)) (M (fd c lo) (fd c lo))) (N (M (fn c lo) (fn c lo)))))
    (hh : ratPos.nn (A (M (fn c hi) (fn c hi)) (N (M (A (M u.1 u.1) (M u.2 u.2)) (M (fd c hi) (fd c hi))))))
    (hP : ratPos.nn (A P (N ratR.one)))
    (hι : ratPos.nn (A (M (LibRing.castN ratR 4) (A (M u.1 u.1) (M u.2 u.2))) (N (M (M P P) (M (iota u d) (iota u d)))))) :
    ratPos.nn (A (A (M (M q2 (M q2 (M q2 (M q2 q2)))) (M P (A hi (N lo))))
      (M (M q2 (M q2 (M q2 (M q2 q2)))) (A (M u.1 u.1) (M u.2 u.2)))) (N (M P (xn u d (fd c hi) (fn c hi))))) := by
  have hb := bracket_x u d c lo hi hd hρ hc hc2 hlo hw eh hl hh
  have two_nn : ratPos.nn q2 := ratPos.nn_add _ _ P1OctBox.one_nn P1OctBox.one_nn
  have hF : ratPos.nn (A (M q2 q2) (N (M (fd c hi) (fd c hi)))) := by
    have e : A (M q2 q2) (N (M (fd c hi) (fd c hi))) = M (A q2 (N (fd c hi))) (A q2 (fd c hi)) := by lib_ring
    rw [e]
    exact ratPos.nn_mul _ _ (fd_le c hi hc eh.r_nn eh.b_nn) (ratPos.nn_add _ _ two_nn (fd_nn c hi hc2))
  rw [four_eq] at hι
  exact x_scaled P (A hi (N lo)) (fd c hi) (iota u d) (A (M u.1 u.1) (M u.2 u.2)) _ hP hb hι hF

end LoBracket

#print axioms LoBracket.bracket_x
#print axioms LoBracket.x_scaled
#print axioms LoBracket.four_eq
#print axioms LoBracket.bracket_scaled

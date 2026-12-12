/-
  ym/DecU — T45, G44c (u along decimation): for a normalised weight 1 :: x :: r the fundamental ratio u = x/2 goes to
  u⁴ under decimation:  (decM 1 (x :: r)).head / 2 = (x/2)⁴. Lean 4 core only, no axioms.
-/
import ym.HeatDec

namespace DecU

open YMChain LinkIntegral SU2Char MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem dec_u (x : R) :
    K.mul (K.mul (pwR K x 4) (pwR K (F.inv (cN K (1 + 1))) 3)) (F.inv (cN K 2)) = pwR K (K.mul x (F.inv (cN K 2))) 4 := by
  rw [show (1 + 1 : Nat) = 2 from rfl, HeatDec.pw_mul_pw]
  show K.mul (K.mul (pwR K x 4) (K.mul (K.mul (K.mul K.one _) _) _)) _ = K.mul (pwR K x 4) (K.mul (K.mul (K.mul (K.mul K.one _) _) _) _)
  lib_ring

/-- the decimated list starts with the stated entry -/
theorem dec_head (x : R) (r : List R) :
    decM K O F 1 (x :: r) = K.mul (pwR K x 4) (pwR K (F.inv (cN K (1 + 1))) 3) :: decM K O F 2 r := rfl

end DecU

#print axioms DecU.dec_u
#print axioms DecU.dec_head

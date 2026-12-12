/-
  lib/ShortDisc.lean — T46 shared library, cycle 812 (G769): discriminant of the curve transformed to short form = 6¹²Δ.

    short_form_disc   Δ(0, 0, 0, −27c₄, −54c₆) = 6¹²·Δ(a)      (WeierShort.short_disc + WeierDisc.disc_rel, lib_ringz)
  Lean 4 core only, no axioms.
-/
import lib.ShortDup
import lib.WeierDisc
import lib.WeierShort

namespace LibShortDisc
open DetChain LibRing LibWeierInv

variable {R : Type} (K : CRing R)

theorem short_form_disc (a1 a2 a3 a4 a6 : R) :
    Dl K K.zero K.zero K.zero (K.neg (K.mul (castN K 27) (C4 K a1 a2 a3 a4))) (K.neg (K.mul (castN K 54) (C6 K a1 a2 a3 a4 a6)))
      = K.mul (castN K 2176782336) (Dl K a1 a2 a3 a4 a6) := by
  rw [LibWeierShort.short_disc]
  have h := LibWeierDisc.disc_rel K a1 a2 a3 a4 a6
  generalize C4 K a1 a2 a3 a4 = c4 at h ⊢; generalize C6 K a1 a2 a3 a4 a6 = c6 at h ⊢; generalize Dl K a1 a2 a3 a4 a6 = d at h ⊢
  have key : sub K (K.neg (K.mul (castN K 16) (K.add (K.mul (castN K 4) (K.mul (K.mul (K.neg (K.mul (castN K 27) c4)) (K.neg (K.mul (castN K 27) c4))) (K.neg (K.mul (castN K 27) c4))))
        (K.mul (castN K 27) (K.mul (K.neg (K.mul (castN K 54) c6)) (K.neg (K.mul (castN K 54) c6)))))))
      (K.mul (castN K 2176782336) d)
      = K.mul (K.neg (castN K 1259712)) (sub K (K.mul (castN K 1728) d) (K.add (K.mul (K.mul c4 c4) c4) (K.neg (K.mul c6 c6)))) := by
    lib_ringz
  refine LibLC.close K _ _ _ key ?_
  rw [LibLC.sub_zero_of K h]; lib_ringz

end LibShortDisc

#print axioms LibShortDisc.short_form_disc

/-
  lib/WeierShortForm.lean — T46 shared library, cycle 809 (G760): to short form (without division).

    short_map   (x, y) ∈ E_a ⇒ (X, Y) = (36x + 3b₂, 108(2y + a₁x + a₃)) lies on Y² = X³ − 27c₄X − 54c₆
                (Y² − (X³ − 27c₄X − 54c₆) = 46656·(difference of E_a), lib_ringz)
    short_back  converse direction if 6 is not a zero divisor (6z = 0 ⇒ z = 0)
  Lean 4 core only, no axioms.
-/
import lib.WeierDelta

namespace LibWeierShortForm
open DetChain LibRing LibWeierChord LibWeierInv

variable {R : Type} (K : CRing R) (a1 a2 a3 a4 a6 : R)

def SX (x : R) : R := K.add (K.mul (castN K 36) x) (K.mul (castN K 3) (B2 K a1 a2))
def SY (x y : R) : R := K.mul (castN K 108) (K.add (K.add (K.mul (castN K 2) y) (K.mul a1 x)) a3)
def SR (X : R) : R := K.add (K.add (K.mul (K.mul X X) X) (K.neg (K.mul (castN K 27) (K.mul (C4 K a1 a2 a3 a4) X))))
  (K.neg (K.mul (castN K 54) (C6 K a1 a2 a3 a4 a6)))

theorem key (x y : R) :
    sub K (K.mul (SY K a1 a3 x y) (SY K a1 a3 x y)) (SR K a1 a2 a3 a4 a6 (SX K a1 a2 x))
      = K.mul (castN K 46656) (sub K (K.add (K.add (K.mul y y) (K.mul (K.mul a1 x) y)) (K.mul a3 y))
          (K.add (K.add (K.add (K.mul (K.mul x x) x) (K.mul a2 (K.mul x x))) (K.mul a4 x)) a6)) := by
  unfold SY SR SX C4 C6 c4b c6b B2 B4 B6; lib_ringz

/-- **Map to short form.** -/
theorem short_map (x y : R) (h : onW K a1 a2 a3 a4 a6 x y) :
    K.mul (SY K a1 a3 x y) (SY K a1 a3 x y) = SR K a1 a2 a3 a4 a6 (SX K a1 a2 x) := by
  unfold onW at h
  refine LibLC.close K _ _ _ (key K a1 a2 a3 a4 a6 x y) ?_
  rw [LibLC.sub_zero_of K h]; lib_ring

/-- **Converse direction (if 46656 = 6⁶ is not a zero divisor).** -/
theorem short_back (x y : R) (h6 : ∀ z, K.mul (castN K 46656) z = K.zero → z = K.zero)
    (h : K.mul (SY K a1 a3 x y) (SY K a1 a3 x y) = SR K a1 a2 a3 a4 a6 (SX K a1 a2 x)) : onW K a1 a2 a3 a4 a6 x y := by
  unfold onW
  have e := h6 _ ((key K a1 a2 a3 a4 a6 x y).symm.trans (LibLC.sub_zero_of K h))
  exact (LibLC.close K _ _ _ rfl e)

end LibWeierShortForm

#print axioms LibWeierShortForm.short_map
#print axioms LibWeierShortForm.short_back

#print axioms LibWeierShortForm.key

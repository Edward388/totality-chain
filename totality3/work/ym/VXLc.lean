/-
  ym/VXLc — T45, G56e-4b5f (a)(I): the certificate statement 0 ≤ X_L in the form VCond.step needs:
      A_L(M) = M²·α_L + A_L(0)                                                  (AL_split)
      0 ≤ X_L  ⇒  Z^{S+1}·α_L ≤ (1 − Z)·VCond.A α_L A_L(0) S,   S = L + 1         (cond_of_XL)
  Lean 4 core only, no axioms.
-/
import ym.VXL
import ym.VCond

namespace VXLc

open DetChain SU2Char

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem pw_eq (x : R) : ∀ n, LibRing.pw K x n = LinkIntegral.pwR K x n
  | 0 => rfl
  | n + 1 => by
    show K.mul (LibRing.pw K x n) x = K.mul (LinkIntegral.pwR K x n) x
    rw [pw_eq x n]

theorem sum_split (Z : R) (M : Nat) (u v : Nat → Nat) : ∀ m,
    QBinom.sumN K (fun k => VXL.sub K (K.mul (VXL.sub K (cN K (M * M)) (cN K (u k))) (LibRing.pw K Z (u k)))
        (K.mul (VXL.sub K (cN K (M * M)) (cN K (v k))) (LibRing.pw K Z (v k)))) m
      = K.add (K.mul (K.mul (cN K M) (cN K M)) (QBinom.sumN K (fun k => VXL.sub K (LibRing.pw K Z (u k)) (LibRing.pw K Z (v k))) m))
          (QBinom.sumN K (fun k => VXL.sub K (K.mul (VXL.sub K (cN K (0 * 0)) (cN K (u k))) (LibRing.pw K Z (u k)))
            (K.mul (VXL.sub K (cN K (0 * 0)) (cN K (v k))) (LibRing.pw K Z (v k)))) m)
  | 0 => by show K.zero = K.add (K.mul _ K.zero) K.zero; lib_ring
  | m + 1 => by
    have hs : ∀ (f : Nat → R) (j : Nat), QBinom.sumN K f (j + 1) = K.add (QBinom.sumN K f j) (f j) := fun _ _ => rfl
    rw [hs, hs, hs, sum_split Z M u v m, SU2CharExp.cN_mul K M M]
    unfold VXL.sub
    have c0 : cN K (0 * 0) = K.zero := rfl
    rw [c0]
    generalize cN K M = c; generalize cN K (u m) = a; generalize cN K (v m) = b
    generalize LibRing.pw K Z (u m) = P; generalize LibRing.pw K Z (v m) = Q
    lib_ring

theorem AL_split (Z : R) (L M : Nat) :
    VXL.AL K Z L M = VCond.A K (VXL.alphaL K Z L) (VXL.AL K Z L 0) M :=
  sum_split K Z M _ _ (L + 1)

theorem cond_of_XL (Z : R) (L : Nat) (h : O.le K.zero (VXL.XL K Z L)) :
    O.le (K.mul (LinkIntegral.pwR K Z (L + 1 + 1)) (VXL.alphaL K Z L))
      (K.mul (K.add K.one (K.neg Z)) (VCond.A K (VXL.alphaL K Z L) (VXL.AL K Z L 0) (L + 1))) := by
  rw [← AL_split, ← pw_eq]
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.mul (LibRing.pw K Z (L + 2)) (VXL.alphaL K Z L)))
  unfold VXL.XL VXL.sub at s
  have e1 : K.add K.zero (K.mul (LibRing.pw K Z (L + 2)) (VXL.alphaL K Z L))
      = K.mul (LibRing.pw K Z (L + 1 + 1)) (VXL.alphaL K Z L) := by rw [K.zero_add]
  have e2 : K.add (K.add (K.mul (K.add K.one (K.neg Z)) (VXL.AL K Z L (L + 1)))
        (K.neg (K.mul (LibRing.pw K Z (L + 2)) (VXL.alphaL K Z L)))) (K.mul (LibRing.pw K Z (L + 2)) (VXL.alphaL K Z L))
      = K.mul (K.add K.one (K.neg Z)) (VXL.AL K Z L (L + 1)) := by
    generalize K.mul (K.add K.one (K.neg Z)) (VXL.AL K Z L (L + 1)) = a
    generalize K.mul (LibRing.pw K Z (L + 2)) (VXL.alphaL K Z L) = b
    lib_ring
  rw [e1, e2] at s
  exact s

end VXLc

#print axioms VXLc.pw_eq
#print axioms VXLc.sum_split
#print axioms VXLc.AL_split
#print axioms VXLc.cond_of_XL

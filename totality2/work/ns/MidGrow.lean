/-
  ns/MidGrow.lean — T37 goal G795cnB-S6e5, step (ii): one midpoint step grows the step quantity Z by at most h^2.
  With the weights of ns/MidW and small data (48 · 4 Z_a <= nu/2), for h /= 0 there is a number J of inner
  iterations with
      Z(midIt a (J + 1)) <= Z_a + h^2,
  J chosen by PicardJ.j_pick with 2^J (nu/2) h^2 >= 2 · 48 Z_a^2, so that h S(mid a a) <= 2^J h^2 by ns/MidSBd.
    mul_nz    a /= 0, b /= 0 give a b /= 0
    grow      the step bound above
  Lean 4 core plus ns/MidW, ns/MidSBd, ns/PicardJ. Proofs by hand.
-/
import ns.MidW
import ns.MidSBd
import ns.PicardJ

namespace MidGrow
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem mul_nz (a b : Q) (ha : a ≠ zeroQ) (hb : b ≠ zeroQ) : M a b ≠ zeroQ := fun e => hb (by
  have hi : M a (invQ a) = ratR.one := mul_invQ a ha
  calc b = M (M a (invQ a)) b := by rw [hi]; lib_ring
    _ = M (invQ a) (M a b) := by lib_ring
    _ = zeroQ := by
      rw [e]
      show M (invQ a) ratR.zero = ratR.zero
      lib_ring)

/-- **One midpoint step: Z(midIt a (J + 1)) <= Z_a + h^2 for a suitable J.** -/
theorem grow (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (hhz : h ≠ zeroQ) (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a))))))) :
    ∃ J, ratPos.nn (A (A (Zm R h nu a) (M h h)) (N (Zm R h nu (midIt R h nu a (J + 1))))) := by
  have hn2 : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  have hq : ratPos.nn (M (M nu GalerkinCN.halfQ) (M h h)) := ratPos.nn_mul _ _ hn2 (ratPos.nn_mul _ _ hh hh)
  have hqz : M (M nu GalerkinCN.halfQ) (M h h) ≠ zeroQ := mul_nz _ _ hz (mul_nz _ _ hhz hhz)
  have hZ := Zm_nn R h nu hh hnu a
  have hW : ratPos.nn (M c48 (M (Zm R h nu a) (Zm R h nu a))) :=
    ratPos.nn_mul _ _ c48_nn' (ratPos.nn_mul _ _ hZ hZ)
  have sm := MidSBd.s_mid R h nu hh hnu a ha
  obtain ⟨J, hJ⟩ := PicardJ.j_pick (M (M nu GalerkinCN.halfQ) (M h h)) (M c48 (M (Zm R h nu a) (Zm R h nu a))) hq hqz
  have one := MidW.mid_one_w R h nu hh hnu hz a ha hsmall J
  have h1 : ratPos.nn (M (M nu GalerkinCN.halfQ) (A (M (HalveSeq.tw J) (M h h))
      (N (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a a) k)) (box R)))))) :=
    ShiftSum.nn_eq _ _ (by
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a a) k)) (box R) = S
      generalize Zm R h nu a = Z
      generalize HalveSeq.tw J = T
      generalize c48 = c
      generalize GalerkinCN.halfQ = t
      lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ hJ hW) sm)
  have h2 := PicardSize.nn_cancel _ _ hn2 hz h1
  have h3 : ratPos.nn (M (HalveSeq.tw J) (A (A (Zm R h nu a) (M h h)) (N (Zm R h nu (midIt R h nu a (J + 1)))))) :=
    ShiftSum.nn_eq _ _ (by
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a a) k)) (box R) = S
      generalize Zm R h nu (midIt R h nu a (J + 1)) = Z'
      generalize Zm R h nu a = Z
      generalize HalveSeq.tw J = T
      lib_ring) (ratPos.nn_add _ _ one h2)
  exact ⟨J, PicardSize.nn_cancel _ _ (HalveSeq.tw_nn J) (PicardRun.tw_ne J) h3⟩

end MidGrow

#print axioms MidGrow.mul_nz
#print axioms MidGrow.grow

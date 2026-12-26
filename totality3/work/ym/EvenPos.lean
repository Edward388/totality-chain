/-
  ym/EvenPos — T45, UV2 step (f): positivity of the truncated Wilson integrals at even orders, and its limit.
    z_nn       Z_(2m+2)(F) ≥ 0 for every certified F ≥ 0, every gauge group with a Haar integral, every coupling β
    lat_le     **⟨F⟩ ≤ 1 in the limit of the order of truncation** for SU(2), every box, every β ≥ 0 and every certified |F| ≤ 1
    rnn_ext, rnn_cN    limits ≥ 0 under pointwise equality and under a natural factor
  Lean 4 core only, no axioms.
-/
import ym.ActLim
import ym.PeakZ
import ym.ZLin
import ym.RnnEps

namespace EvenPos

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing LinkIntegral SU2Char LinkW WilsonMatch WilPart

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- **the truncated Wilson integral of a certified nonnegative function is nonnegative at even orders** -/
theorem z_nn (H : Nat) (β : Q) (F : MP) (hF : (HaarGenE.haarGen G h hh (nLinks H)).Cert F) (m : Nat) :
    ratO.le ratR.zero (ZNG G h H β F (2 * m + 2)) := by
  have p := (HaarGenE.haarGen G h hh (nLinks H)).I_pos _ ((HaarGenE.haarGen G h hh (nLinks H)).cert_mul _ _ hF
    (PeakZ.cert_E ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (Yc G H β) m))
  rw [ActMean.z_eqF G h hh H β F (2 * m + 2)] at p
  exact B2Box.nn_cancel ratR ratO _ _ (ActLim.fact_cN_pos (2 * m + 2)) p

/-- Z(F) ≤ Z(1) at even orders when F ≤ 1 is certified -/
theorem z_sub (H : Nat) (β : Q) (F : MP) (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one F) (m : Nat) :
    ratO.le ratR.zero (ratR.add (ZNG G h H β (mpC oneQ) (2 * m + 2)) (ratR.neg (ZNG G h H β F (2 * m + 2)))) := by
  have c : (HaarGenE.haarGen G h hh (nLinks H)).Cert (mpAdd (mpC oneQ) (mpMul (mpC (ratR.neg ratR.one)) F)) := by
    refine (HaarGenE.haarGen G h hh (nLinks H)).cert_ext _ _ (fun c => ?_) hF.1
    have a1 := (HaarGenE.haarGen G h hh (nLinks H)).ev_add ((HaarGenE.haarGen G h hh (nLinks H)).const ratR.one) ((HaarGenE.haarGen G h hh (nLinks H)).neg F) c
    have a2 := (HaarGenE.haarGen G h hh (nLinks H)).ev_neg F c
    have a3 := (HaarGenE.haarGen G h hh (nLinks H)).ev_const ratR.one c
    rw [a1, a2, a3]
    show ratR.add ratR.one (ratR.neg (evP (HaarGenI.valOf (2 * G.N * G.N) c) F)) =
      evP (HaarGenI.valOf (2 * G.N * G.N) c) (mpAdd (mpC oneQ) (mpMul (mpC (ratR.neg ratR.one)) F))
    rw [eA, eM, evP_C, evP_C]
    show _ = ratR.add ratR.one (ratR.mul (ratR.neg ratR.one) _)
    generalize evP (HaarGenI.valOf (2 * G.N * G.N) c) F = x
    lib_ring
  have p := z_nn G h hh H β _ c m
  rw [ZLin.zng_add G h hh, ZLin.zng_smul G h hh] at p
  refine ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ ?_)
  generalize ZNG G h H β F (2 * m + 2) = x
  generalize ZNG G h H β (mpC oneQ) (2 * m + 2) = y
  lib_ring

end

/-- **⟨F⟩ ≤ 1 in the limit** -/
theorem lat_le (H : Nat) (β : Q) (hβ : ratPos.nn β) (F : MP)
    (hF : BoundE.Bd ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok (nLinks H)) ratR.one F) :
    RNonneg (fun N => ratR.add ratR.one (ratR.neg (latSeqG SU2 haarSU2 H β F N))) := by
  intro e he
  obtain ⟨N0, hN⟩ := ActLim.lat_conv H β hβ F hF e he
  refine ⟨N0, fun n hn => ?_⟩
  have t := hN n (2 * n + 2) hn (Nat.le_trans hn (Nat.le_succ_of_le (ActLim.le_dbl n)))
  have t1 : ratO.le (ratR.add (latSeqG SU2 haarSU2 H β F n) (ratR.neg (latSeqG SU2 haarSU2 H β F (2 * n + 2)))) e := t.1
  have m0 := ActLim.mu_pos H
  have z := ActLim.z_even H β (BoxConv.le0 hβ) n
  have zne : ZNG SU2 haarSU2 H β (mpC oneQ) (2 * n + 2) ≠ ratR.zero := fun q => by
    rw [q] at z
    exact m0.2 (ratO.le_antisymm _ _ z m0.1)
  have zp : YMChain.Pos ratR ratO (ZNG SU2 haarSU2 H β (mpC oneQ) (2 * n + 2)) := ⟨ratO.le_trans _ _ _ m0.1 z, zne⟩
  have iv : ratR.mul (ZNG SU2 haarSU2 H β (mpC oneQ) (2 * n + 2)) (invQ (ZNG SU2 haarSU2 H β (mpC oneQ) (2 * n + 2))) = ratR.one := mul_invQ _ zne
  have s := z_sub SU2 haarSU2 HaarOKSU2.haar_ok H β F hF n
  have u : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (latSeqG SU2 haarSU2 H β F (2 * n + 2)))) := by
    apply B2Box.nn_cancel ratR ratO _ _ zp
    refine ratO.le_trans _ _ _ s (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.mul _ (ratR.add ratR.one (ratR.neg (ratR.mul (ZNG SU2 haarSU2 H β F (2 * n + 2)) (invQ (ZNG SU2 haarSU2 H β (mpC oneQ) (2 * n + 2))))))
    generalize invQ (ZNG SU2 haarSU2 H β (mpC oneQ) (2 * n + 2)) = j at iv ⊢
    generalize ZNG SU2 haarSU2 H β (mpC oneQ) (2 * n + 2) = y at iv ⊢
    generalize ZNG SU2 haarSU2 H β F (2 * n + 2) = x
    refine Eq.trans (b := ratR.add y (ratR.neg (ratR.mul x (ratR.mul y j)))) ?_ (by lib_ring)
    rw [iv]
    lib_ring
  show ratO.le (ratR.neg e) (ratR.add ratR.one (ratR.neg (latSeqG SU2 haarSU2 H β F n)))
  apply VThetaLo.le_of_sub_nn ratR ratO
  refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ u (UVRec.to_sub ratR ratO _ _ t1)) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize latSeqG SU2 haarSU2 H β F n = x
  generalize latSeqG SU2 haarSU2 H β F (2 * n + 2) = y
  lib_ring

theorem rnn_ext (s t : RS) (e : ∀ n, s n = t n) (hs : RNonneg s) : RNonneg t := by
  intro ε hε
  obtain ⟨N, hN⟩ := hs ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [← e n]
  exact hN n hn

theorem rnn_zero : RNonneg (fun _ => ratR.zero) := by
  intro e he
  refine ⟨0, fun _ _ => ?_⟩
  show ratO.le (ratR.neg e) ratR.zero
  apply VThetaLo.le_of_sub_nn ratR ratO
  exact ratO.le_trans _ _ _ (BoxConv.le0 he.1) (R2aAbs.leq ratR ratO _ _ (by lib_ring))

/-- a natural factor -/
theorem rnn_cN (s : RS) (hs : RNonneg s) : ∀ b, RNonneg (fun N => ratR.mul (cN ratR b) (s N))
  | 0 => rnn_ext _ _ (fun n => by
      show ratR.zero = ratR.mul ratR.zero (s n)
      generalize s n = x
      lib_ring) rnn_zero
  | b + 1 => rnn_ext _ _ (fun n => by
      show ratR.add (s n) (ratR.mul (cN ratR b) (s n)) = ratR.mul (ratR.add ratR.one (cN ratR b)) (s n)
      generalize s n = x
      generalize cN ratR b = y
      lib_ring) (RnnEps.rnn_add _ _ hs (rnn_cN s hs b))

end EvenPos

#print axioms EvenPos.z_nn
#print axioms EvenPos.z_sub
#print axioms EvenPos.lat_le
#print axioms EvenPos.rnn_cN

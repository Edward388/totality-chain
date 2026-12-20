/-
  lib/acc/AccMixedOut.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m): an ACC0 formula with
  MOD gates of several primes as one SYM gate over AND gates, before the choice of seeds. For the layered circuit
  glOf of the formula (G = (R + 1) · dpA f ≥ 1 layers, layer primes kAt R ps kd l from the certificate), layer seed
  lists V_l = F (prime of layer l) whose tuples are in range (RangeOK) and have few bad tuples at the input values
  (FewBad), the formula value is
      evA x f = xb (majZ #ss (nest ms (#true ANDs of symS at x))) neg,   ss = prodL' (vecsOf F Gl)   (acc_mixed_out).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymClosedP

namespace LibAccMixedOut
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI
  LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort
  LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne
  LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField

/-- **An ACC0 formula with several primes as one SYM gate over AND gates.** -/
theorem acc_mixed_out (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B t L : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hcf : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B) (hL : (R + 1) * dpA f = L + 1)
    (F : Nat → List (List (List Nat))) (hRg : RangeOK F (glOf (toSlots n R ps fac f) R ps kd B t (L + 1)))
    (w : Nat) (hw : w = (compF R ps fac f n).2.1) (x : Nat → Bool)
    (hFew : FewBad F (varL n x) (L + 1) (glOf (toSlots n R ps fac f) R ps kd B t (L + 1))) :
    evA x f = xb (majZ (lenS (prodL' (vecsOf F (glOf (toSlots n R ps fac f) R ps kd B t (L + 1)))))
      (nest (msOf (glOf (toSlots n R ps fac f) R ps kd B t (L + 1))
          (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B t (L + 1))) 1
          (lenS (prodL' (vecsOf F (glOf (toSlots n R ps fac f) R ps kd B t (L + 1))))))
        (Int.ofNat (cntA (nthB (varL n x)) (symS (layerOf (toSlots n R ps fac f) (L + 1)) (kAt R ps kd (L + 1)) B t
          (glOf (toSlots n R ps fac f) R ps kd B t L)
          (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B t (L + 1))) w
          (prodL' (vecsOf F (glOf (toSlots n R ps fac f) R ps kd B t (L + 1))))))))) (compF R ps fac f n).2.2 := by
  have hcOK : ModsOK (CertOK ps fac) f := mods_mono _ _ (fun _ h => h.1) f hcf
  have hval := layer_value n R ps fac f x hR hv hcOK
  have hPr : PrimeAt (toSlots n R ps fac f) R ps := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨h, i, h1, h2, h3, _⟩ => ⟨h, i, h1, h2, h3⟩
  have hSt := statOK_glOf (toSlots n R ps fac f) R ps kd B t hkd hps hPr (L + 1)
  have hW : AllSl (fun s => s.2.2.length ≤ B) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hcf))
  have hE : ∀ l j p e, j < (toSlots n R ps fac f).length →
      (gateAt l j (nthS (toSlots n R ps fac f) j)).1 = GK.modK p e → e ≤ maxEF fac f := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨_, _, _, _, _, h⟩ => h
  have hG := glStat_glOf (toSlots n R ps fac f) R ps kd B t (maxEF fac f) hkd hps hB1 hW hE (L + 1)
  have hlen := len_glOf (toSlots n R ps fac f) R ps kd B t L
  have hmaj := maj_mixed n x (layerOf (toSlots n R ps fac f) (L + 1)) (kAt R ps kd (L + 1)) B t
    (glOf (toSlots n R ps fac f) R ps kd B t L) (maxEF fac f) hSt hG w
    (vecsOf F (glOf (toSlots n R ps fac f) R ps kd B t (L + 1)))
    (perL_vecsOf F _ hRg) (by rw [hlen]; exact layBad_vecsOf F (varL n x) (L + 1) _ hFew)
  rw [← hval]
  show wireV (evLayers (varL n x) (toLC n R ps fac f).1) (compF R ps fac f n).2 = _
  rw [show (toLC n R ps fac f).1 = revL (gatesG (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) from
    (revL_glOf _ R ps kd B t _).symm, hL]
  show xb (nthB (evLayers (varL n x) (revL (gatesG (glOf (toSlots n R ps fac f) R ps kd B t (L + 1)))))
    (compF R ps fac f n).2.1) (compF R ps fac f n).2.2 = _
  rw [out_valsG, ← hw]
  exact congrArg (fun b => xb b (compF R ps fac f n).2.2) hmaj.symm

end LibAccMixedOut

#print axioms LibAccMixedOut.acc_mixed_out

/-
  T330 piece 3295. found/Pnp3295 -- chain 3, step C3-7 s4 (18t-10c): the register program decides the ACC0-SAT
  decision with the computed seed table. Pnp2937 reads satF (with seedD) as the threshold form of ffS, ffMs, ffFl and
  shows that the register program fP Fp decides satDec. With the seed table FsQ of Pnp3286 the same holds: satFQ of
  Pnp3293 is the threshold form with satSQ, satMsQ, satFlQ (sat_partsQ, by definition) and the same register program,
  with these constants in its registers, stops with register 15 non-empty exactly when satDecQ (dec_satDecQ), which is
  satisfiability by sat_decQ (Pnp3293).
    * satSQ, satMsQ, satFlQ, sat_partsQ, satMs_posQ, satDec_eqQ, dec_satDecQ.
  CIC dependence: none.
-/
import found.Pnp3293
import found.Pnp2937
namespace Found.Pnp3295
set_option autoImplicit false

section parts
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD LibAccFactor LibAccModelTr LibAccSymModel LibAccRestrict LibAccSatTable LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSatD

open Found.Pnp2937 (ffS ffMs ffFl ffMs_pos)

def satSQ (n' k M B : Nat) (f : AF) : Nat := ffS (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) (Found.Pnp3286.FsQ (eOf B) B (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))))
def satMsQ (n' k M B : Nat) (f : AF) : List Nat := ffMs (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) (Found.Pnp3286.FsQ (eOf B) B (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))))
def satFlQ (n' k M B : Nat) (f : AF) : Bool := ffFl (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) (Found.Pnp3286.FsQ (eOf B) B (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))))

/-- **Found.Pnp3293.satFQ is the threshold form with the constants satSQ, satMsQ, satFlQ.** -/
theorem sat_partsQ (n' k M B : Nat) (f : AF) (v : Nat) :
    Found.Pnp3293.satFQ n' k M B f v = xb (majZ (satSQ n' k M B f) (nest (satMsQ n' k M B f) (Int.ofNat v))) (satFlQ n' k M B f) := rfl

theorem satMs_posQ (n' k M B : Nat) (f : AF) : Found.Pnp2923.AllPos (satMsQ n' k M B f) := ffMs_pos _ _ _ _ _ _ _ _ _

theorem satDec_eqQ (n' k M : Nat) (f : AF) :
    Found.Pnp3293.satDecQ n' k M f = LibAccSatTable.anyF (Found.Pnp3293.satFQ n' k M (satB n' k M f) f)
      (LibAccZetaTree.zeta (LibAccZetaTree.insL (Found.Pnp3293.satLQ n' k M (satB n' k M f) f) n')) := rfl

end parts

open Found.Pnp20 (revApp)
open Found.Pnp2879 (RunsI)
open Found.Pnp2869 (rep)
open Found.Pnp2893 (pw2)
open Found.Pnp2897 (mks)
open Found.Pnp2899 (tblM)
open Found.Pnp2912 (zB)
open Found.Pnp2913 (isNe)
open Found.Pnp2915 (fP)
open Found.Pnp2917 (notL)
open Found.Pnp2928 (encL revN)
open Found.Pnp2930 (Fp)
open Found.Pnp2932 (cFp)
open Found.Pnp2933 (anyF_congr)
open Found.Pnp2934 (wd levsOf)
open Found.Pnp2935 (tOf dec_ff)
open Found.Pnp2936 (AllLe conds_of)

/-- **The register program decides Found.Pnp3293.satDecQ (ACC0-SAT) from its constants.** -/
theorem dec_satDecQ (w k1 n' k M Bm : Nat) (f : Found.Pnp815.AF) (K : List Bool)
    (hL : AllLe Bm (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (hBB : Bm * Bm < 2 ^ (w + 1 + k1))
    (h2 : Bm + Bm <= 2 ^ (w + 1 + k1))
    (hS : satSQ n' k M (LibAccSatD.satB n' k M f) f + 2 * Bm + 1 < 2 ^ (w + 1 + k1))
    (hK : K.length = (levsOf (w + 1 + k1) 0 (revN (satMsQ n' k M (LibAccSatD.satB n' k M f) f) [])).length)
    (c c2 : List Bool) (x : Nat -> List Bool)
    (x50 : x 50 = revApp (encL (w + 1 + k1) (levsOf (w + 1 + k1) 0
      (revN (satMsQ n' k M (LibAccSatD.satB n' k M f) f) [])) []) [])
    (x51 : x 51 = revApp K []) (x53 : x 53 = [satFlQ n' k M (LibAccSatD.satB n' k M f) f])
    (x55 : x 55 = revApp (notL (wd (w + 1 + k1) (tOf (satSQ n' k M (LibAccSatD.satB n' k M f) f)
      (satMsQ n' k M (LibAccSatD.satB n' k M f) f)))) [])
    (x57 : x 57 = rep (k1 + 1) false)
    (x21 : x 21 = []) (x22 : x 22 = []) (x23 : x 23 = []) (x24 : x 24 = []) (x25 : x 25 = []) (x26 : x 26 = []) (x27 : x 27 = []) (x29 : x 29 = []) (x30 : x 30 = []) (x31 : x 31 = []) (x32 : x 32 = []) (x33 : x 33 = []) (x34 : x 34 = []) (x35 : x 35 = []) (x36 : x 36 = []) (x37 : x 37 = []) (x38 : x 38 = []) (x39 : x 39 = []) (x40 : x 40 = []) (x41 : x 41 = []) (x42 : x 42 = []) (x43 : x 43 = []) (x44 : x 44 = []) (x45 : x 45 = []) (x46 : x 46 = []) (x52 : x 52 = []) (x56 : x 56 = []) (x58 : x 58 = []) (x59 : x 59 = []) (x60 : x 60 = [])
    (hc : c.length = n') (hc2 : c2.length = n')
    (hB : (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length * pw2 n' < 2 ^ (w + 1))
    (h9 : x 9 = tblM [mks 0 n' (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f)] [])
    (h11 : x 11 = c) (h12 : x 12 = c2) (h13 : x 13 = rep (w + 1) true)
    (h0 : x 0 = []) (hx1 : x 1 = []) (hx2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) (h14 : x 14 = []) (h15 : x 15 = [])
    (h16 : x 16 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool =>
      n <= zB w n' (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length +
        (pw2 n' * (4 * (w + 1) + cFp w k1 (levsOf (w + 1 + k1) 0
          (revN (satMsQ n' k M (LibAccSatD.satB n' k M f) f) [])) + 8) + 2) /\
      RunsI (fP Fp) n 0 x (374 + (12 + (Fp.length + 3))) y /\
      isNe (y 15) = Found.Pnp3293.satDecQ n' k M f := by
  have ⟨hF, ht⟩ := conds_of (w + 1 + k1) Bm _ _ (satMs_posQ n' k M _ f) hL hBB h2 hS
  have ⟨n, y, hn, q, hy⟩ := dec_ff w n' k1 (satSQ n' k M (LibAccSatD.satB n' k M f) f)
    (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f) (satMsQ n' k M (LibAccSatD.satB n' k M f) f) K
    (satFlQ n' k M (LibAccSatD.satB n' k M f) f) (satMs_posQ n' k M _ f) hF hK ht c c2 x x50 x51 x53 x55 x57
    x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x52 x56 x58 x59 x60 hc hc2 hB h9 h11 h12 h13 h0 hx1 hx2 h3 h4 h5 h6 h7 h8 h10 h14 h15 h16
  refine ⟨n, y, hn, q, hy.trans ?_⟩
  rw [satDec_eqQ]
  exact anyF_congr _ _ (fun v => (sat_partsQ n' k M _ f v).symm) _


end Found.Pnp3295

#print axioms Found.Pnp3295.sat_partsQ
#print axioms Found.Pnp3295.satMs_posQ
#print axioms Found.Pnp3295.satDec_eqQ
#print axioms Found.Pnp3295.dec_satDecQ

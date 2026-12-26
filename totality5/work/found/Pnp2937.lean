/-
  T330 piece 2937. found/Pnp2937 -- cell 3, step C3-4: the register program decides satDec.
  The SYM function satF of AccSatD unfolds (FM, FD, FF of AccSymClosedMD) to c |-> xb (majZ S (nest Ms c)) fl with
  S = satS, the moduli Ms = satMs (the fold moduli msOf of AccSumFold, outermost first) and the flip bit fl = satFl
  (sat_parts, by definition). dec_satDec: with these constants in its registers, the AND list satL in the table
  register and one bound Bm on the moduli (Bm Bm < 2^W, Bm + Bm <= 2^W, S + 2 Bm + 1 < 2^W, W = w + 1 + k1), the
  register program fP Fp of Pnp2932 stops with register 15 non-empty exactly when satDec n' k M f, the ACC0-SAT
  decision of AccSatD (sat_dec: satDec = satisfiability).
    * ffS, ffMs, ffFl, ff_parts, satS, satMs, satFl, sat_parts, satMs_pos, dec_satDec.
  CIC dependence: none.
-/
import found.Pnp2936
import lib.acc.AccSatD
namespace Found.Pnp2937
set_option autoImplicit false

section parts
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD LibAccFactor LibAccModelTr LibAccSymModel LibAccRestrict LibAccSatTable LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSatD

/-- the length of the seed list. -/
def ffS (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat) (Fs : Nat → List (List (List Nat))) : Nat := lenS (PF n R ps fac f kd B Lm Fs)

/-- the moduli, outermost first. -/
def ffMs (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat) (Fs : Nat → List (List (List Nat))) : List Nat :=
  msOf (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))
    (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1
    (lenS (PF n R ps fac f kd B Lm Fs))

/-- the flip bit. -/
def ffFl (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (_kd _B _Lm : Nat) (_Fs : Nat → List (List (List Nat))) : Bool := (compF R ps fac f n).2.2

theorem ff_parts (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat) (Fs : Nat → List (List (List Nat))) (c : Nat) :
    FF n R ps fac f kd B Lm Fs c = xb (majZ (ffS n R ps fac f kd B Lm Fs) (nest (ffMs n R ps fac f kd B Lm Fs) (Int.ofNat c))) (ffFl n R ps fac f kd B Lm Fs) := rfl

theorem ffMs_pos (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat) (Fs : Nat → List (List (List Nat))) : Found.Pnp2923.AllPos (ffMs n R ps fac f kd B Lm Fs) := Found.Pnp2936.ms_pos _ _ _ _

def satS (n' k M B : Nat) (f : AF) : Nat := ffS (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) (seedD (eOf B) B (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))))
def satMs (n' k M B : Nat) (f : AF) : List Nat := ffMs (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) (seedD (eOf B) B (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))))
def satFl (n' k M B : Nat) (f : AF) : Bool := ffFl (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) (seedD (eOf B) B (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))))

/-- **satF is the threshold form with the constants satS, satMs, satFl.** -/
theorem sat_parts (n' k M B : Nat) (f : AF) (v : Nat) :
    satF n' k M B f v = xb (majZ (satS n' k M B f) (nest (satMs n' k M B f) (Int.ofNat v))) (satFl n' k M B f) := rfl

theorem satMs_pos (n' k M B : Nat) (f : AF) : Found.Pnp2923.AllPos (satMs n' k M B f) := ffMs_pos _ _ _ _ _ _ _ _ _

theorem satDec_eq (n' k M : Nat) (f : AF) :
    satDec n' k M f = LibAccSatTable.anyF (satF n' k M (satB n' k M f) f)
      (LibAccZetaTree.zeta (LibAccZetaTree.insL (satL n' k M (satB n' k M f) f) n')) := rfl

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

/-- **The register program decides satDec (ACC0-SAT) from its constants.** -/
theorem dec_satDec (w k1 n' k M Bm : Nat) (f : Found.Pnp815.AF) (K : List Bool)
    (hL : AllLe Bm (satMs n' k M (LibAccSatD.satB n' k M f) f)) (hBB : Bm * Bm < 2 ^ (w + 1 + k1))
    (h2 : Bm + Bm <= 2 ^ (w + 1 + k1))
    (hS : satS n' k M (LibAccSatD.satB n' k M f) f + 2 * Bm + 1 < 2 ^ (w + 1 + k1))
    (hK : K.length = (levsOf (w + 1 + k1) 0 (revN (satMs n' k M (LibAccSatD.satB n' k M f) f) [])).length)
    (c c2 : List Bool) (x : Nat -> List Bool)
    (x50 : x 50 = revApp (encL (w + 1 + k1) (levsOf (w + 1 + k1) 0
      (revN (satMs n' k M (LibAccSatD.satB n' k M f) f) [])) []) [])
    (x51 : x 51 = revApp K []) (x53 : x 53 = [satFl n' k M (LibAccSatD.satB n' k M f) f])
    (x55 : x 55 = revApp (notL (wd (w + 1 + k1) (tOf (satS n' k M (LibAccSatD.satB n' k M f) f)
      (satMs n' k M (LibAccSatD.satB n' k M f) f)))) [])
    (x57 : x 57 = rep (k1 + 1) false)
    (x21 : x 21 = []) (x22 : x 22 = []) (x23 : x 23 = []) (x24 : x 24 = []) (x25 : x 25 = []) (x26 : x 26 = []) (x27 : x 27 = []) (x29 : x 29 = []) (x30 : x 30 = []) (x31 : x 31 = []) (x32 : x 32 = []) (x33 : x 33 = []) (x34 : x 34 = []) (x35 : x 35 = []) (x36 : x 36 = []) (x37 : x 37 = []) (x38 : x 38 = []) (x39 : x 39 = []) (x40 : x 40 = []) (x41 : x 41 = []) (x42 : x 42 = []) (x43 : x 43 = []) (x44 : x 44 = []) (x45 : x 45 = []) (x46 : x 46 = []) (x52 : x 52 = []) (x56 : x 56 = []) (x58 : x 58 = []) (x59 : x 59 = []) (x60 : x 60 = [])
    (hc : c.length = n') (hc2 : c2.length = n')
    (hB : (LibAccSatD.satL n' k M (LibAccSatD.satB n' k M f) f).length * pw2 n' < 2 ^ (w + 1))
    (h9 : x 9 = tblM [mks 0 n' (LibAccSatD.satL n' k M (LibAccSatD.satB n' k M f) f)] [])
    (h11 : x 11 = c) (h12 : x 12 = c2) (h13 : x 13 = rep (w + 1) true)
    (h0 : x 0 = []) (hx1 : x 1 = []) (hx2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) (h14 : x 14 = []) (h15 : x 15 = [])
    (h16 : x 16 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool =>
      n <= zB w n' (LibAccSatD.satL n' k M (LibAccSatD.satB n' k M f) f).length +
        (pw2 n' * (4 * (w + 1) + cFp w k1 (levsOf (w + 1 + k1) 0
          (revN (satMs n' k M (LibAccSatD.satB n' k M f) f) [])) + 8) + 2) /\
      RunsI (fP Fp) n 0 x (374 + (12 + (Fp.length + 3))) y /\
      isNe (y 15) = LibAccSatD.satDec n' k M f := by
  have ⟨hF, ht⟩ := conds_of (w + 1 + k1) Bm _ _ (satMs_pos n' k M _ f) hL hBB h2 hS
  have ⟨n, y, hn, q, hy⟩ := dec_ff w n' k1 (satS n' k M (LibAccSatD.satB n' k M f) f)
    (LibAccSatD.satL n' k M (LibAccSatD.satB n' k M f) f) (satMs n' k M (LibAccSatD.satB n' k M f) f) K
    (satFl n' k M (LibAccSatD.satB n' k M f) f) (satMs_pos n' k M _ f) hF hK ht c c2 x x50 x51 x53 x55 x57
    x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x52 x56 x58 x59 x60 hc hc2 hB h9 h11 h12 h13 h0 hx1 hx2 h3 h4 h5 h6 h7 h8 h10 h14 h15 h16
  refine ⟨n, y, hn, q, hy.trans ?_⟩
  rw [satDec_eq]
  exact anyF_congr _ _ (fun v => (sat_parts n' k M _ f v).symm) _

end Found.Pnp2937

#print axioms Found.Pnp2937.ff_parts
#print axioms Found.Pnp2937.ffMs_pos
#print axioms Found.Pnp2937.sat_parts
#print axioms Found.Pnp2937.satMs_pos
#print axioms Found.Pnp2937.satDec_eq
#print axioms Found.Pnp2937.dec_satDec

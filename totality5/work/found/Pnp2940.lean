/-
  T330 piece 2940. found/Pnp2940 -- cell 3, step C3-6b: the whole decider as DecRMT, given a front program.
  LayOK collects the register layout that dec_satDec (Pnp2937) needs (table, counters, constants, empty working
  registers); ParOK the conditions on the parameters (one bound Bm on the moduli and the widths). dec_rmt: if a front
  program Pre turns every input inpR x into a layout LayOK for parameters chosen from x within Tp |x| steps, and the
  parameters satisfy ParOK, then D3 Pre (fP Fp) outP (Pnp2939) decides x |-> satDec (n' x) (k x) (M x) (f x) in the
  sense of DecRMT (Pnp2290), with time Tp + the table-step bound + 3. What is left of cell 3's decider is the front
  program and the time count.
    * len_sP, len_fP, LayOK, ParOK, decB, dec_rmt.
  CIC dependence: none.
-/
import found.Pnp2937
import found.Pnp2939
import found.Pnp2290
namespace Found.Pnp2940
set_option autoImplicit false
open Found.Pnp20 (Ins revApp)
open Found.Pnp2879 (RunsI)
open Found.Pnp2869 (rep)
open Found.Pnp2882 (shiftL)
open Found.Pnp2893 (pw2)
open Found.Pnp2897 (mks)
open Found.Pnp2899 (tblM)
open Found.Pnp2912 (zB)
open Found.Pnp2913 (sP isNe len_shiftL)
open Found.Pnp2915 (fP)
open Found.Pnp2917 (notL)
open Found.Pnp2928 (encL revN)
open Found.Pnp2930 (Fp)
open Found.Pnp2932 (cFp)
open Found.Pnp2934 (wd levsOf)
open Found.Pnp2935 (tOf)
open Found.Pnp2936 (AllLe)
open Found.Pnp2939 (outP out_run D3 d3_run len_app')
open Found.Pnp2290 (DecRMT)
open Found.Pnp59 (inpR)

theorem len_sP (P : List Ins) : (sP P).length = 12 + (P.length + 3) := by
  show (Found.Pnp2913.hd5 P ++ (shiftL 5 (Found.Pnp2876.wmvP 9 14) ++ (shiftL 12 P ++ Found.Pnp2913.tl P))).length = _
  rw [len_app', len_app', len_app', len_shiftL, len_shiftL]
  show 5 + (7 + (P.length + 3)) = 12 + (P.length + 3)
  rw [<- Nat.add_assoc]

set_option maxRecDepth 100000 in
theorem len_fP (P : List Ins) : (fP P).length = 374 + (12 + (P.length + 3)) := by
  show (shiftL 0 Found.Pnp2908.zP ++ (shiftL 374 (sP P) ++ [])).length = _
  rw [len_app', len_app', len_shiftL, len_shiftL, len_sP]
  rfl

/-- the register layout of dec_satDec. -/
structure LayOK (w k1 n' k M : Nat) (f : Found.Pnp815.AF) (K c c2 : List Bool) (x : Nat -> List Bool) : Prop where
  x50 : x 50 = revApp (encL (w + 1 + k1) (levsOf (w + 1 + k1) 0 (revN (Found.Pnp2937.satMs n' k M (LibAccSatD.satB n' k M f) f) [])) []) []
  x51 : x 51 = revApp K []
  x53 : x 53 = [Found.Pnp2937.satFl n' k M (LibAccSatD.satB n' k M f) f]
  x55 : x 55 = revApp (notL (wd (w + 1 + k1) (tOf (Found.Pnp2937.satS n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp2937.satMs n' k M (LibAccSatD.satB n' k M f) f)))) []
  x57 : x 57 = rep (k1 + 1) false
  h9 : x 9 = tblM [mks 0 n' (LibAccSatD.satL n' k M (LibAccSatD.satB n' k M f) f)] []
  h11 : x 11 = c
  h12 : x 12 = c2
  h13 : x 13 = rep (w + 1) true
  e0 : x 0 = []
  e1 : x 1 = []
  e2 : x 2 = []
  e3 : x 3 = []
  e4 : x 4 = []
  e5 : x 5 = []
  e6 : x 6 = []
  e7 : x 7 = []
  e8 : x 8 = []
  e10 : x 10 = []
  e14 : x 14 = []
  e15 : x 15 = []
  e16 : x 16 = []
  e21 : x 21 = []
  e22 : x 22 = []
  e23 : x 23 = []
  e24 : x 24 = []
  e25 : x 25 = []
  e26 : x 26 = []
  e27 : x 27 = []
  e29 : x 29 = []
  e30 : x 30 = []
  e31 : x 31 = []
  e32 : x 32 = []
  e33 : x 33 = []
  e34 : x 34 = []
  e35 : x 35 = []
  e36 : x 36 = []
  e37 : x 37 = []
  e38 : x 38 = []
  e39 : x 39 = []
  e40 : x 40 = []
  e41 : x 41 = []
  e42 : x 42 = []
  e43 : x 43 = []
  e44 : x 44 = []
  e45 : x 45 = []
  e46 : x 46 = []
  e52 : x 52 = []
  e56 : x 56 = []
  e58 : x 58 = []
  e59 : x 59 = []
  e60 : x 60 = []

/-- the conditions on the parameters. -/
structure ParOK (w k1 n' k M Bm : Nat) (f : Found.Pnp815.AF) (K c c2 : List Bool) : Prop where
  hL : AllLe Bm (Found.Pnp2937.satMs n' k M (LibAccSatD.satB n' k M f) f)
  hBB : Bm * Bm < 2 ^ (w + 1 + k1)
  h2 : Bm + Bm <= 2 ^ (w + 1 + k1)
  hS : (Found.Pnp2937.satS n' k M (LibAccSatD.satB n' k M f) f) + 2 * Bm + 1 < 2 ^ (w + 1 + k1)
  hK : K.length = (levsOf (w + 1 + k1) 0 (revN (Found.Pnp2937.satMs n' k M (LibAccSatD.satB n' k M f) f) [])).length
  hc : c.length = n'
  hc2 : c2.length = n'
  hB : (LibAccSatD.satL n' k M (LibAccSatD.satB n' k M f) f).length * pw2 n' < 2 ^ (w + 1)

/-- the step bound of the table step. -/
def decB (w k1 n' k M : Nat) (f : Found.Pnp815.AF) : Nat :=
  zB w n' (LibAccSatD.satL n' k M (LibAccSatD.satB n' k M f) f).length + (pw2 n' * (4 * (w + 1) + cFp w k1 (levsOf (w + 1 + k1) 0 (revN (Found.Pnp2937.satMs n' k M (LibAccSatD.satB n' k M f) f) [])) + 8) + 2)

/-- **The whole decider: front program, table step and output step, as DecRMT.** -/
theorem dec_rmt (Pre : List Ins) (Tp T : Nat -> Nat) (pw pk1 pn pk pM pB : List Bool -> Nat)
    (pf : List Bool -> Found.Pnp815.AF) (pK pc pc2 : List Bool -> List Bool)
    (hPre : forall x, Exists fun n => Exists fun z => n <= Tp x.length /\ RunsI Pre n 0 (inpR x) Pre.length z /\
      LayOK (pw x) (pk1 x) (pn x) (pk x) (pM x) (pf x) (pK x) (pc x) (pc2 x) z)
    (hPar : forall x, ParOK (pw x) (pk1 x) (pn x) (pk x) (pM x) (pB x) (pf x) (pK x) (pc x) (pc2 x))
    (hT : forall x, Tp x.length + decB (pw x) (pk1 x) (pn x) (pk x) (pM x) (pf x) + 3 <= T x.length) :
    DecRMT (D3 Pre (fP Fp) outP) T (fun x => LibAccSatD.satDec (pn x) (pk x) (pM x) (pf x)) := by
  intro x
  have ⟨n1, z, hn1, r1, L⟩ := hPre x
  have P := hPar x
  have ⟨n2, y, hn2, r2, hy⟩ := Found.Pnp2937.dec_satDec (pw x) (pk1 x) (pn x) (pk x) (pM x) (pB x) (pf x) (pK x)
    P.hL P.hBB P.h2 P.hS P.hK (pc x) (pc2 x) z L.x50 L.x51 L.x53 L.x55 L.x57
    L.e21 L.e22 L.e23 L.e24 L.e25 L.e26 L.e27 L.e29 L.e30 L.e31 L.e32 L.e33 L.e34 L.e35 L.e36 L.e37 L.e38 L.e39 L.e40 L.e41 L.e42 L.e43 L.e44 L.e45 L.e46 L.e52 L.e56 L.e58 L.e59 L.e60 P.hc P.hc2 P.hB L.h9 L.h11 L.h12 L.h13
    L.e0 L.e1 L.e2 L.e3 L.e4 L.e5 L.e6 L.e7 L.e8 L.e10 L.e14 L.e15 L.e16
  rw [<- len_fP] at r2
  have ⟨w3, r3, hw⟩ := out_run y
  have r := d3_run Pre (fP Fp) outP n1 n2 3 (inpR x) z y w3 r1 r2 r3
  refine ⟨n1 + n2 + 3, w3, Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hn1 hn2) 3) (hT x), r.1, r.2, ?_⟩
  rw [hw, hy]

end Found.Pnp2940

#print axioms Found.Pnp2940.len_sP
#print axioms Found.Pnp2940.len_fP
#print axioms Found.Pnp2940.dec_rmt

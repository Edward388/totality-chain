/-
  T330 piece 3371. found/Pnp3371 -- chain 3, step 18t-11h-20k: window 4's decider as DecRMT from any front program that
  lays out dec_front's registers.
  LayQ n' k M f x collects the register values dec_front (Pnp3363) asks for: the five front registers and the table,
  counter and width registers at the width Qp of Pnp3361, and the empty work registers. decBQ is dec_front's step
  bound. If a front program Pre turns every input inpR x into a layout LayQ for parameters read from x within Tp |x|
  steps, then D3 Pre (fP Fp) outP (Pnp2939) decides x |-> satDecQ (pn x) (pk x) (pM x) (pf x) in the sense of DecRMT
  with time Tp + decBQ + 3 (dec_rmtQ). Unlike dec_rmt of Pnp2940 there is no parameter condition left: params_ok
  discharges it.
    * LayQ, decBQ, dec_rmtQ.
  CIC dependence: none.
-/
import found.Pnp3363
import found.Pnp2940
namespace Found.Pnp3371
set_option autoImplicit false
open Found.Pnp3295 (satSQ satMsQ satFlQ)
open Found.Pnp20 (Ins revApp)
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
open Found.Pnp2934 (wd levsOf)
open Found.Pnp2935 (tOf)
open Found.Pnp2939 (outP out_run D3 d3_run)
open Found.Pnp2290 (DecRMT)
open Found.Pnp59 (inpR)

/-- the register layout dec_front asks for. -/
structure LayQ (n' k M : Nat) (f : Found.Pnp815.AF) (x : Nat -> List Bool) : Prop where
  x50 : x 50 = revApp (encL ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) (levsOf ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) 0 (revN (satMsQ n' k M (LibAccSatD.satB n' k M f) f) [])) []) []
  x51 : x 51 = revApp (rep (levsOf ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) 0 (revN (satMsQ n' k M (LibAccSatD.satB n' k M f) f) [])).length false) []
  x53 : x 53 = [satFlQ n' k M (LibAccSatD.satB n' k M f) f]
  x55 : x 55 = revApp (notL (wd ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) (tOf (satSQ n' k M (LibAccSatD.satB n' k M f) f) (satMsQ n' k M (LibAccSatD.satB n' k M f) f)))) []
  x57 : x 57 = rep (0 + 1) false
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
  h9 : x 9 = tblM [mks 0 n' (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f)] []
  h11 : x 11 = rep n' false
  h12 : x 12 = rep n' false
  h13 : x 13 = rep ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1) true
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

/-- dec_front's step bound. -/
def decBQ (n' k M : Nat) (f : Found.Pnp815.AF) : Nat :=
  zB (Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) n' (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length +
    (pw2 n' * (4 * ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1) + cFp (Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) 0 (levsOf ((Found.Pnp3361.Qp (Found.Pnp3361.sumL (satMsQ n' k M (LibAccSatD.satB n' k M f) f)) (satSQ n' k M (LibAccSatD.satB n' k M f) f) (Found.Pnp3293.satLQ n' k M (LibAccSatD.satB n' k M f) f).length (pw2 n')) + 1 + 0) 0 (revN (satMsQ n' k M (LibAccSatD.satB n' k M f) f) [])) + 8) + 2)

/-- **window 4's decider as DecRMT from a front program laying out dec_front's registers.** -/
theorem dec_rmtQ (Pre : List Ins) (Tp T : Nat -> Nat) (pn pk pM : List Bool -> Nat) (pf : List Bool -> Found.Pnp815.AF)
    (hPre : forall x, Exists fun n => Exists fun z => n <= Tp x.length /\ RunsI Pre n 0 (inpR x) Pre.length z /\
      LayQ (pn x) (pk x) (pM x) (pf x) z)
    (hT : forall x, Tp x.length + decBQ (pn x) (pk x) (pM x) (pf x) + 3 <= T x.length) :
    DecRMT (D3 Pre (fP Fp) outP) T (fun x => Found.Pnp3293.satDecQ (pn x) (pk x) (pM x) (pf x)) := by
  intro x
  have ⟨n1, z, hn1, r1, L⟩ := hPre x
  have ⟨n2, y, hn2, r2, hy⟩ := Found.Pnp3363.dec_front (pn x) (pk x) (pM x) (pf x) z L.x50 L.x51 L.x53 L.x55 L.x57
    L.e21 L.e22 L.e23 L.e24 L.e25 L.e26 L.e27 L.e29 L.e30 L.e31 L.e32 L.e33 L.e34 L.e35 L.e36 L.e37 L.e38 L.e39 L.e40 L.e41 L.e42 L.e43 L.e44 L.e45 L.e46 L.e52 L.e56 L.e58 L.e59 L.e60 L.h9 L.h11 L.h12 L.h13 L.e0 L.e1 L.e2 L.e3 L.e4 L.e5 L.e6 L.e7 L.e8 L.e10 L.e14 L.e15 L.e16
  rw [<- Found.Pnp2940.len_fP] at r2
  have ⟨w3, r3, hw⟩ := out_run y
  have r := d3_run Pre (fP Fp) outP n1 n2 3 (inpR x) z y w3 r1 r2 r3
  refine ⟨n1 + n2 + 3, w3, Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hn1 hn2) 3) (hT x), r.1, r.2, ?_⟩
  rw [hw, hy]

end Found.Pnp3371

#print axioms Found.Pnp3371.dec_rmtQ

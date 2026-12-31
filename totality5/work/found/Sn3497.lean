/-
  T330 generated piece Sn3497 (gen_seedless.py from found/Nc3497, seedless count of Pnp3613/Pnp3614). found/Sn3497 -- H67 route (i), step 8f-4c: the whole decider program runs to its end.
  decProg (Pnp3484) has the head blocks at 0 (dupP, lgP, dupP, mvallP, then the calls of the marker and start-state
  programs), the round loop at zL and the output call at zO followed by the move to register 16. The three runs are
  chained by Pnp21.runs_seq: head3_run (Pnp3476, o = 0) leaves the loop invariant QL at round 0 with the round
  counter 0^N in register 10; loop_decO (Pnp3482, o = zL, exit zO) runs the N rounds; out_run (Pnp3480, z = zO)
  calls the output program on register 1 and moves the answer to register 16. So from the input registers of the
  source table the program stops at its end zM + 5 with register 16 = revApp (hO (false :: itG stepH6 h2 src N v0)) []
  (dec_run), in at most the sum of the three step bounds (hB + lB + oB).
    * hB, lB, oB, dec_run.
  CIC dependence: none.
-/
import found.Sn3484
import found.Sl3585
import found.Sn3480
import found.Sn3482
import found.Pnp3614
namespace Found.Sn3497
set_option autoImplicit false
open Found.Sl3585 (eB)
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)

open Found.Sn3424 (QL cB)
open Found.Sn3455 (srcF v0F LmF)
open Found.Sl3436 (StIn6 stepH6)
open Found.Sl3440 (h2)
open Found.Sn3415 (itG)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Sn3476 (cAB head3_run)
open Found.Sn3484 (decProg dec_layout zV zL zO zM)

/-- the step bound of the head blocks (Pnp3476 head3_run). -/
def hB (T : List Bool) (N : Nat) (v0 : List Bool) (mK mV : Nat) (FK FV : List Ins) : Nat :=
  10 * T.length + 3 + (lgF T.length T.length + 1) * (5 * T.length + 12) +
    (10 * lgF T.length T.length + 3 + (3 * lgF T.length T.length + 1)) +
    cAB (List.replicate (lgF T.length T.length) true) (List.replicate N false) mK FK +
    cAB (List.replicate (lgF T.length T.length) true) v0 mV FV

/-- the step bound of the round loop (Pnp3482 loop_decO). -/
def lB (srcLen Lm N m m2 : Nat) (F F2 : List Ins) : Nat :=
  N * (cB srcLen Lm Lm F F2 m Lm m2 + 2) + 1

/-- the step bound of the output block (Pnp3480 out_run). -/
def oB (v : List Bool) (hO : List Bool -> List Bool) (m : Nat) (FO : List Ins) : Nat :=
  ((3 * v.length + 1) + (3 * v.length + 1) + 1 + m) + callB (false :: v).length m (maxR FO + 17) +
    ((3 * (hO (false :: v)).length + 1) + (3 * (hO (false :: v)).length + 1)) + 1 + (3 * (hO (false :: v)).length + 1)

/-- **the decider program runs from the input registers to its end.** -/
theorem dec_run (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV)
    (PO : List Bool -> Prop) (FO : List Ins) (eO : PE) (hO : List Bool -> List Bool) (cO : CompRMD PO FO eO hO)
    (mK mV m m2 mO N : Nat)
    (hPK : PK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true))
    (hPV : PV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true))
    (hmK : pe eK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true).length <= mK)
    (hmV : pe eV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true).length <= mV)
    (eK0 : hK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true) = v0F n Lq l M hh g k P0)
    (hm : pe e (LmF n Lq l M hh g k P0.length N + 1) <= m) (hm2 : pe e2 (LmF n Lq l M hh g k P0.length N + 1) <= m2)
    (hPO : PO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)))
    (hmO : pe eO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length <= mO) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= hB (srcF k f) N (v0F n Lq l M hh g k P0) mK mV FK FV +
        lB (srcF k f).length (LmF n Lq l M hh g k P0.length N) N m m2 F F2 +
        oB (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) hO mO FO /\
      Runs (decProg mK mV m m2 mO FK FV F F2 FO) NN 0 (inpR (srcF k f)) (zM mK mV m m2 mO FK FV F F2 FO + 5) y /\
      y 16 = revApp (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) [] :=
  match dec_layout mK mV m m2 mO FK FV F F2 FO with
  | ⟨f1, f2, f3, f4, s1, s2, sL, sO, fO⟩ =>
    match head3_run (decProg mK mV m m2 mO FK FV F F2 FO) 0 f1 f2 f3 f4 PK FK eK hK cK mK PV FV eV hV cV mV s1 s2
      (srcF k f) hPK hPV hmK hmV stepH6 h2 (v0F n Lq l M hh g k P0) N eK0 eV0 with
    | ⟨N1, y1, hN1, hR1, hq1, hk1⟩ =>
      match Found.Sn3482.loop_decO n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 (decProg mK mV m m2 mO FK FV F F2 FO)
        (zL mK mV FK FV) m m2 (zO mK mV m m2 FK FV F F2) N sL hm hm2 y1 y1 hq1 hk1 with
      | ⟨N2, y2, hN2, hR2, hq2⟩ =>
        match Found.Sn3480.out_run PO FO eO hO cO (decProg mK mV m m2 mO FK FV F F2 FO) (zO mK mV m m2 FK FV F F2) mO sO fO
          (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) hPO hmO y2 hq2.1 hq2.2.2.2.2.2.1 hq2.2.2.2.2.2.2.1
          hq2.2.2.2.2.2.2.2.1 hq2.2.2.2.2.2.2.2.2.1 hq2.2.2.2.2.2.2.2.2.2.1 with
        | ⟨N3, y3, hN3, hR3, h16, _, _⟩ =>
          ⟨N1 + N2 + N3, y3, Nat.add_le_add (Nat.add_le_add hN1 hN2) hN3,
            runs_seq _ _ _ _ _ _ _ _ _ (runs_seq _ _ _ _ _ _ _ _ _ hR1 hR2) hR3, h16⟩

end Found.Sn3497

#print axioms Found.Sn3497.dec_run

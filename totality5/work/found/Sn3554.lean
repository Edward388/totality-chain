/-
  T330 generated piece Sn3554 (gen_seedless.py from found/Nc3554, seedless count of Pnp3613/Pnp3614). found/Sn3554 -- H67 route (i), step 8f-5b-4b: the decider with the prep call runs to its end.
  decProgH (Pnp3553) runs from the input registers: the head blocks, the N rounds (loop_decOE, counter empty at the
  exit), the prep call (Pnp3403 call_at), which replaces the round-N state vN in register 1 by hP (false :: vN) and keeps
  the source and the empty registers, so the invariant QL of the final phase holds at round 0 with that state (ql_prep),
  the clearing pop, the mark push, one phase of the final step program with the update program (Pnp3547 one_phase) and
  the output move. Register 16 then holds the reversed value hO (false :: foldS hF (hP (false :: vN)) src) (dec_runH).
    * ql_prep, cPB, dec_runH.
  CIC dependence: none.
-/
import found.Sn3551
import found.Sn3553
import found.Sn3552
import found.Sn3547
import found.Sn3497
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3554
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp upd)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp3352 (CompRMD)
open Found.Sn3424 (QL cB)
open Found.Sn3455 (srcF v0F LmF)
open Found.Sl3436 (StIn6 stepH6)
open Found.Sl3440 (h2)
open Found.Sn3415 (itG)
open Found.Pnp3366 (foldS GoodF)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Sn3476 (head3_run)
open Found.Sn3484 (zO zL)
open Found.Sn3497 (hB lB)
open Found.Sn3553 (zP zH decProgH decH_layout)
open Found.Sn3552 (ql_upd hBG)
open Found.Owf127 (maxR)
open Found.Owf170 (callB)
open Found.Sn3476 (lt11)

/-- the final phase invariant after the prep call, from the round invariant before it. -/
theorem ql_prep (h h2' hF hO : List Bool -> List Bool) (src v0 w : List Bool) (x0 x R : Nat -> List Bool) (N : Nat)
    (hq : QL 11 1 2 3 4 5 6 7 8 9 10 h h2' src v0 x0 N x) (a1 : R 1 = w) (a2 : R 2 = []) (a3 : R 3 = []) (a4 : R 4 = [])
    (a5 : R 5 = []) (as : forall d, R (d + 11) = [])
    (ao : forall i, i < 11 -> Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> R i = x i) :
    QL 11 1 2 3 4 5 6 7 8 9 10 hF hO src w R 0 R :=
  match hq with
  | ⟨_, qsrc, qTb, q1, q2, _, _, _, _, _, _⟩ =>
    ⟨a1, (ao 7 (lt11 7 3 rfl) rfl rfl rfl rfl rfl).trans qsrc, (ao 6 (lt11 6 4 rfl) rfl rfl rfl rfl rfl).trans qTb,
      (ao 8 (lt11 8 2 rfl) rfl rfl rfl rfl rfl).trans q1, (ao 9 (lt11 9 1 rfl) rfl rfl rfl rfl rfl).trans q2,
      a2, a3, a4, a5, as, fun _ _ _ => rfl⟩

/-- the step bound of the prep call (Pnp3403 call_at). -/
def cPB (v w : List Bool) (mP : Nat) (FP : List Ins) : Nat :=
  ((3 * v.length + 1) + (3 * v.length + 1) + 1 + mP) + callB (false :: v).length mP (maxR FP + 17) +
    ((3 * w.length + 1) + (3 * w.length + 1)) + 1

/-- **the decider program with the prep call runs from the input registers to its end.** -/
theorem dec_runH (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV)
    (PP : List Bool -> Prop) (FP : List Ins) (eP : PE) (hP : List Bool -> List Bool) (cP : CompRMD PP FP eP hP)
    (PF : List Bool -> Prop) (FF : List Ins) (eF : PE) (hFs : List Bool -> List Bool) (cF : CompRMD PF FF eF hFs)
    (PO : List Bool -> Prop) (FO : List Ins) (eO : PE) (hO : List Bool -> List Bool) (cO : CompRMD PO FO eO hO)
    (mK mV m m2 mP mF mF2 N LF La Lb : Nat)
    (hPK : PK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true))
    (hPV : PV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true))
    (hmK : pe eK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true).length <= mK)
    (hmV : pe eV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true).length <= mV)
    (eK0 : hK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true) = v0F n Lq l M hh g k P0)
    (hm : pe e (LmF n Lq l M hh g k P0.length N + 1) <= m) (hm2 : pe e2 (LmF n Lq l M hh g k P0.length N + 1) <= m2)
    (hPP : PP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)))
    (hmP : pe eP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length <= mP)
    (hG : GoodF PF eF hFs mF LF (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) (srcF k f))
    (hPO : PO (false :: foldS hFs (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) (srcF k f)))
    (hmO : pe eO (false :: foldS hFs (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) (srcF k f)).length <= mF2)
    (hLa : (foldS hFs (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) (srcF k f)).length <= La)
    (hLb : (hO (false :: foldS hFs (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) (srcF k f))).length <= Lb) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= hB (srcF k f) N (v0F n Lq l M hh g k P0) mK mV FK FV +
        lB (srcF k f).length (LmF n Lq l M hh g k P0.length N) N m m2 F F2 +
        cPB (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) mP FP +
        hBG (srcF k f) La Lb FF FO mF LF mF2
          (hO (false :: foldS hFs (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) (srcF k f))) /\
      Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) NN 0 (inpR (srcF k f))
        (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) y /\
      y 16 = revApp (hO (false :: foldS hFs (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) (srcF k f))) [] :=
  match decH_layout mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO with
  | ⟨f1, f2, f3, f4, s1, s2, sL, sP, pC, pP, sF, fO⟩ =>
    match head3_run (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) 0 f1 f2 f3 f4 PK FK eK hK cK mK PV FV eV hV cV mV s1 s2
      (srcF k f) hPK hPV hmK hmV stepH6 h2 (v0F n Lq l M hh g k P0) N eK0 eV0 with
    | ⟨N1, y1, hN1, hR1, hq1, hk1⟩ =>
      match Found.Sn3551.loop_decOE n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO)
        (zL mK mV FK FV) m m2 (zO mK mV m m2 FK FV F F2) N sL hm hm2 y1 y1 hq1 hk1 with
      | ⟨N2, y2, hN2, hR2, hq2, hk2⟩ =>
        match Found.Sl3585.call_at PP FP eP hP cP (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (zO mK mV m m2 FK FV F F2)
          11 1 2 3 4 5 mP sP (lt11 1 9 rfl) (lt11 2 8 rfl) (lt11 3 7 rfl) (lt11 4 6 rfl) (lt11 5 5 rfl)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) hPP hmP y2
          hq2.1 hq2.2.2.2.2.2.1 hq2.2.2.2.2.2.2.1 hq2.2.2.2.2.2.2.2.1 hq2.2.2.2.2.2.2.2.2.1 hq2.2.2.2.2.2.2.2.2.2.1 with
        | ⟨N3, R2, hN3, hR3, a1, a2, a3, a4, a5, as, ao⟩ =>
          have hq3 := ql_prep stepH6 h2 hFs hO (srcF k f) (v0F n Lq l M hh g k P0)
            (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) y1 y2 R2 N hq2 a1 a2 a3 a4 a5 as ao
          have hR10 : R2 10 = [] := (ao 10 (lt11 10 0 rfl) rfl rfl rfl rfl rfl).trans hk2
          have rC := Found.Pnp2869.run1_popE _ _ 10 _ _ _ pC R2 hR10
          have rP := Found.Pnp2869.run1_push _ _ 10 false pP R2
          have hq4 := ql_upd hFs hO (srcF k f) (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) R2 R2
            (upd R2 10 (false :: R2 10)) 0 hq3 (fun i hi => Found.Pnp20.upd_other R2 10 i _ hi)
          have hx10 : upd R2 10 (false :: R2 10) 10 = [false] := by
            rw [Found.Pnp20.upd_same, hR10]
          match Found.Sn3547.one_phase PF FF eF hFs cF PO FO eO hO cO (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO)
            (zP mK mV m m2 mP FK FV F F2 FP + 2) mF mF2 (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) LF La Lb sF (srcF k f)
            (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) R2 _ hq4 hx10 hG hPO hmO hLa hLb with
          | ⟨N4, y5, hN4, hR4, y51, hq5⟩ =>
            match Found.Pnp2343.mvall_run (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO)
              1 16 fO rfl _ [] y5 y51 (hq5.2.2.2.2.2.2.2.2.2.1 5) with
            | ⟨y, hR5, _, y16, _⟩ =>
              ⟨N1 + N2 + N3 + (1 + 1 + N4 + (3 * (hO (false :: foldS hFs (hP (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) (srcF k f))).length + 1)), y,
                Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hN1 hN2) hN3) (Nat.add_le_add_right (Nat.add_le_add_left hN4 (1 + 1)) _),
                runs_seq _ _ _ _ _ _ _ _ _ (runs_seq _ _ _ _ _ _ _ _ _ (runs_seq _ _ _ _ _ _ _ _ _ hR1 hR2) hR3)
                  (runs_seq _ _ _ _ _ _ _ _ _ (runs_seq _ _ _ _ _ _ _ _ _ (runs_seq _ _ _ _ _ _ _ _ _ rC rP) hR4) hR5), y16⟩

end Found.Sn3554

#print axioms Found.Sn3554.ql_prep
#print axioms Found.Sn3554.dec_runH

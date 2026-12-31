/-
  T330 generated piece Sn3552 (gen_seedless.py from found/Nc3552, seedless count of Pnp3613/Pnp3614). found/Sn3552 -- H67 route (i), step 8f-5b-3: the decider program with the final phase runs to its end.
  The program decProgG (Pnp3550) runs from the input registers: the head blocks (Pnp3476 head3_run), the N rounds
  (Pnp3551 loop_decOE, which also leaves the counter register 10 empty), the clearing pop (one step on the empty register),
  the mark push, one phase of the final step program FF with the update program FO (Pnp3547 one_phase, after ql_switch
  and ql_upd carry the invariant past the push) and the output move. Register 16 then holds the reversed value
  hO (false :: foldS hF v src) of the final phase on the round-N state v (dec_runG).
    * ql_upd, hBG, dec_runG.
  CIC dependence: none.
-/
import found.Sn3551
import found.Sn3550
import found.Sn3547
import found.Sn3497
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3552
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
open Found.Sn3550 (zG decProgG decG_layout)

/-- the invariant QL with the counter 10 survives a change of register 10 only. -/
theorem ql_upd (h h2' : List Bool -> List Bool) (src v0 : List Bool) (x0 x y : Nat -> List Bool) (j : Nat)
    (hq : QL 11 1 2 3 4 5 6 7 8 9 10 h h2' src v0 x0 j x) (hy : forall i, Nat.beq i 10 = false -> y i = x i) :
    QL 11 1 2 3 4 5 6 7 8 9 10 h h2' src v0 x0 j y :=
  match hq with
  | ⟨qS, qsrc, qTb, q1, q2, qT, qC, qTc, qU, qs, qo⟩ =>
    ⟨(hy 1 rfl).trans qS, (hy 7 rfl).trans qsrc, (hy 6 rfl).trans qTb, (hy 8 rfl).trans q1, (hy 9 rfl).trans q2,
      (hy 2 rfl).trans qT, (hy 3 rfl).trans qC, (hy 4 rfl).trans qTc, (hy 5 rfl).trans qU,
      fun d => (hy (d + 11) (Found.Pnp759.beq_false_of_lt 10 (d + 11)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self 10) (Nat.le_add_left 11 d)))).trans (qs d),
      fun i ho hk => (hy i hk).trans (qo i ho hk)⟩

/-- the step bound of the final phase and the output move. -/
def hBG (src : List Bool) (La Lb : Nat) (FF FO : List Ins) (mF LF mF2 : Nat) (w : List Bool) : Nat :=
  1 + 1 + (1 * (cB src.length La Lb FF FO mF LF mF2 + 2) + 1) + (3 * w.length + 1)

/-- **the decider program with the final phase runs from the input registers to its end.** -/
theorem dec_runG (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV)
    (PF : List Bool -> Prop) (FF : List Ins) (eF : PE) (hFs : List Bool -> List Bool) (cF : CompRMD PF FF eF hFs)
    (PO : List Bool -> Prop) (FO : List Ins) (eO : PE) (hO : List Bool -> List Bool) (cO : CompRMD PO FO eO hO)
    (mK mV m m2 mF mF2 N LF La Lb : Nat)
    (hPK : PK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true))
    (hPV : PV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true))
    (hmK : pe eK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true).length <= mK)
    (hmV : pe eV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true).length <= mV)
    (eK0 : hK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true) = v0F n Lq l M hh g k P0)
    (hm : pe e (LmF n Lq l M hh g k P0.length N + 1) <= m) (hm2 : pe e2 (LmF n Lq l M hh g k P0.length N + 1) <= m2)
    (hG : GoodF PF eF hFs mF LF (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) (srcF k f))
    (hPO : PO (false :: foldS hFs (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) (srcF k f)))
    (hmO : pe eO (false :: foldS hFs (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) (srcF k f)).length <= mF2)
    (hLa : (foldS hFs (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) (srcF k f)).length <= La)
    (hLb : (hO (false :: foldS hFs (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) (srcF k f))).length <= Lb) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= hB (srcF k f) N (v0F n Lq l M hh g k P0) mK mV FK FV +
        lB (srcF k f).length (LmF n Lq l M hh g k P0.length N) N m m2 F F2 +
        hBG (srcF k f) La Lb FF FO mF LF mF2 (hO (false :: foldS hFs (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) (srcF k f))) /\
      Runs (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) NN 0 (inpR (srcF k f)) (zG mK mV m m2 mF mF2 FK FV F F2 FF FO + 5) y /\
      y 16 = revApp (hO (false :: foldS hFs (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) (srcF k f))) [] :=
  match decG_layout mK mV m m2 mF mF2 FK FV F F2 FF FO with
  | ⟨f1, f2, f3, f4, s1, s2, sL, pC, pP, sF, fO⟩ =>
    match head3_run (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) 0 f1 f2 f3 f4 PK FK eK hK cK mK PV FV eV hV cV mV s1 s2
      (srcF k f) hPK hPV hmK hmV stepH6 h2 (v0F n Lq l M hh g k P0) N eK0 eV0 with
    | ⟨N1, y1, hN1, hR1, hq1, hk1⟩ =>
      match Found.Sn3551.loop_decOE n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO)
        (zL mK mV FK FV) m m2 (zO mK mV m m2 FK FV F F2) N sL hm hm2 y1 y1 hq1 hk1 with
      | ⟨N2, y2, hN2, hR2, hq2, hk2⟩ =>
        have rC := Found.Pnp2869.run1_popE _ _ 10 _ _ _ pC y2 hk2
        have rP := Found.Pnp2869.run1_push _ _ 10 false pP y2
        have hq4 := ql_upd stepH6 h2 (srcF k f) (v0F n Lq l M hh g k P0) y1 y2 (upd y2 10 (false :: y2 10)) N hq2
          (fun i hi => Found.Pnp20.upd_other y2 10 i _ hi)
        have hq4' := Found.Sn3547.ql_switch 11 1 2 3 4 5 6 7 8 9 10 stepH6 h2 hFs hO (srcF k f) (v0F n Lq l M hh g k P0) y1 N _ hq4
        have hx10 : upd y2 10 (false :: y2 10) 10 = [false] := by
          rw [Found.Pnp20.upd_same, hk2]
        match Found.Sn3547.one_phase PF FF eF hFs cF PO FO eO hO cO (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO)
          (zO mK mV m m2 FK FV F F2 + 2) mF mF2 (zG mK mV m m2 mF mF2 FK FV F F2 FF FO) LF La Lb sF (srcF k f)
          (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) y1 _ hq4' hx10 hG hPO hmO hLa hLb with
        | ⟨N4, y5, hN4, hR4, y51, hq5⟩ =>
          match Found.Pnp2343.mvall_run (decProgG mK mV m m2 mF mF2 FK FV F F2 FF FO) (zG mK mV m m2 mF mF2 FK FV F F2 FF FO)
            1 16 fO rfl _ [] y5 y51 (hq5.2.2.2.2.2.2.2.2.2.1 5) with
          | ⟨y, hR5, _, y16, _⟩ =>
            ⟨N1 + N2 + (1 + 1 + N4 + (3 * (hO (false :: foldS hFs (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)) (srcF k f))).length + 1)), y,
              Nat.add_le_add (Nat.add_le_add hN1 hN2) (Nat.add_le_add_right (Nat.add_le_add_left hN4 (1 + 1)) _),
              runs_seq _ _ _ _ _ _ _ _ _ (runs_seq _ _ _ _ _ _ _ _ _ hR1 hR2)
                (runs_seq _ _ _ _ _ _ _ _ _ (runs_seq _ _ _ _ _ _ _ _ _ (runs_seq _ _ _ _ _ _ _ _ _ rC rP) hR4) hR5), y16⟩

end Found.Sn3552

#print axioms Found.Sn3552.ql_upd
#print axioms Found.Sn3552.dec_runG

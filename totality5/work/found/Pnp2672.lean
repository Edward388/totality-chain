/-
  T330 piece 2672. found/Pnp2672 -- H67 path (i), piece K6d-13g: the well-formedness test of a witness string is
  computed.
  The verifier for the counter's question (Pnp2671) must test goodB on each block, that is, that every gate of the
  gate list read from w refers only to earlier wires and that the output wire exists. Reading a wire index i against
  the unary list 1^m gives exactly i < m (rdW_tr). The step stW runs the evaluator step of Pnp2623 and also keeps a
  flag that stays true while every gate index is below the current number of wires; after |w| steps the flag is
  wfcB |x| 0 (gl |w| code) (iter_stW). goodF (enc x w) returns this flag together with the output-wire test
  (goodF_val), it equals goodB when |x| = n + 1 (goodB_eq), and it is computed on every string (cf_goodF).
    * rdW_tr, wfc_sh, band_assoc, and_true', andL, andL_val, cf_andL, okB, cf_okB, stW, stW_val, iter_stW, stW_len,
      x0W, goodF, goodF_val, goodB_eq, cf_stW, cf_x0W, cf_itW, cf_goodF.
  CIC dependence: none.
-/
import found.Pnp2671
import found.Pnp1057
namespace Found.Pnp2672
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp238 (readUn unC)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp1013 (fET_le sET_le)
open Found.Pnp1049 (T)
open Found.Pnp2623 (gl restG nandB len_gl len_runN rest_le ru2_le cf_nandB)
open Found.Pnp2665 (wfcB goodB toV)

theorem rdW_tr : forall (m i : Nat), rdW (tr m) i = Nat.blt i m
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, i + 1 => rdW_tr m i

theorem wfc_sh : forall (C : List NG) (n k : Nat), wfcB (n + 1) k C = wfcB n (k + 1) C
  | [], _, _ => rfl
  | g :: C, n, k => by
    show (Nat.blt g.1 (n + 1 + k) && Nat.blt g.2 (n + 1 + k) && wfcB (n + 1) (k + 1) C) =
      (Nat.blt g.1 (n + (k + 1)) && Nat.blt g.2 (n + (k + 1)) && wfcB n (k + 1 + 1) C)
    rw [Nat.add_right_comm n 1 k, wfc_sh C n (k + 1)]
    rfl

theorem band_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by cases a <;> cases b <;> cases c <;> rfl
theorem and_true' (a : Bool) : (a && true) = a := by cases a <;> rfl

/-- The AND of the first bits of two lists, through two NAND gates. -/
def andL (a b : List Bool) : List Bool :=
  nandB (nandB ([rdW a 0] ++ [rdW b 0]) (unC 0 ++ unC 1)) (unC 0 ++ unC 0)

theorem andL_val (p q : Bool) (a b : List Bool) : andL (p :: a) (q :: b) = [p && q] := by
  cases p <;> cases q <;> rfl

theorem cf_andL (A B : List Bool -> List Bool) (cA : CompF T A) (cB : CompF T B) : CompF T (fun s => andL (A s) (B s)) := by
  have c1 := Found.Pnp935.cf_rdW T A (fun _ => tr 0) (fun _ => 0) cA (Found.Pnp271.cf_const T (tr 0)) (fun _ _ => rfl)
  have c2 := Found.Pnp935.cf_rdW T B (fun _ => tr 0) (fun _ => 0) cB (Found.Pnp271.cf_const T (tr 0)) (fun _ _ => rfl)
  have c12 := Found.Owf274.cf_app2 T _ _ c1 c2
  have n1 := cf_nandB _ _ c12 (Found.Pnp271.cf_const T (unC 0 ++ unC 1))
  exact cf_nandB _ _ n1 (Found.Pnp271.cf_const T (unC 0 ++ unC 0))

/-- Both indices of the next gate are below the number of wires. -/
def okB (vs c : List Bool) : List Bool :=
  andL [rdW (tr vs.length) (readUn c).1] [rdW (tr vs.length) (readUn (readUn c).2).1]

theorem cf_okB (V C : List Bool -> List Bool) (cV : CompF T V) (cC : CompF T C) : CompF T (fun s => okB (V s) (C s)) := by
  have cL : CompF T (fun s => tr (V s).length) := Found.Pnp1057.cf_len V cV
  have cI : CompF T (fun s => tr (readUn (C s)).1) := Found.Pnp1013.cf_fs C _ cC (Found.Pnp240.cf_ru1 T)
  have cJ : CompF T (fun s => tr (readUn (readUn (C s)).2).1) :=
    Found.Pnp1013.cf_fs (fun s => (readUn (C s)).2) _ (Found.Pnp1013.cf_fs C _ cC (Found.Pnp240.cf_ru2 T)) (Found.Pnp240.cf_ru1 T)
  exact cf_andL _ _ (Found.Pnp935.cf_rdW T _ _ (fun s => (readUn (C s)).1) cL cI (fun _ _ => rfl))
    (Found.Pnp935.cf_rdW T _ _ (fun s => (readUn (readUn (C s)).2).1) cL cJ (fun _ _ => rfl))

/-- One evaluator step that also keeps the well-formedness flag; state enc wires (enc flag code). -/
def stW (s : List Bool) : List Bool :=
  enc (fET s ++ nandB (fET s) (sET (sET s)))
    (enc (andL (fET (sET s)) (okB (fET s) (sET (sET s)))) (readUn (readUn (sET (sET s))).2).2)

theorem stW_val (vs c : List Bool) (b : Bool) :
    stW (enc vs (enc [b] c)) = enc (vs ++ nandB vs c)
      (enc [b && (Nat.blt (readUn c).1 vs.length && Nat.blt (readUn (readUn c).2).1 vs.length)] (readUn (readUn c).2).2) := by
  unfold stW
  rw [sET_enc, fET_enc, sET_enc, fET_enc]
  unfold okB
  rw [rdW_tr, rdW_tr, andL_val, andL_val]

theorem iter_stW : forall (k : Nat) (vs c : List Bool) (b : Bool),
    iterL stW k (enc vs (enc [b] c)) = enc (runN vs (gl k c)) (enc [b && wfcB vs.length 0 (gl k c)] (restG k c))
  | 0, vs, c, b => by
    show enc vs (enc [b] c) = enc vs (enc [b && true] c)
    rw [and_true']
  | k + 1, vs, c, b => by
    show iterL stW k (stW (enc vs (enc [b] c))) = _
    rw [stW_val, iter_stW k, Found.Pnp2621.len_app', show (nandB vs c).length = 1 from rfl, wfc_sh, band_assoc]
    rfl

theorem stW_len (k : Nat) (vs c : List Bool) (b : Bool) :
    (iterL stW k (enc vs (enc [b] c))).length ≤ (vs.length + k) + (vs.length + k) + 2 + (8 + c.length) := by
  rw [iter_stW, Found.Owf140.enc_len, Found.Owf140.enc_len, len_runN, len_gl]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.le_of_ble_eq_true rfl : 1 + 1 + 2 ≤ 8) (rest_le k c)) _

def x0W (z : List Bool) : List Bool := enc (fET z) (enc [true] (readUn (sET z)).2)

/-- **The well-formedness test of the witness gate list.** -/
def goodF (z : List Bool) : List Bool :=
  andL (fET (sET (iterL stW (sET z).length (x0W z))))
    [rdW (tr (fET (iterL stW (sET z).length (x0W z))).length) (readUn (sET z)).1]

theorem goodF_val (x w : List Bool) :
    goodF (enc x w) = [wfcB x.length 0 (gl w.length (readUn w).2) && Nat.blt (readUn w).1 (x.length + w.length)] := by
  unfold goodF x0W
  rw [sET_enc, fET_enc, iter_stW, sET_enc, fET_enc, fET_enc, len_runN, len_gl, rdW_tr, andL_val]
  show [(true && wfcB x.length 0 (gl w.length (readUn w).2)) && _] = _
  rfl

theorem goodB_eq (n : Nat) (w : List Bool) :
    goodB n w.length (toV w.length w) = (wfcB (n + 1) 0 (gl w.length (readUn w).2) && Nat.blt (readUn w).1 (n + 1 + w.length)) := by
  show (wfcB (n + 1) 0 (gl w.length (readUn w).2) && Nat.blt (readUn w).1 (n + 1 + (gl w.length (readUn w).2).length) &&
    Nat.ble (gl w.length (readUn w).2).length w.length) = _
  rw [len_gl, Found.Pnp2668.ble_t (Nat.le_refl _), and_true']

theorem cf_stW : CompF T stW := by
  have cS2 : CompF T (fun s => sET (sET s)) := Found.Pnp1013.cf_fs sET sET cf_sET cf_sET
  have cF2 : CompF T (fun s => fET (sET s)) := Found.Pnp1013.cf_fs sET fET cf_sET cf_fET
  have cW : CompF T (fun s => fET s ++ nandB (fET s) (sET (sET s))) :=
    Found.Owf274.cf_app2 T _ _ cf_fET (cf_nandB fET _ cf_fET cS2)
  have cR : CompF T (fun s => (readUn (readUn (sET (sET s))).2).2) :=
    Found.Pnp1013.cf_fs (fun s => (readUn (sET (sET s))).2) _ (Found.Pnp1013.cf_fs _ _ cS2 (Found.Pnp240.cf_ru2 T))
      (Found.Pnp240.cf_ru2 T)
  exact Found.Owf274.cf_cons2 T _ _ cW
    (Found.Owf274.cf_cons2 T _ _ (cf_andL _ _ cF2 (cf_okB fET _ cf_fET cS2)) cR)

theorem cf_x0W : CompF T x0W :=
  Found.Owf274.cf_cons2 T _ _ cf_fET
    (Found.Owf274.cf_cons2 T _ _ (Found.Pnp271.cf_const T [true]) (Found.Pnp1013.cf_fs sET _ cf_sET (Found.Pnp240.cf_ru2 T)))

theorem cf_itW : CompF T (fun z => iterL stW (sET z).length (x0W z)) :=
  Found.Owf229.cf_iterG T T stW x0W (fun z => tr (sET z).length) (fun z => (sET z).length) cf_stW cf_x0W
    (cf_comp T T sET (fun y => tr y.length) cf_sET (Found.Owf222.cf_len _) (fun _ _ => True.intro))
    (fun _ _ => rfl) (.add (.mul (.c 5) .x) (.c 10)) (fun z _ i hi => by
      refine ⟨True.intro, ?_⟩
      show (iterL stW i (enc (fET z) (enc [true] (readUn (sET z)).2))).length ≤ 5 * z.length + 10
      refine Nat.le_trans (stW_len i _ _ _) ?_
      have h1 : (fET z).length + i ≤ z.length + z.length :=
        Nat.add_le_add (fET_le z) (Nat.le_trans (Nat.le_of_lt hi) (sET_le z))
      have h2 : (readUn (sET z)).2.length ≤ z.length := Nat.le_trans (ru2_le _) (sET_le z)
      have e : 5 * z.length + 10 = (z.length + z.length) + (z.length + z.length) + 2 + (8 + z.length) := by lib_nat
      rw [e]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h1 h1) 2) (Nat.add_le_add_left h2 8))

/-- **The well-formedness test is computed on every string.** -/
theorem cf_goodF : CompF T goodF := by
  have cI := cf_itW
  have cA : CompF T (fun z => fET (sET (iterL stW (sET z).length (x0W z)))) :=
    Found.Pnp1013.cf_fs (fun z => iterL stW (sET z).length (x0W z)) (fun y => fET (sET y)) cI (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET)
  have cL : CompF T (fun z => tr (fET (iterL stW (sET z).length (x0W z))).length) :=
    Found.Pnp1057.cf_len _ (Found.Pnp1013.cf_fs (fun z => iterL stW (sET z).length (x0W z)) fET cI cf_fET)
  have cO : CompF T (fun z => tr (readUn (sET z)).1) := Found.Pnp1013.cf_fs sET _ cf_sET (Found.Pnp240.cf_ru1 T)
  exact cf_andL _ _ cA (Found.Pnp935.cf_rdW T _ _ (fun z => (readUn (sET z)).1) cL cO (fun _ _ => rfl))

end Found.Pnp2672

#print axioms Found.Pnp2672.rdW_tr
#print axioms Found.Pnp2672.wfc_sh
#print axioms Found.Pnp2672.band_assoc
#print axioms Found.Pnp2672.and_true'
#print axioms Found.Pnp2672.andL_val
#print axioms Found.Pnp2672.cf_andL
#print axioms Found.Pnp2672.cf_okB
#print axioms Found.Pnp2672.stW_val
#print axioms Found.Pnp2672.iter_stW
#print axioms Found.Pnp2672.stW_len
#print axioms Found.Pnp2672.goodF_val
#print axioms Found.Pnp2672.goodB_eq
#print axioms Found.Pnp2672.cf_stW
#print axioms Found.Pnp2672.cf_x0W
#print axioms Found.Pnp2672.cf_itW
#print axioms Found.Pnp2672.cf_goodF

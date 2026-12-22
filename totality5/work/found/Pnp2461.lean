/-
  T330 piece 2461. found/Pnp2461 -- the CNF value of the Sigma_3 instance as a scan (M8, BF of phi0 step 5).

  With the accumulator (clause bit, CNF bit) the scan of Pnp2460 evaluates the CNF at the occurrence assignment: at a
  literal the clause bit is or-ed with the literal value, where the kind of the variable (A, B or C block) is read from
  the binary tag bits (pickB: all zero, one, or more; pick_valB) and the value is bit j of the chosen block; at a
  clause end the CNF bit is and-ed with the clause bit. On the encoding of a well-formed CNF the result is cnfO of
  Pnp2455 (cnfQ_val), and the whole check is a polynomial-time Boolean (bf_cnfQ).
    * cc, hb, hb_cons, asg_hb, bf_hb, bf_cond, gZ, allF, allFn, itZ, allF_val, bf_allF, pickB, pick_valB, uLc, uCc,
      uL_val, uC_val, cl_val, cnf_val, cnfQ, cnfQ_val, bf_cnfQ.
  CIC dependence: none.
-/
import found.Pnp2460

namespace Found.Pnp2461

set_option autoImplicit false

open LibAccCoEdCnf (Lit)
open LibAccBinCnf (encLitB encClB encCnfB)
open LibAccSig3Bin (hdr encSig3 WF WFc)
open LibAccHadAgree (binT len_binT)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_id)
open Found.Owf274 (cf_app2 cf_cons2)
open Found.Owf275 (cf_dp2 cf_tk2)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp271 (cf_const)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp1010 (BF cf_sel bf_beq bf_ble bf_and bf_or bf_not)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2445 (cf_tkK cf_dpK cf_leadOf cf_succ)
open Found.Pnp2457 (stT iterT_val cf_loopT tk_le)
open Found.Pnp2453 (valB bv valB_binT)
open Found.Pnp2455 (pick litV pv3 clO cnfO)
open Found.Pnp191 (asg)
open Found.Pnp2460 (scanA scan_val cf_scanA fCl fCnf UL UC tkA)

def T : List Bool -> Prop := fun _ => True

theorem cc (f g : List Bool -> List Bool) (hf : CompF T f) (hg : CompF T g) : CompF T (fun z => g (f z)) :=
  cf_comp _ (fun _ => True) f g hf hg (fun _ _ => True.intro)

/-- The first bit, false on the empty list. -/
def hb (l : List Bool) : Bool := Nat.ble 1 (lead (tk 1 l))

theorem hb_cons : forall (b : Bool) (r : List Bool), hb (b :: r) = b
  | false, _ => rfl
  | true, r => by
    show Nat.ble 1 (lead (true :: tk 0 r)) = true
    rw [Found.Pnp241.tk0]
    rfl

theorem hb_asg0 : forall l : List Bool, hb l = asg l 0
  | [] => rfl
  | b :: r => hb_cons b r

theorem asg_hb (X : List Bool) (j : Nat) : hb (dp j X) = asg X j := by
  rw [hb_asg0, Found.Pnp2437.asg_dp]
  rfl

theorem bf_hb : BF T hb :=
  bf_ble T (fun _ => 1) (fun l => lead (tk 1 l)) (cf_const T (tr 1)) (cf_leadOf _ (cf_tkK 1 _ (cf_id T)))

theorem bc (b : List Bool -> Bool) (f : List Bool -> List Bool) (hf : CompF T f) (hb' : BF T b) :
    BF T (fun z => b (f z)) := cc f (fun l => [b l]) hf hb'

theorem cond_eq : forall a b c : Bool, cond a b c = (a && b || !a && c)
  | true, true, _ => rfl
  | true, false, _ => rfl
  | false, _, true => rfl
  | false, _, false => rfl

theorem bf_cond (x a b : List Bool -> Bool) (cx : BF T x) (ca : BF T a) (cb : BF T b) :
    BF T (fun z => cond (x z) (a z) (b z)) :=
  cf_ext T _ _ (bf_or T _ _ (bf_and T _ _ cx ca) (bf_and T _ _ (bf_not T _ cx) cb))
    (fun z _ => by
      show [cond (x z) (a z) (b z)] = [x z && a z || !x z && b z]
      rw [cond_eq])

/-- Drop a leading false; stop at a true. -/
def gZ (c : List Bool) : List Bool := selE (dp 1 c) c (lead (tk 1 c)) 0

def allF : List Bool -> Bool
  | [] => true
  | false :: t => allF t
  | true :: _ => false

def allFn (z : List Bool) : Bool := Nat.beq (fET (wR (iterL (stT gZ) z.length (enc z (enc z []))))).length 0

theorem gZ_nil : gZ [] = [] := sel_le _ _ (lead (tk 1 ([] : List Bool))) 0 (Nat.le_refl 0)

theorem gZ_f (t : List Bool) : gZ (false :: t) = t := by
  unfold gZ
  rw [sel_le _ _ (lead (tk 1 (false :: t))) 0 (Found.Pnp2459.lz t)]
  exact Found.Pnp2437.dp0 t

theorem gZ_t (t : List Bool) : gZ (true :: t) = true :: t := by
  unfold gZ
  rw [sel_gt _ _ (lead (tk 1 (true :: t))) 0 (Found.Pnp2459.lp t)]

theorem itZ : forall (z : List Bool) (n : Nat), z.length <= n -> Nat.beq (iterL gZ n z).length 0 = allF z
  | [], n, _ => by
    rw [Found.Pnp261.iter_fix gZ [] gZ_nil n]
    rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | false :: t, m + 1, h => by
    show Nat.beq (iterL gZ m (gZ (false :: t))).length 0 = allF t
    rw [gZ_f]
    exact itZ t m (Nat.le_of_succ_le_succ h)
  | true :: t, m + 1, _ => by
    rw [Found.Pnp261.iter_fix gZ (true :: t) (gZ_t t) (m + 1)]
    rfl

theorem gZ_le (c : List Bool) : (gZ c).length <= c.length := by
  cases Found.Pnp261.selk (dp 1 c) c (lead (tk 1 c)) 0 with
  | inl h => unfold gZ; rw [h]; exact Found.Pnp246.dp_len 1 c
  | inr h => unfold gZ; rw [h]; exact Nat.le_refl _

theorem itZ_le : forall (n : Nat) (c : List Bool), (iterL gZ n c).length <= c.length
  | 0, _ => Nat.le_refl _
  | n + 1, c => Nat.le_trans (itZ_le n (gZ c)) (gZ_le c)

theorem allF_val (z : List Bool) : allFn z = allF z := by
  unfold allFn
  rw [iterT_val gZ z z.length z (fun k _ => itZ_le (k + 1) z), wR_enc, fET_enc]
  exact itZ z z.length (Nat.le_refl _)

theorem bf_allF : BF T allF := by
  have cg : CompF T gZ := cf_sel T _ _ _ _ (cf_dpK 1 _ (cf_id T)) (cf_id T) (cf_leadOf _ (cf_tkK 1 _ (cf_id T)))
    (cf_const T (tr 0))
  have cR := cf_loopT gZ cg T (fun z => z) (fun z => z) (fun z => tr z.length) (fun z => z.length) (cf_id T) (cf_id T)
    (Found.Owf222.cf_len T) (fun _ _ => rfl) (.x) (fun z _ => Nat.le_refl _) (fun z _ => Nat.le_refl _)
  have cL : CompF T (fun z => tr (fET (wR (iterL (stT gZ) z.length (enc z (enc z []))))).length) :=
    cf_lenOf T _ (cc (fun z => wR (iterL (stT gZ) z.length (enc z (enc z [])))) fET
      (cc (fun z => iterL (stT gZ) z.length (enc z (enc z []))) wR cR cf_wR) cf_fET)
  have b1 : BF T allFn := bf_beq T _ (fun _ => 0) cL (cf_const T (tr 0))
  exact cf_ext T _ _ b1 (fun z _ => by rw [allF_val])

/-- The variable kind from the binary tag bits: 0 if all zero, 1 if the value is one, 2 otherwise. -/
def pickB (t : List Bool) (a b c : Bool) : Bool := cond (allF t) a (cond (hb t && allF (dp 1 t)) b c)

theorem allF_zero : forall t : List Bool, allF t = true -> valB t = 0
  | [], _ => rfl
  | false :: t, h => by
    show 2 * valB t + 0 = 0
    rw [allF_zero t h]
  | true :: _, h => Bool.noConfusion h

theorem allF_pos : forall t : List Bool, allF t = false -> Exists fun w => valB t = w + 1
  | [], h => Bool.noConfusion h
  | false :: t, h => by
    have ⟨w, hw⟩ := allF_pos t h
    refine ⟨2 * w + 1, ?_⟩
    show 2 * valB t + 0 = _
    rw [hw]
    lib_nat
  | true :: t, _ => ⟨2 * valB t, rfl⟩

theorem pick_big (w : Nat) (a b c : Bool) : pick (w + 2) a b c = c := rfl

theorem pick_valB (a b c : Bool) : forall t : List Bool, pickB t a b c = pick (valB t) a b c
  | [] => rfl
  | false :: t => by
    unfold pickB
    show cond (allF t) a (cond (false && allF (dp 1 (false :: t))) b c) = pick (2 * valB t + 0) a b c
    cases h : allF t with
    | true =>
      rw [allF_zero t h]
      rfl
    | false =>
      have ⟨w, hw⟩ := allF_pos t h
      rw [hw, show 2 * (w + 1) + 0 = 2 * w + 2 by lib_nat]
      rfl
  | true :: t => by
    unfold pickB
    rw [hb_cons]
    show cond (allF (dp 1 (true :: t))) b c = pick (2 * valB t + 1) a b c
    rw [show dp 1 (true :: t) = t from Found.Pnp2437.dp0 t]
    cases h : allF t with
    | true =>
      rw [allF_zero t h]
      rfl
    | false =>
      have ⟨w, hw⟩ := allF_pos t h
      rw [hw, show 2 * (w + 1) + 1 = (2 * w + 1) + 2 by lib_nat]
      rfl

theorem bf_pickB (t : List Bool -> List Bool) (a b c : List Bool -> Bool) (ct : CompF T t) (ca : BF T a) (cb : BF T b)
    (ccc : BF T c) : BF T (fun z => pickB (t z) (a z) (b z) (c z)) :=
  bf_cond _ _ _ (bc allF t ct bf_allF)
    (ca) (bf_cond _ _ _ (bf_and T _ _ (bc hb t ct bf_hb) (bc allF (fun z => dp 1 (t z)) (cf_dpK 1 _ ct) bf_allF)) cb ccc)

/-! The update maps. Literal input: enc a (enc 1^j (enc lit ctx)), ctx = enc 1^W (enc A (enc B (enc C []))). -/

def pa (z : List Bool) : List Bool := fET z
def pjL (z : List Bool) : List Bool := fET (wR z)
def plit (z : List Bool) : List Bool := fET (wR (wR z))
def pcx (z : List Bool) : List Bool := wR (wR (wR z))
def pWl (z : List Bool) : List Bool := fET (pcx z)
def pA (z : List Bool) : List Bool := fET (wR (pcx z))
def pB (z : List Bool) : List Bool := fET (wR (wR (pcx z)))
def pC (z : List Bool) : List Bool := fET (wR (wR (wR (pcx z))))

def vv (z : List Bool) : Bool :=
  pickB (tk (pWl z).length (dp 1 (plit z))) (hb (dp (pjL z).length (pA z))) (hb (dp (pjL z).length (pB z)))
    (hb (dp (pjL z).length (pC z)))

def uLc (z : List Bool) : List Bool :=
  tk (pa z).length ([hb (pa z) || cond (hb (plit z)) (vv z) (!vv z)] ++ [hb (dp 1 (pa z))])

def uCc (z : List Bool) : List Bool := tk (fET z).length ([false] ++ [hb (dp 1 (fET z)) && hb (fET z)])

def ctxOf (W : Nat) (A B C : List Bool) : List Bool := enc (tr W) (enc A (enc B (enc C [])))

theorem tk_binT (W t : Nat) (s : List Bool) : tk W (binT W t ++ s) = binT W t := by
  have e := tkA (binT W t) s
  rw [len_binT] at e
  exact e

theorem uL_val (W : Nat) (A B C : List Bool) (cb ab : Bool) (j : Nat) (l : Lit) (hl : l.2.1 < 2 ^ W) :
    uLc (enc [cb, ab] (enc (tr j) (enc (encLitB W l) (ctxOf W A B C)))) = [cb || litV l (pv3 A B C j l), ab] := by
  have e1 : pa (enc [cb, ab] (enc (tr j) (enc (encLitB W l) (ctxOf W A B C)))) = [cb, ab] := fET_enc _ _
  have e2 : pjL (enc [cb, ab] (enc (tr j) (enc (encLitB W l) (ctxOf W A B C)))) = tr j := by
    unfold pjL; rw [wR_enc, fET_enc]
  have e3 : plit (enc [cb, ab] (enc (tr j) (enc (encLitB W l) (ctxOf W A B C)))) = encLitB W l := by
    unfold plit; rw [wR_enc, wR_enc, fET_enc]
  have e4 : pcx (enc [cb, ab] (enc (tr j) (enc (encLitB W l) (ctxOf W A B C)))) = ctxOf W A B C := by
    unfold pcx; rw [wR_enc, wR_enc, wR_enc]
  have e5 : pWl (enc [cb, ab] (enc (tr j) (enc (encLitB W l) (ctxOf W A B C)))) = tr W := by
    unfold pWl; rw [e4]; exact fET_enc _ _
  have e6 : pA (enc [cb, ab] (enc (tr j) (enc (encLitB W l) (ctxOf W A B C)))) = A := by
    unfold pA; rw [e4]; unfold ctxOf; rw [wR_enc, fET_enc]
  have e7 : pB (enc [cb, ab] (enc (tr j) (enc (encLitB W l) (ctxOf W A B C)))) = B := by
    unfold pB; rw [e4]; unfold ctxOf; rw [wR_enc, wR_enc, fET_enc]
  have e8 : pC (enc [cb, ab] (enc (tr j) (enc (encLitB W l) (ctxOf W A B C)))) = C := by
    unfold pC; rw [e4]; unfold ctxOf; rw [wR_enc, wR_enc, wR_enc, fET_enc]
  unfold uLc vv
  rw [e1, e2, e3, e5, e6, e7, e8, Found.Owf147.tr_len, Found.Owf147.tr_len, hb_cons, asg_hb, asg_hb, asg_hb]
  have eh : hb (encLitB W l) = l.1 := hb_cons _ _
  have et : tk W (dp 1 (encLitB W l)) = binT W l.2.1 := by
    show tk W (dp 0 (LibAccHadAgree.binT W l.2.1 ++ LibAccHadAgree.binT W l.2.2)) = _
    rw [Found.Pnp2437.dp0, tk_binT]
  rw [eh, et, pick_valB, valB_binT W l.2.1 hl]
  have ed : hb (dp 1 [cb, ab]) = ab := hb_cons ab []
  rw [ed]
  rfl

theorem uC_val (W : Nat) (A B C : List Bool) (cb ab : Bool) (j : Nat) :
    uCc (enc [cb, ab] (enc (tr j) (ctxOf W A B C))) = [false, ab && cb] := by
  unfold uCc
  rw [fET_enc, hb_cons]
  have ed : hb (dp 1 [cb, ab]) = ab := hb_cons ab []
  rw [ed]
  rfl

theorem or_assoc' : forall a b c : Bool, ((a || b) || c) = (a || (b || c))
  | true, _, _ => rfl
  | false, _, _ => rfl

theorem and_assoc' : forall a b c : Bool, ((a && b) && c) = (a && (b && c))
  | true, _, _ => rfl
  | false, _, _ => rfl

theorem cl_val (W : Nat) (A B C : List Bool) : forall (c : List Lit) (k : Nat) (cb ab : Bool), WFc W c ->
    fCl uLc uCc W (ctxOf W A B C) c (k, [cb, ab]) = (k + c.length, [false, ab && (cb || clO A B C c k)])
  | [], k, cb, ab, _ => by
    show (k, uCc (enc [cb, ab] (enc (tr k) (ctxOf W A B C)))) = _
    rw [uC_val]
    cases cb <;> rfl
  | l :: c, k, cb, ab, h => by
    show fCl uLc uCc W (ctxOf W A B C) c (k + 1, uLc (enc [cb, ab] (enc (tr k) (enc (encLitB W l) (ctxOf W A B C))))) = _
    rw [uL_val W A B C cb ab k l (Found.Pnp2453.wfc_head W l c h).1,
      cl_val W A B C c (k + 1) _ ab (Found.Pnp2453.wfc_tail W l c h)]
    show (k + 1 + c.length, [false, ab && ((cb || litV l (pv3 A B C k l)) || clO A B C c (k + 1))]) =
      (k + (c.length + 1), [false, ab && (cb || (litV l (pv3 A B C k l) || clO A B C c (k + 1)))])
    rw [or_assoc', show k + 1 + c.length = k + (c.length + 1) by lib_nat]

theorem cnf_val (W : Nat) (A B C : List Bool) : forall (f : List (List Lit)) (k : Nat) (ab : Bool), WF W f ->
    (fCnf uLc uCc W (ctxOf W A B C) f (k, [false, ab])).2 = [false, ab && cnfO A B C f k]
  | [], _, ab, _ => by
    cases ab <;> rfl
  | c :: f, k, ab, h => by
    show (fCnf uLc uCc W (ctxOf W A B C) f (fCl uLc uCc W (ctxOf W A B C) c (k, [false, ab]))).2 = _
    rw [cl_val W A B C c k false ab (fun l hl => h c (Or.inl rfl) l hl),
      cnf_val W A B C f (k + c.length) _ (fun c' hc => h c' (Or.inr hc))]
    show [false, (ab && clO A B C c k) && cnfO A B C f (k + c.length)] = [false, ab && (clO A B C c k && cnfO A B C f (k + c.length))]
    rw [and_assoc']

/-! The check on a phi0 input enc y (enc A (enc B C)). -/

def qy (z : List Bool) : List Bool := fET z
def qA (z : List Bool) : List Bool := fET (wR z)
def qB (z : List Bool) : List Bool := fET (wR (wR z))
def qC (z : List Bool) : List Bool := wR (wR (wR z))

def scanIn (z : List Bool) : List Bool :=
  enc (dp (lead (qy z) + 1) (qy z)) (enc [false, true] (enc (tr (lead (qy z)))
    (enc (ctxOf (lead (qy z)) (qA z) (qB z) (qC z)) [])))

def cnfQ (z : List Bool) : Bool := hb (dp 1 (scanA uLc uCc (scanIn z)))

theorem len_uL (x : List Bool) : (uLc x).length <= (fET x).length := tk_le _ _
theorem len_uC (x : List Bool) : (uCc x).length <= (fET x).length := tk_le _ _

theorem cnfQ_val (W : Nat) (f : List (List Lit)) (A B C : List Bool) (h : WF W f) :
    cnfQ (enc (encSig3 W f) (enc A (enc B C))) = cnfO A B C f 0 := by
  have e1 : qy (enc (encSig3 W f) (enc A (enc B C))) = hdr W ++ encCnfB W f := fET_enc _ _
  have e2 : qA (enc (encSig3 W f) (enc A (enc B C))) = A := by unfold qA; rw [wR_enc, fET_enc]
  have e3 : qB (enc (encSig3 W f) (enc A (enc B C))) = B := by unfold qB; rw [wR_enc, wR_enc, fET_enc]
  have e4 : qC (enc (encSig3 W f) (enc A (enc B C))) = C := by unfold qC; rw [wR_enc, wR_enc, wR_enc]
  unfold cnfQ scanIn
  rw [e1, e2, e3, e4, Found.Pnp2458.lead_hdr, Found.Pnp2458.dp_hdr,
    scan_val uLc uCc len_uL len_uC W f [false, true] (ctxOf W A B C), cnf_val W A B C f 0 true h]
  exact hb_cons _ []

theorem cf_uLc : CompF T uLc := by
  have w2 : CompF T (fun z => wR (wR z)) := cc wR wR cf_wR cf_wR
  have w3 : CompF T (fun z => wR (wR (wR z))) := cc (fun z => wR (wR z)) wR w2 cf_wR
  have w4 : CompF T (fun z => wR (pcx z)) := cc pcx wR w3 cf_wR
  have w5 : CompF T (fun z => wR (wR (pcx z))) := cc (fun z => wR (pcx z)) wR w4 cf_wR
  have w6 : CompF T (fun z => wR (wR (wR (pcx z)))) := cc (fun z => wR (wR (pcx z))) wR w5 cf_wR
  have cpa : CompF T pa := cf_fET
  have cjL : CompF T pjL := cc wR fET cf_wR cf_fET
  have clit : CompF T plit := cc (fun z => wR (wR z)) fET w2 cf_fET
  have ccx : CompF T pcx := w3
  have cW : CompF T pWl := cc pcx fET ccx cf_fET
  have cA : CompF T pA := cc (fun z => wR (pcx z)) fET w4 cf_fET
  have cB : CompF T pB := cc (fun z => wR (wR (pcx z))) fET w5 cf_fET
  have cC : CompF T pC := cc (fun z => wR (wR (wR (pcx z)))) fET w6 cf_fET
  have cJn : CompF T (fun z => tr (pjL z).length) := cf_lenOf T _ cjL
  have dX : forall X : List Bool -> List Bool, CompF T X -> BF T (fun z => hb (dp (pjL z).length (X z))) :=
    fun X cX => bc hb _ (cf_dp2 T _ _ cJn cX (fun z => (pjL z).length) (fun _ _ => rfl)) bf_hb
  have cTg : CompF T (fun z => tk (pWl z).length (dp 1 (plit z))) :=
    cf_tk2 T _ _ (cf_lenOf T _ cW) (cf_dpK 1 _ clit) (fun z => (pWl z).length) (fun _ _ => rfl)
  have bv' : BF T vv := bf_pickB _ _ _ _ cTg (dX pA cA) (dX pB cB) (dX pC cC)
  have bN : BF T (fun z => hb (pa z) || cond (hb (plit z)) (vv z) (!vv z)) :=
    bf_or T _ _ (bc hb pa cpa bf_hb) (bf_cond _ _ _ (bc hb plit clit bf_hb) bv' (bf_not T _ bv'))
  have bD : BF T (fun z => hb (dp 1 (pa z))) := bc hb _ (cf_dpK 1 _ cpa) bf_hb
  exact cf_tk2 T _ _ (cf_lenOf T _ cpa) (cf_app2 T _ _ bN bD) (fun z => (pa z).length) (fun _ _ => rfl)

theorem cf_uCc : CompF T uCc := by
  have bD : BF T (fun z => hb (dp 1 (fET z)) && hb (fET z)) :=
    bf_and T _ _ (bc hb _ (cf_dpK 1 _ cf_fET) bf_hb) (bc hb _ cf_fET bf_hb)
  exact cf_tk2 T _ _ (cf_lenOf T _ cf_fET) (cf_app2 T _ _ (Found.Pnp266.cf_false T) bD) (fun z => (fET z).length)
    (fun _ _ => rfl)

/-- **The CNF check is a polynomial-time Boolean.** -/
theorem bf_cnfQ : BF T cnfQ := by
  have w2 : CompF T (fun z => wR (wR z)) := cc wR wR cf_wR cf_wR
  have cy : CompF T qy := cf_fET
  have cA : CompF T qA := cc wR fET cf_wR cf_fET
  have cB : CompF T qB := cc (fun z => wR (wR z)) fET w2 cf_fET
  have cC : CompF T qC := cc (fun z => wR (wR z)) wR w2 cf_wR
  have cL : CompF T (fun z => tr (lead (qy z))) := cf_leadOf _ cy
  have cBody : CompF T (fun z => dp (lead (qy z) + 1) (qy z)) :=
    cf_dp2 T _ _ (cf_succ _ cL) cy (fun z => lead (qy z) + 1) (fun _ _ => rfl)
  have cCtx : CompF T (fun z => ctxOf (lead (qy z)) (qA z) (qB z) (qC z)) :=
    cf_cons2 T _ _ cL (cf_cons2 T _ _ cA (cf_cons2 T _ _ cB (cf_cons2 T _ _ cC (Found.Owf222.cf_nil T))))
  have cIn : CompF T scanIn :=
    cf_cons2 T _ _ cBody (cf_cons2 T _ _ (cf_const T [false, true]) (cf_cons2 T _ _ cL
      (cf_cons2 T _ _ cCtx (Found.Owf222.cf_nil T))))
  have cS : CompF T (fun z => scanA uLc uCc (scanIn z)) := cc scanIn (scanA uLc uCc) cIn (cf_scanA uLc uCc cf_uLc cf_uCc len_uL len_uC)
  exact bc hb _ (cf_dpK 1 _ cS) bf_hb

end Found.Pnp2461

#print axioms Found.Pnp2461.cc
#print axioms Found.Pnp2461.hb_cons
#print axioms Found.Pnp2461.hb_asg0
#print axioms Found.Pnp2461.asg_hb
#print axioms Found.Pnp2461.bf_hb
#print axioms Found.Pnp2461.bc
#print axioms Found.Pnp2461.cond_eq
#print axioms Found.Pnp2461.bf_cond
#print axioms Found.Pnp2461.gZ_nil
#print axioms Found.Pnp2461.gZ_f
#print axioms Found.Pnp2461.gZ_t
#print axioms Found.Pnp2461.itZ
#print axioms Found.Pnp2461.gZ_le
#print axioms Found.Pnp2461.itZ_le
#print axioms Found.Pnp2461.allF_val
#print axioms Found.Pnp2461.bf_allF
#print axioms Found.Pnp2461.allF_zero
#print axioms Found.Pnp2461.allF_pos
#print axioms Found.Pnp2461.pick_big
#print axioms Found.Pnp2461.pick_valB
#print axioms Found.Pnp2461.bf_pickB
#print axioms Found.Pnp2461.tk_binT
#print axioms Found.Pnp2461.uL_val
#print axioms Found.Pnp2461.uC_val
#print axioms Found.Pnp2461.or_assoc'
#print axioms Found.Pnp2461.and_assoc'
#print axioms Found.Pnp2461.cl_val
#print axioms Found.Pnp2461.cnf_val
#print axioms Found.Pnp2461.len_uL
#print axioms Found.Pnp2461.len_uC
#print axioms Found.Pnp2461.cnfQ_val
#print axioms Found.Pnp2461.cf_uLc
#print axioms Found.Pnp2461.cf_uCc
#print axioms Found.Pnp2461.bf_cnfQ

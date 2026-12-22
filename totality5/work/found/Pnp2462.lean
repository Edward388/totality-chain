/-
  T330 piece 2462. found/Pnp2462 -- the consistency checks of the Sigma_3 instance as nested scans (M8, BF of phi0
  step 6).

  consK k X O says that two occurrences of the same variable of kind k get the same bit of X. The outer scan visits
  every literal occurrence j; its update runs an inner scan over the whole body with the outer literal, its kind k and
  the bit X_j in the context, which and-s over all inner occurrences j' the test "not the same variable, or X_j' =
  X_j". The kind is read from the binary tag bits (kind_pick) and "same variable" is equality of the tag and index bits
  (eq_bits, valid because both numbers are below 2^W). On the encoding of a well-formed CNF the check equals consK k X
  (joinL f) (consQ_val), and it is a polynomial-time Boolean (bf_consQ).
    * nbeq_refl, nbeq_eq, kind_pick, dp_binT, eq_bits, beqB_cond, ctx2L, ctx1L, uL2, idC, inner, uL1, uL2_val, idC_val,
      uL1_val, cAll_app, consL_app, cl2, cnf2, cl1, cnf1, consQ, consQ_val, bf_consQ.
  CIC dependence: none.
-/
import found.Pnp2461

namespace Found.Pnp2462

set_option autoImplicit false

open LibAccCoEdCnf (Lit joinL)
open LibAccBinCnf (encLitB encClB encCnfB)
open LibAccSig3Bin (hdr encSig3 WF WFc)
open LibAccHadAgree (binT len_binT)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Owf219 (CompF cf_comp cf_ext cf_id)
open Found.Owf274 (cf_app2 cf_cons2)
open Found.Owf275 (cf_dp2 cf_tk2)
open Found.Pnp271 (cf_const)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp1010 (BF bf_beq bf_and bf_or bf_not bf_eqL)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp2445 (cf_tkK cf_dpK cf_leadOf cf_succ)
open Found.Pnp2457 (tk_le tk_big)
open Found.Pnp2453 (valB valB_binT)
open Found.Pnp2455 (pick kind qv beqB cAll consL consK)
open Found.Pnp191 (asg)
open Found.Pnp2460 (scanA scan_val cf_scanA fCl fCnf tkA)
open Found.Pnp2461 (T cc hb hb_cons asg_hb bf_hb bc bf_cond pickB pick_valB bf_pickB pa pjL plit pcx pWl pA pB pC
  tk_binT and_assoc' qy qA qB qC)

theorem nbeq_refl : forall a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => nbeq_refl a

theorem nbeq_eq : forall a b : Nat, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (nbeq_eq a b h)

theorem kind_pick (k : Nat) : forall n : Nat, Nat.beq (kind n) k = pick n (Nat.beq 0 k) (Nat.beq 1 k) (Nat.beq 2 k)
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem dp_binT (W t : Nat) (s : List Bool) : dp W (binT W t ++ s) = s := by
  have e := Found.Pnp2458.dpA (binT W t) s
  rw [len_binT] at e
  exact e

theorem binT_inj (W t t' : Nat) (ht : t < 2 ^ W) (ht' : t' < 2 ^ W) (h : binT W t = binT W t') : t = t' := by
  rw [<- valB_binT W t ht, <- valB_binT W t' ht', h]

theorem eq_bits (W t i t' i' : Nat) (ht : t < 2 ^ W) (hi : i < 2 ^ W) (ht' : t' < 2 ^ W) (hi' : i' < 2 ^ W) :
    Found.Pnp17.eqL (binT W t ++ binT W i) (binT W t' ++ binT W i') = (Nat.beq t t' && Nat.beq i i') := by
  cases h : (Nat.beq t t' && Nat.beq i i') with
  | true =>
    have ⟨h1, h2⟩ := Found.Pnp2455.band_true _ _ h
    rw [nbeq_eq t t' h1, nbeq_eq i i' h2]
    exact Found.Pnp17.eqL_refl _
  | false =>
    cases h2 : Found.Pnp17.eqL (binT W t ++ binT W i) (binT W t' ++ binT W i') with
    | false => rfl
    | true =>
      have E := Found.Pnp17.eqL_eq _ _ h2
      have Et : binT W t = binT W t' := by
        have q := congrArg (tk W) E
        rw [tk_binT, tk_binT] at q
        exact q
      have Ei : binT W i = binT W i' := by
        have q := congrArg (dp W) E
        rw [dp_binT, dp_binT] at q
        exact q
      rw [<- binT_inj W t t' ht ht' Et, <- binT_inj W i i' hi hi' Ei, nbeq_refl, nbeq_refl] at h
      exact Bool.noConfusion h

theorem beqB_cond : forall a b : Bool, beqB a b = cond a b (!b)
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

/-! Contexts. Inner: enc 1^W (enc X (enc V (enc [w] (enc 1^k [])))); outer: enc 1^W (enc X (enc 1^k (enc body []))). -/

def ctx2L (Wl X V : List Bool) (w : Bool) (kl : List Bool) : List Bool := enc Wl (enc X (enc V (enc [w] (enc kl []))))
def ctx1L (Wl X kl B : List Bool) : List Bool := enc Wl (enc X (enc kl (enc B [])))

def f4 (z : List Bool) : List Bool := fET (wR (wR (wR (wR (pcx z)))))

def kd (z : List Bool) : Bool :=
  pickB (tk (pWl z).length (dp 1 (pB z))) (Nat.beq 0 (f4 z).length) (Nat.beq 1 (f4 z).length) (Nat.beq 2 (f4 z).length)

def uL2 (z : List Bool) : List Bool :=
  tk (pa z).length [hb (pa z) && (!(kd z && Found.Pnp17.eqL (dp 1 (pB z)) (dp 1 (plit z))) ||
    beqB (hb (dp (pjL z).length (pA z))) (hb (pC z)))]

def idC (z : List Bool) : List Bool := tk (fET z).length (fET z)

def inner (z : List Bool) : List Bool :=
  enc (pC z) (enc [true] (enc (pWl z) (enc (ctx2L (pWl z) (pA z) (plit z) (hb (dp (pjL z).length (pA z))) (pB z)) [])))

def uL1 (z : List Bool) : List Bool := tk (pa z).length [hb (pa z) && hb (scanA uL2 idC (inner z))]

theorem len_uL2 (x : List Bool) : (uL2 x).length <= (fET x).length := tk_le _ _
theorem len_idC (x : List Bool) : (idC x).length <= (fET x).length := tk_le _ _
theorem len_uL1 (x : List Bool) : (uL1 x).length <= (fET x).length := tk_le _ _

/-- The projections of a literal input enc a (enc 1^j (enc lit (enc F0 (enc F1 (enc F2 (enc F3 (enc F4 []))))))). -/
theorem proj (a : List Bool) (j : Nat) (lit F0 F1 F2 F3 F4 : List Bool) :
    pa (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 (enc F4 [])))))))) = a /\
    pjL (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 (enc F4 [])))))))) = tr j /\
    plit (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 (enc F4 [])))))))) = lit /\
    pWl (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 (enc F4 [])))))))) = F0 /\
    pA (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 (enc F4 [])))))))) = F1 /\
    pB (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 (enc F4 [])))))))) = F2 /\
    pC (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 (enc F4 [])))))))) = F3 /\
    f4 (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 (enc F4 [])))))))) = F4 := by
  have ex : pcx (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 (enc F4 [])))))))) =
      enc F0 (enc F1 (enc F2 (enc F3 (enc F4 [])))) := by
    unfold pcx; rw [wR_enc, wR_enc, wR_enc]
  refine ⟨fET_enc _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pjL; rw [wR_enc, fET_enc]
  · unfold plit; rw [wR_enc, wR_enc, fET_enc]
  · unfold pWl; rw [ex, fET_enc]
  · unfold pA; rw [ex, wR_enc, fET_enc]
  · unfold pB; rw [ex, wR_enc, wR_enc, fET_enc]
  · unfold pC; rw [ex, wR_enc, wR_enc, wR_enc, fET_enc]
  · unfold f4; rw [ex, wR_enc, wR_enc, wR_enc, wR_enc, fET_enc]

theorem proj4 (a : List Bool) (j : Nat) (lit F0 F1 F2 F3 : List Bool) :
    pa (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 []))))))) = a /\
    pjL (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 []))))))) = tr j /\
    plit (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 []))))))) = lit /\
    pWl (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 []))))))) = F0 /\
    pA (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 []))))))) = F1 /\
    pB (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 []))))))) = F2 /\
    pC (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 []))))))) = F3 := by
  have ex : pcx (enc a (enc (tr j) (enc lit (enc F0 (enc F1 (enc F2 (enc F3 []))))))) =
      enc F0 (enc F1 (enc F2 (enc F3 []))) := by
    unfold pcx; rw [wR_enc, wR_enc, wR_enc]
  refine ⟨fET_enc _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pjL; rw [wR_enc, fET_enc]
  · unfold plit; rw [wR_enc, wR_enc, fET_enc]
  · unfold pWl; rw [ex, fET_enc]
  · unfold pA; rw [ex, wR_enc, fET_enc]
  · unfold pB; rw [ex, wR_enc, wR_enc, fET_enc]
  · unfold pC; rw [ex, wR_enc, wR_enc, wR_enc, fET_enc]

theorem tag_bits (W : Nat) (l : Lit) : tk W (dp 1 (encLitB W l)) = binT W l.2.1 := by
  show tk W (dp 0 (binT W l.2.1 ++ binT W l.2.2)) = _
  rw [Found.Pnp2437.dp0, tk_binT]

theorem lit_bits (W : Nat) (l : Lit) : dp 1 (encLitB W l) = binT W l.2.1 ++ binT W l.2.2 := Found.Pnp2437.dp0 _

theorem uL2_val (W k j : Nat) (X : List Bool) (w acc : Bool) (l l' : Lit)
    (hl : l.2.1 < 2 ^ W /\ l.2.2 < 2 ^ W) (hl' : l'.2.1 < 2 ^ W /\ l'.2.2 < 2 ^ W) :
    uL2 (enc [acc] (enc (tr j) (enc (encLitB W l') (ctx2L (tr W) X (encLitB W l) w (tr k))))) =
      [acc && (!(qv k l.2 l'.2) || beqB (asg X j) w)] := by
  have ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := proj [acc] j (encLitB W l') (tr W) X (encLitB W l) [w] (tr k)
  unfold uL2 kd ctx2L
  rw [e1, e2, e3, e4, e5, e6, e7, e8, Found.Owf147.tr_len, Found.Owf147.tr_len, Found.Owf147.tr_len, hb_cons, hb_cons,
    asg_hb, tag_bits, pick_valB, valB_binT W l.2.1 hl.1, <- kind_pick, lit_bits, lit_bits,
    eq_bits W _ _ _ _ hl.1 hl.2 hl'.1 hl'.2]
  rfl

theorem idC_val (a rest : List Bool) : idC (enc a rest) = a := by
  unfold idC
  rw [fET_enc]
  exact tk_big _ _ (Nat.le_refl _)

theorem cAll_app (k : Nat) (X : List Bool) (v : Prod Nat Nat) (w : Bool) (O2 : List Lit) :
    forall (O1 : List Lit) (j : Nat), cAll k X v w (O1 ++ O2) j = (cAll k X v w O1 j && cAll k X v w O2 (j + O1.length))
  | [], _ => rfl
  | l :: O1, j => by
    show ((!(qv k v l.2) || beqB (asg X j) w) && cAll k X v w (O1 ++ O2) (j + 1)) =
      (((!(qv k v l.2) || beqB (asg X j) w) && cAll k X v w O1 (j + 1)) && cAll k X v w O2 (j + (O1.length + 1)))
    rw [cAll_app k X v w O2 O1 (j + 1), and_assoc', show j + 1 + O1.length = j + (O1.length + 1) by lib_nat]

theorem consL_app (k : Nat) (X : List Bool) (Oa O2 : List Lit) :
    forall (O1 : List Lit) (j : Nat), consL k X Oa (O1 ++ O2) j = (consL k X Oa O1 j && consL k X Oa O2 (j + O1.length))
  | [], _ => rfl
  | l :: O1, j => by
    show (cAll k X l.2 (asg X j) Oa 0 && consL k X Oa (O1 ++ O2) (j + 1)) =
      ((cAll k X l.2 (asg X j) Oa 0 && consL k X Oa O1 (j + 1)) && consL k X Oa O2 (j + (O1.length + 1)))
    rw [consL_app k X Oa O2 O1 (j + 1), and_assoc', show j + 1 + O1.length = j + (O1.length + 1) by lib_nat]

theorem and_true' : forall a : Bool, (a && true) = a
  | true => rfl
  | false => rfl

theorem cl2 (W k : Nat) (X : List Bool) (w : Bool) (l : Lit) (hl : l.2.1 < 2 ^ W /\ l.2.2 < 2 ^ W) :
    forall (c : List Lit) (j : Nat) (acc : Bool), WFc W c ->
    fCl uL2 idC W (ctx2L (tr W) X (encLitB W l) w (tr k)) c (j, [acc]) = (j + c.length, [acc && cAll k X l.2 w c j])
  | [], j, acc, _ => by
    show (j, idC (enc [acc] _)) = _
    rw [idC_val]
    show (j, [acc]) = (j, [acc && true])
    rw [and_true']
  | l' :: c, j, acc, h => by
    show fCl uL2 idC W _ c (j + 1, uL2 (enc [acc] (enc (tr j) (enc (encLitB W l') (ctx2L (tr W) X (encLitB W l) w (tr k)))))) = _
    rw [uL2_val W k j X w acc l l' hl (Found.Pnp2453.wfc_head W l' c h), cl2 W k X w l hl c (j + 1) _
      (Found.Pnp2453.wfc_tail W l' c h), and_assoc', show j + 1 + c.length = j + (c.length + 1) by lib_nat]
    rfl

theorem cnf2 (W k : Nat) (X : List Bool) (w : Bool) (l : Lit) (hl : l.2.1 < 2 ^ W /\ l.2.2 < 2 ^ W) :
    forall (f : List (List Lit)) (j : Nat) (acc : Bool), WF W f ->
    (fCnf uL2 idC W (ctx2L (tr W) X (encLitB W l) w (tr k)) f (j, [acc])).2 = [acc && cAll k X l.2 w (joinL f) j]
  | [], _, acc, _ => by rw [show [acc && cAll k X l.2 w (joinL ([] : List (List Lit))) _] = [acc && true] from rfl, and_true']; rfl
  | c :: f, j, acc, h => by
    show (fCnf uL2 idC W _ f (fCl uL2 idC W _ c (j, [acc]))).2 = _
    rw [cl2 W k X w l hl c j acc (fun l' hl' => h c (Or.inl rfl) l' hl'),
      cnf2 W k X w l hl f (j + c.length) _ (fun c' hc => h c' (Or.inr hc))]
    show [(acc && cAll k X l.2 w c j) && cAll k X l.2 w (joinL f) (j + c.length)] = [acc && cAll k X l.2 w (c ++ joinL f) j]
    rw [cAll_app, and_assoc']

theorem uL1_val (W k j : Nat) (X : List Bool) (acc : Bool) (l : Lit) (F : List (List Lit))
    (hl : l.2.1 < 2 ^ W /\ l.2.2 < 2 ^ W) (hF : WF W F) :
    uL1 (enc [acc] (enc (tr j) (enc (encLitB W l) (ctx1L (tr W) X (tr k) (encCnfB W F))))) =
      [acc && cAll k X l.2 (asg X j) (joinL F) 0] := by
  have ⟨e1, e2, e3, e4, e5, e6, e7⟩ := proj4 [acc] j (encLitB W l) (tr W) X (tr k) (encCnfB W F)
  unfold uL1 inner ctx1L
  rw [e1, e2, e3, e4, e5, e6, e7, Found.Owf147.tr_len, hb_cons, asg_hb,
    scan_val uL2 idC len_uL2 len_idC W F [true] (ctx2L (tr W) X (encLitB W l) (asg X j) (tr k)),
    cnf2 W k X (asg X j) l hl F 0 true hF, hb_cons]
  rfl

theorem cl1 (W k : Nat) (X : List Bool) (F : List (List Lit)) (hF : WF W F) :
    forall (c : List Lit) (j : Nat) (acc : Bool), WFc W c ->
    fCl uL1 idC W (ctx1L (tr W) X (tr k) (encCnfB W F)) c (j, [acc]) = (j + c.length, [acc && consL k X (joinL F) c j])
  | [], j, acc, _ => by
    show (j, idC (enc [acc] _)) = _
    rw [idC_val]
    show (j, [acc]) = (j, [acc && true])
    rw [and_true']
  | l :: c, j, acc, h => by
    show fCl uL1 idC W _ c (j + 1, uL1 (enc [acc] (enc (tr j) (enc (encLitB W l) (ctx1L (tr W) X (tr k) (encCnfB W F)))))) = _
    rw [uL1_val W k j X acc l F (Found.Pnp2453.wfc_head W l c h) hF, cl1 W k X F hF c (j + 1) _
      (Found.Pnp2453.wfc_tail W l c h), and_assoc', show j + 1 + c.length = j + (c.length + 1) by lib_nat]
    rfl

theorem cnf1 (W k : Nat) (X : List Bool) (F : List (List Lit)) (hF : WF W F) :
    forall (f : List (List Lit)) (j : Nat) (acc : Bool), WF W f ->
    (fCnf uL1 idC W (ctx1L (tr W) X (tr k) (encCnfB W F)) f (j, [acc])).2 = [acc && consL k X (joinL F) (joinL f) j]
  | [], _, acc, _ => by rw [show [acc && consL k X (joinL F) (joinL ([] : List (List Lit))) _] = [acc && true] from rfl, and_true']; rfl
  | c :: f, j, acc, h => by
    show (fCnf uL1 idC W _ f (fCl uL1 idC W _ c (j, [acc]))).2 = _
    rw [cl1 W k X F hF c j acc (fun l' hl' => h c (Or.inl rfl) l' hl'),
      cnf1 W k X F hF f (j + c.length) _ (fun c' hc => h c' (Or.inr hc))]
    show [(acc && consL k X (joinL F) c j) && consL k X (joinL F) (joinL f) (j + c.length)] =
      [acc && consL k X (joinL F) (c ++ joinL f) j]
    rw [consL_app, and_assoc']

/-! The check on a phi0 input. -/

def bodyOf (z : List Bool) : List Bool := dp (lead (qy z) + 1) (qy z)

def consQ (k : Nat) (sel : List Bool -> List Bool) (z : List Bool) : Bool :=
  hb (scanA uL1 idC (enc (bodyOf z) (enc [true] (enc (tr (lead (qy z)))
    (enc (ctx1L (tr (lead (qy z))) (sel z) (tr k) (bodyOf z)) [])))))

theorem consQ_val (k W : Nat) (f : List (List Lit)) (A B C X : List Bool) (sel : List Bool -> List Bool) (h : WF W f)
    (hs : sel (enc (encSig3 W f) (enc A (enc B C))) = X) :
    consQ k sel (enc (encSig3 W f) (enc A (enc B C))) = consK k X (joinL f) := by
  have e1 : qy (enc (encSig3 W f) (enc A (enc B C))) = hdr W ++ encCnfB W f := fET_enc _ _
  unfold consQ bodyOf
  rw [hs, e1, Found.Pnp2458.lead_hdr, Found.Pnp2458.dp_hdr,
    scan_val uL1 idC len_uL1 len_idC W f [true] (ctx1L (tr W) X (tr k) (encCnfB W f)), cnf1 W k X f h f 0 true h, hb_cons]
  rfl

/-! Computability. -/

theorem w2 : CompF T (fun z => wR (wR z)) := cc wR wR cf_wR cf_wR
theorem cpcx : CompF T pcx := cc (fun z => wR (wR z)) wR w2 cf_wR
theorem w4 : CompF T (fun z => wR (pcx z)) := cc pcx wR cpcx cf_wR
theorem w5 : CompF T (fun z => wR (wR (pcx z))) := cc (fun z => wR (pcx z)) wR w4 cf_wR
theorem w6 : CompF T (fun z => wR (wR (wR (pcx z)))) := cc (fun z => wR (wR (pcx z))) wR w5 cf_wR
theorem w7 : CompF T (fun z => wR (wR (wR (wR (pcx z))))) := cc (fun z => wR (wR (wR (pcx z)))) wR w6 cf_wR
theorem cpa : CompF T pa := cf_fET
theorem cjL : CompF T pjL := cc wR fET cf_wR cf_fET
theorem clit : CompF T plit := cc (fun z => wR (wR z)) fET w2 cf_fET
theorem cW : CompF T pWl := cc pcx fET cpcx cf_fET
theorem cA : CompF T pA := cc (fun z => wR (pcx z)) fET w4 cf_fET
theorem cB : CompF T pB := cc (fun z => wR (wR (pcx z))) fET w5 cf_fET
theorem cC : CompF T pC := cc (fun z => wR (wR (wR (pcx z)))) fET w6 cf_fET
theorem c4 : CompF T f4 := cc (fun z => wR (wR (wR (wR (pcx z))))) fET w7 cf_fET

theorem bf_beqB (a b : List Bool -> Bool) (ca : BF T a) (cb : BF T b) : BF T (fun z => beqB (a z) (b z)) :=
  cf_ext T _ _ (bf_cond _ _ _ ca cb (bf_not T _ cb)) (fun z _ => by
    show [beqB (a z) (b z)] = [cond (a z) (b z) (!b z)]
    rw [beqB_cond])

theorem cJX : BF T (fun z => hb (dp (pjL z).length (pA z))) :=
  bc hb _ (cf_dp2 T _ _ (cf_lenOf T _ cjL) cA (fun z => (pjL z).length) (fun _ _ => rfl)) bf_hb

theorem cf_uL2 : CompF T uL2 := by
  have cTg : CompF T (fun z => tk (pWl z).length (dp 1 (pB z))) :=
    cf_tk2 T _ _ (cf_lenOf T _ cW) (cf_dpK 1 _ cB) (fun z => (pWl z).length) (fun _ _ => rfl)
  have ck : CompF T (fun z => tr (f4 z).length) := cf_lenOf T _ c4
  have bk : forall m : Nat, BF T (fun z => Nat.beq m (f4 z).length) :=
    fun m => bf_beq T (fun _ => m) (fun z => (f4 z).length) (cf_const T (tr m)) ck
  have bkd : BF T kd := bf_pickB _ _ _ _ cTg (bk 0) (bk 1) (bk 2)
  have bE : BF T (fun z => Found.Pnp17.eqL (dp 1 (pB z)) (dp 1 (plit z))) := bf_eqL T _ _ (cf_dpK 1 _ cB) (cf_dpK 1 _ clit)
  have bQ : BF T (fun z => hb (pa z) && (!(kd z && Found.Pnp17.eqL (dp 1 (pB z)) (dp 1 (plit z))) ||
      beqB (hb (dp (pjL z).length (pA z))) (hb (pC z)))) :=
    bf_and T _ _ (bc hb pa cpa bf_hb) (bf_or T _ _ (bf_not T _ (bf_and T _ _ bkd bE))
      (bf_beqB _ _ cJX (bc hb pC cC bf_hb)))
  exact cf_tk2 T _ _ (cf_lenOf T _ cpa) bQ (fun z => (pa z).length) (fun _ _ => rfl)

theorem cf_idC : CompF T idC := cf_tk2 T _ _ (cf_lenOf T _ cf_fET) cf_fET (fun z => (fET z).length) (fun _ _ => rfl)

theorem cf_uL1 : CompF T uL1 := by
  have cIn : CompF T inner :=
    cf_cons2 T _ _ cC (cf_cons2 T _ _ (cf_const T [true]) (cf_cons2 T _ _ cW (cf_cons2 T _ _
      (cf_cons2 T _ _ cW (cf_cons2 T _ _ cA (cf_cons2 T _ _ clit (cf_cons2 T _ _ cJX (cf_cons2 T _ _ cB
        (Found.Owf222.cf_nil T)))))) (Found.Owf222.cf_nil T))))
  have bS : BF T (fun z => hb (scanA uL2 idC (inner z))) :=
    bc hb _ (cc inner (scanA uL2 idC) cIn (cf_scanA uL2 idC cf_uL2 cf_idC len_uL2 len_idC)) bf_hb
  exact cf_tk2 T _ _ (cf_lenOf T _ cpa) (bf_and T _ _ (bc hb pa cpa bf_hb) bS) (fun z => (pa z).length) (fun _ _ => rfl)

/-- **The consistency check is a polynomial-time Boolean.** -/
theorem bf_consQ (k : Nat) (sel : List Bool -> List Bool) (cs : CompF T sel) : BF T (consQ k sel) := by
  have cy : CompF T qy := cf_fET
  have cL : CompF T (fun z => tr (lead (qy z))) := cf_leadOf _ cy
  have cBody : CompF T bodyOf := cf_dp2 T _ _ (cf_succ _ cL) cy (fun z => lead (qy z) + 1) (fun _ _ => rfl)
  have cIn : CompF T (fun z => enc (bodyOf z) (enc [true] (enc (tr (lead (qy z)))
      (enc (ctx1L (tr (lead (qy z))) (sel z) (tr k) (bodyOf z)) [])))) :=
    cf_cons2 T _ _ cBody (cf_cons2 T _ _ (cf_const T [true]) (cf_cons2 T _ _ cL (cf_cons2 T _ _
      (cf_cons2 T _ _ cL (cf_cons2 T _ _ cs (cf_cons2 T _ _ (cf_const T (tr k)) (cf_cons2 T _ _ cBody
        (Found.Owf222.cf_nil T))))) (Found.Owf222.cf_nil T))))
  exact bc hb _ (cc _ (scanA uL1 idC) cIn (cf_scanA uL1 idC cf_uL1 cf_idC len_uL1 len_idC)) bf_hb

end Found.Pnp2462

#print axioms Found.Pnp2462.nbeq_refl
#print axioms Found.Pnp2462.nbeq_eq
#print axioms Found.Pnp2462.kind_pick
#print axioms Found.Pnp2462.dp_binT
#print axioms Found.Pnp2462.binT_inj
#print axioms Found.Pnp2462.eq_bits
#print axioms Found.Pnp2462.beqB_cond
#print axioms Found.Pnp2462.len_uL2
#print axioms Found.Pnp2462.len_idC
#print axioms Found.Pnp2462.len_uL1
#print axioms Found.Pnp2462.proj
#print axioms Found.Pnp2462.proj4
#print axioms Found.Pnp2462.tag_bits
#print axioms Found.Pnp2462.lit_bits
#print axioms Found.Pnp2462.uL2_val
#print axioms Found.Pnp2462.idC_val
#print axioms Found.Pnp2462.cAll_app
#print axioms Found.Pnp2462.consL_app
#print axioms Found.Pnp2462.and_true'
#print axioms Found.Pnp2462.cl2
#print axioms Found.Pnp2462.cnf2
#print axioms Found.Pnp2462.uL1_val
#print axioms Found.Pnp2462.cl1
#print axioms Found.Pnp2462.cnf1
#print axioms Found.Pnp2462.consQ_val
#print axioms Found.Pnp2462.w2
#print axioms Found.Pnp2462.cpcx
#print axioms Found.Pnp2462.w4
#print axioms Found.Pnp2462.w5
#print axioms Found.Pnp2462.w6
#print axioms Found.Pnp2462.w7
#print axioms Found.Pnp2462.cpa
#print axioms Found.Pnp2462.cjL
#print axioms Found.Pnp2462.clit
#print axioms Found.Pnp2462.cW
#print axioms Found.Pnp2462.cA
#print axioms Found.Pnp2462.cB
#print axioms Found.Pnp2462.cC
#print axioms Found.Pnp2462.c4
#print axioms Found.Pnp2462.bf_beqB
#print axioms Found.Pnp2462.cJX
#print axioms Found.Pnp2462.cf_uL2
#print axioms Found.Pnp2462.cf_idC
#print axioms Found.Pnp2462.cf_uL1
#print axioms Found.Pnp2462.bf_consQ

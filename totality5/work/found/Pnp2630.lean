/-
  T330 piece 2630. found/Pnp2630 -- H67 path (i), piece K4b-1d (language): SMg, the Gap-MCSP language over the
  gate-list evaluator. The input smIn L ps lists the pairs; a witness is any string w of length L, read as a gate list
  (Pnp2623). SMg is in NP_RM (np_SMg). SMg holds exactly when some w of length L has evB right on every pair (sm_iff).
  Completeness: a gate list C right on every pair with |1^o 0 encG C| <= L makes SMg true (sm_of_ev, via ev_exact of
  Pnp2624). Soundness: SMg true gives a string w of length L whose gate list gl L (readUn w).2 with output wire
  (readUn w).1 is right on every pair (sm_gates).
    * cf_posL, posL_tr, cf_body, np_SMg, len_smIn, sm_iff, sm_of_ev, sm_gates.
  CIC dependence: none.
-/
import found.Pnp2629
import found.Pnp2624
import found.Pnp2517
namespace Found.Pnp2630
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf305 (bitv)
open Found.Owf308 (lead)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp1010 (BF)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp679 (rdW evalC)
open Found.Pnp2512 (NG runN)
open Found.Pnp1049 (T)
open Found.Pnp2629 (evB pchain walkA walk_ok cf_walkA)

/-- The list starts with a true bit. -/
def posL (E : List Bool) : Bool := !(Nat.ble (lead E) 0)

theorem cf_posL (P : List Bool -> Prop) (E : List Bool -> List Bool) (cE : CompF P E) : CompF P (fun z => [posL (E z)]) := by
  refine cf_ext P _ _ (Found.Pnp1010.cf_sel P (fun _ => [false]) (fun _ => [true]) (fun z => lead (E z)) (fun _ => 0)
    (Found.Pnp271.cf_const P [false]) (Found.Pnp271.cf_const P [true]) (Found.Pnp2445.cf_leadOf _ cE) (Found.Pnp271.cf_const P (tr 0)))
    (fun z _ => ?_)
  show [!(Nat.ble (lead (E z)) 0)] = Found.Pnp241.selE [false] [true] (lead (E z)) 0
  cases h : Nat.ble (lead (E z)) 0 with
  | true => rw [Found.Pnp241.sel_le _ _ _ _ (Nat.le_of_ble_eq_true h)]; rfl
  | false => rw [Found.Pnp241.sel_gt _ _ _ _ (Nat.gt_of_not_le (fun e => by rw [Nat.ble_eq_true_of_le e] at h; cases h))]; rfl

theorem posL_tr (b : Bool) : posL (tr (bitv b)) = b := by cases b <;> rfl

def smIn (L : Nat) (ps : List (Prod (List Bool) Bool)) : List Bool := enc (tr L) (enc (tr ps.length) (pchain ps))

def body (X : List Bool) : Bool := posL (walkA (enc (wR X) (sET (fET X))))
def kk (x : List Bool) : Nat := (fET x).length
def V : List Bool -> Bool := Found.Pnp2451.chk kk body
/-- **Succinct-MCSP, description-length form.** -/
def SMg : List Bool -> Bool := Found.Pnp2449.srch V kk

theorem cf_body : BF T body :=
  cf_posL T _ (cf_comp T T (fun X => enc (wR X) (sET (fET X))) walkA
    (Found.Owf274.cf_cons2 T _ _ cf_wR (Found.Pnp1013.cf_fs fET sET cf_fET cf_sET)) cf_walkA (fun _ _ => True.intro))

/-- **SMg is in NP_RM.** -/
theorem np_SMg : Found.Owf4.InNPrm SMg :=
  Found.Pnp2449.np_exact V kk
    (Found.Pnp2451.cf_chk kk body (cf_comp T T fET (fun y => tr y.length) cf_fET (Found.Owf222.cf_len _) (fun _ _ => True.intro)) cf_body)
    (fun x w h => Found.Pnp2451.chk_len kk body x w h)

theorem len_smIn (L : Nat) (ps : List (Prod (List Bool) Bool)) : L ≤ (smIn L ps).length := by
  show L ≤ (enc (tr L) _).length
  rw [Found.Owf140.enc_len, Found.Owf147.tr_len]
  exact Nat.le_trans (Nat.le_add_right L L) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))

/-- **SMg holds exactly when some description of length L agrees with every pair.** -/
theorem sm_iff (L : Nat) (ps : List (Prod (List Bool) Bool)) :
    SMg (smIn L ps) = true <-> Exists fun w : List Bool => w.length = L /\ forall p, List.Mem p ps -> evB (enc p.1 w) = p.2 := by
  have ekk : kk (smIn L ps) = L := by
    show (fET (enc (tr L) _)).length = L; rw [fET_enc, Found.Owf147.tr_len]
  refine Iff.trans (Found.Pnp2449.srch_iff V kk (smIn L ps)) ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨w, hl, hv⟩ := h
    rw [ekk] at hl
    have hv' : body (enc (smIn L ps) w) = true := by
      have e := Found.Pnp2451.chk_val kk body (smIn L ps) w (by rw [hl]; exact len_smIn L ps) (by rw [ekk]; exact hl)
      rw [<- e]; exact hv
    refine ⟨w, hl, (walk_ok w ps).1 ?_⟩
    have eb : body (enc (smIn L ps) w) = posL (walkA (enc w (enc (tr ps.length) (pchain ps)))) := by
      show posL (walkA (enc (wR (enc (smIn L ps) w)) (sET (fET (enc (smIn L ps) w))))) = _
      rw [wR_enc, fET_enc]; show posL (walkA (enc w (sET (enc (tr L) _)))) = _; rw [sET_enc]
    rw [eb, Found.Pnp2629.walk_val, posL_tr] at hv'
    rw [Found.Pnp2629.walk_val, hv']; rfl
  · obtain ⟨w, hl, ha⟩ := h
    refine ⟨w, by rw [ekk]; exact hl, ?_⟩
    show Found.Pnp2451.chk kk body (enc (smIn L ps) w) = true
    rw [Found.Pnp2451.chk_val kk body (smIn L ps) w (by rw [hl]; exact len_smIn L ps) (by rw [ekk]; exact hl)]
    show posL (walkA (enc (wR (enc (smIn L ps) w)) (sET (fET (enc (smIn L ps) w))))) = true
    rw [wR_enc, fET_enc]; show posL (walkA (enc w (sET (enc (tr L) _)))) = true; rw [sET_enc]
    have hw := (walk_ok w ps).2 ha
    rw [hw]; rfl

/-- **Completeness: a gate list right on every pair makes SMg true.** -/
theorem sm_of_ev (n L o : Nat) (C : List NG) (ps : List (Prod (List Bool) Bool))
    (hlen : forall p, List.Mem p ps -> p.1.length = n) (hok : forall p, List.Mem p ps -> rdW (runN p.1 C) o = p.2)
    (ho : o < n + C.length) (hL : (Found.Pnp238.unC o ++ Found.Pnp2624.encG C).length ≤ L) :
    SMg (smIn L ps) = true := by
  obtain ⟨w, hl, hv⟩ := Found.Pnp2624.ev_exact C o L hL
  refine (sm_iff L ps).2 ⟨w, hl, fun p hp => ?_⟩
  have h := hv p.1 (by rw [hlen p hp]; exact ho)
  have e : evB (enc p.1 w) = rdW (runN p.1 C) o := (List.cons.inj h).1
  rw [e]; exact hok p hp

/-- **Soundness: SMg true gives a gate list of length L right on every pair.** -/
theorem sm_gates (L : Nat) (ps : List (Prod (List Bool) Bool)) (h : SMg (smIn L ps) = true) :
    Exists fun w : List Bool => w.length = L /\ forall p, List.Mem p ps ->
      rdW (runN p.1 (Found.Pnp2623.gl L (Found.Pnp238.readUn w).2)) (Found.Pnp238.readUn w).1 = p.2 := by
  obtain ⟨w, hl, ha⟩ := (sm_iff L ps).1 h
  refine ⟨w, hl, fun p hp => ?_⟩
  rw [<- hl, <- Found.Pnp2629.evB_val]; exact ha p hp

end Found.Pnp2630

#print axioms Found.Pnp2630.cf_posL
#print axioms Found.Pnp2630.posL_tr
#print axioms Found.Pnp2630.cf_body
#print axioms Found.Pnp2630.np_SMg
#print axioms Found.Pnp2630.len_smIn
#print axioms Found.Pnp2630.sm_iff
#print axioms Found.Pnp2630.sm_of_ev
#print axioms Found.Pnp2630.sm_gates

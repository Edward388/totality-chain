/-
  T330 piece 2618. found/Pnp2618 -- H67 path (i), piece K1b-2c: Succinct-MCSP (description-length form) is in NP_RM.
  OPS 2018 (original checked) uses that Succinct-MCSP is in NP. Here SMd reads an input
  smIn L ps = enc 1^L (enc 1^|ps| (pchain ps)) and asks for a witness description w of length exactly L that agrees
  with every pair (x, b) of ps under the circuit value cvpZ; the verifier is chk of Pnp2451 around the agreement walk
  of Pnp2616, so SMd is in NP_RM (np_SMd, by Pnp2449.np_exact). sm_iff: SMd (smIn L ps) holds exactly when such a w
  exists. sm_of_circ: a NAND gate list C on n inputs that is right on every pair, with
  |encD (toC n C) o| + 12 <= L and o < n + |C|, makes SMd (smIn L ps) true (padding by Pnp2613).
    * posL, cf_posL, posL_tr, smIn, body, kk, V, SMd, cf_body, np_SMd, len_smIn, sm_iff, sm_of_circ.
  CIC dependence: none.
-/
import found.Pnp2616
import found.Pnp2517
namespace Found.Pnp2618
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
open Found.Pnp968 (cvpZ)
open Found.Pnp679 (rdW evalC)
open Found.Pnp2512 (NG runN)
open Found.Pnp1049 (T)
open Found.Pnp2616 (pchain walkA walk_ok cf_walkA)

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
def SMd : List Bool -> Bool := Found.Pnp2449.srch V kk

theorem cf_body : BF T body :=
  cf_posL T _ (cf_comp T T (fun X => enc (wR X) (sET (fET X))) walkA
    (Found.Owf274.cf_cons2 T _ _ cf_wR (Found.Pnp1013.cf_fs fET sET cf_fET cf_sET)) cf_walkA (fun _ _ => True.intro))

/-- **SMd is in NP_RM.** -/
theorem np_SMd : Found.Owf4.InNPrm SMd :=
  Found.Pnp2449.np_exact V kk
    (Found.Pnp2451.cf_chk kk body (cf_comp T T fET (fun y => tr y.length) cf_fET (Found.Owf222.cf_len _) (fun _ _ => True.intro)) cf_body)
    (fun x w h => Found.Pnp2451.chk_len kk body x w h)

theorem len_smIn (L : Nat) (ps : List (Prod (List Bool) Bool)) : L ≤ (smIn L ps).length := by
  show L ≤ (enc (tr L) _).length
  rw [Found.Owf140.enc_len, Found.Owf147.tr_len]
  exact Nat.le_trans (Nat.le_add_right L L) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))

/-- **SMd holds exactly when some description of length L agrees with every pair.** -/
theorem sm_iff (L : Nat) (ps : List (Prod (List Bool) Bool)) :
    SMd (smIn L ps) = true <-> Exists fun w : List Bool => w.length = L /\ forall p, List.Mem p ps -> cvpZ (enc p.1 w) = p.2 := by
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
    rw [eb, Found.Pnp2616.walk_val, posL_tr] at hv'
    rw [Found.Pnp2616.walk_val, hv']; rfl
  · obtain ⟨w, hl, ha⟩ := h
    refine ⟨w, by rw [ekk]; exact hl, ?_⟩
    show Found.Pnp2451.chk kk body (enc (smIn L ps) w) = true
    rw [Found.Pnp2451.chk_val kk body (smIn L ps) w (by rw [hl]; exact len_smIn L ps) (by rw [ekk]; exact hl)]
    show posL (walkA (enc (wR (enc (smIn L ps) w)) (sET (fET (enc (smIn L ps) w))))) = true
    rw [wR_enc, fET_enc]; show posL (walkA (enc w (sET (enc (tr L) _)))) = true; rw [sET_enc]
    have hw := (walk_ok w ps).2 ha
    rw [hw]; rfl

/-- **A small NAND gate list right on every pair makes SMd true.** -/
theorem sm_of_circ (n L o : Nat) (C : List NG) (ps : List (Prod (List Bool) Bool))
    (hlen : forall p, List.Mem p ps -> p.1.length = n) (hok : forall p, List.Mem p ps -> rdW (runN p.1 C) o = p.2)
    (ho : o < n + C.length) (hL : (Found.Pnp760.encD (Found.Pnp2609.toC n C) o).length + 12 ≤ L) :
    SMd (smIn L ps) = true := by
  have hoC : o < (Found.Pnp2609.toC n C).length := by rw [Found.Pnp2609.len_toC]; exact ho
  obtain ⟨C', hl, hv⟩ := Found.Pnp2613.pad_exact (Found.Pnp2609.toC n C) o L hoC hL
  refine (sm_iff L ps).2 ⟨Found.Pnp760.encD C' o, hl, fun p hp => ?_⟩
  rw [Found.Pnp2522.cvp_asg, hv, <- hlen p hp, Found.Pnp2609.eval_toC]
  exact hok p hp

end Found.Pnp2618

#print axioms Found.Pnp2618.cf_posL
#print axioms Found.Pnp2618.posL_tr
#print axioms Found.Pnp2618.cf_body
#print axioms Found.Pnp2618.np_SMd
#print axioms Found.Pnp2618.len_smIn
#print axioms Found.Pnp2618.sm_iff
#print axioms Found.Pnp2618.sm_of_circ

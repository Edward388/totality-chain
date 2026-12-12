/-
  T330 piece 300. found/Pnp300 -- one program reads the window fields (route W, step W4c (2)).

  The clause generator receives w = enc (tr L1) z: the width L1 in unary, then the index word z.
  widxE k1 K3 w reads the fields of z as Pnp298.widx L1 k1 K3 z does, but takes every length from
  the unary part of w and replaces the test "all ones" by a comparison with tr (L1 + 1) and the
  selection by selE (allT_beq, jfix_sel). So widxE k1 K3 w = widx L1 k1 K3 z (widxE_eq), and
  widxE k1 K3 is computed by one program on all such words, for every L1 (cf_widxE).
    * WP, oneL, Dz, Uz, Jz, D2, widxE, allT_beq, jfix_sel, ones_tr, widxE_eq, fE_tr, cf_widxE.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp299

namespace Found.Pnp300

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF fE sE fE_enc sE_enc cf_comp cf_ext cf_mono IsE)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf305 (bitv)
open Found.Owf308 (lead cf_lead)
open Found.Owf1 (beqL)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp253 (trk)
open Found.Pnp271 (cf_const)
open Found.Pnp272 (cmpl cf_cmpl)
open Found.Pnp298 (allT jfix widx)

/-- The generator's input: a unary width, then an index word. -/
def WP (w : List Bool) : Prop := Exists fun L1 => Exists fun z => w = enc (tr L1) z

def oneL (w : List Bool) : List Bool := [true] ++ fE w
def Dz (w : List Bool) : List Bool := dp (fE w).length (sE w)
def Uz (w : List Bool) : List Bool := tk ((fE w).length + 1) (Dz w)
def Jz (w : List Bool) : List Bool := selE (cmpl (oneL w)) (Uz w) 1 (lead [beqL (Uz w) (oneL w)])
def D2 (w : List Bool) : List Bool := dp ((fE w).length + 1) (Dz w)

def widxE (k1 K3 : Nat) (w : List Bool) : List Bool :=
  enc (tk (fE w).length (sE w) ++ [false]) (enc (Jz w) (enc (oneL w)
    (enc (tr (lead (tk k1 (D2 w)))) (tk K3 (dp k1 (D2 w))))))

theorem allT_beq : forall (u : List Bool) (n : Nat), u.length = n -> beqL u (tr n) = allT u
  | [], 0, _ => rfl
  | [], _ + 1, h => Nat.noConfusion h
  | _ :: _, 0, h => Nat.noConfusion h
  | true :: u, n + 1, h => allT_beq u n (Nat.succ.inj h)
  | false :: _, _ + 1, _ => rfl

theorem jfix_sel (L1 : Nat) (u : List Bool) (h : u.length = L1 + 1) :
    selE (cmpl (tr (L1 + 1))) u 1 (lead [beqL u (tr (L1 + 1))]) = jfix L1 u := by
  rw [allT_beq u (L1 + 1) h]
  show _ = Found.Pnp20.selR (allT u) (Found.Owf20.zs (L1 + 1)) u
  cases allT u with
  | true =>
    show selE (cmpl (tr (L1 + 1))) u 1 1 = Found.Owf20.zs (L1 + 1)
    rw [sel_le _ _ 1 1 (Nat.le_refl 1)]
    exact Found.Pnp299.zs_cmpl (L1 + 1)
  | false =>
    show selE (cmpl (tr (L1 + 1))) u 1 0 = u
    exact sel_gt _ _ 1 0 (Nat.lt_succ_self 0)

theorem ones_tr : forall n : Nat, Found.Pnp297.ones n = tr n
  | 0 => rfl
  | n + 1 => congrArg (List.cons true) (ones_tr n)

theorem widxE_eq (k1 K3 L1 : Nat) (z : List Bool) (hz : z.length = L1 + ((L1 + 1) + (k1 + K3))) :
    widxE k1 K3 (enc (tr L1) z) = widx L1 k1 K3 z := by
  have h1 : fE (enc (tr L1) z) = tr L1 := fE_enc _ _
  have h2 : sE (enc (tr L1) z) = z := sE_enc _ _
  have hl : (fE (enc (tr L1) z)).length = L1 := by rw [h1]; exact tr_len L1
  have d1 : (dp L1 z).length = (L1 + 1) + (k1 + K3) := Found.Owf37.len_dp L1 _ z hz
  have hu : (tk (L1 + 1) (dp L1 z)).length = L1 + 1 := Found.Owf37.len_tk _ _ _ d1
  have hJ : Jz (enc (tr L1) z) = Found.Pnp298.jw L1 z := by
    show selE (cmpl ([true] ++ fE (enc (tr L1) z))) (tk ((fE (enc (tr L1) z)).length + 1)
      (dp (fE (enc (tr L1) z)).length (sE (enc (tr L1) z)))) 1
      (lead [beqL (tk ((fE (enc (tr L1) z)).length + 1) (dp (fE (enc (tr L1) z)).length (sE (enc (tr L1) z))))
        ([true] ++ fE (enc (tr L1) z))]) = jfix L1 (tk (L1 + 1) (dp L1 z))
    rw [hl, h1, h2]
    exact jfix_sel L1 _ hu
  unfold widxE oneL D2 Dz
  rw [hJ, hl, h1, h2]
  show _ = enc _ (enc _ (enc (Found.Pnp297.ones (L1 + 1)) _))
  rw [ones_tr]
  rfl

theorem fE_tr (w : List Bool) (h : WP w) : fE w = tr (fE w).length := by
  have ⟨L1, z, e⟩ := h
  rw [e, fE_enc, tr_len]

theorem cf_widxE (k1 K3 : Nat) : CompF WP (widxE k1 K3) := by
  have hE : forall w, WP w -> IsE w := fun w h => match h with
    | Exists.intro L1 (Exists.intro z e) => Exists.intro (tr L1) (Exists.intro z e)
  have cL : CompF WP fE := cf_mono IsE WP fE Found.Owf219.cf_fst hE
  have cZ : CompF WP sE := cf_mono IsE WP sE Found.Owf219.cf_drop hE
  have cO : CompF WP oneL := cf_app2 WP _ _ (cf_const WP [true]) cL
  have hO : forall w, WP w -> oneL w = tr ((fE w).length + 1) := fun w h =>
    congrArg (List.cons true) (fE_tr w h)
  have cT : CompF WP (fun w => tk (fE w).length (sE w)) := cf_tk2 WP fE sE cL cZ (fun w => (fE w).length) fE_tr
  have cD : CompF WP Dz := cf_dp2 WP fE sE cL cZ (fun w => (fE w).length) fE_tr
  have cU : CompF WP Uz := cf_tk2 WP oneL Dz cO cD (fun w => (fE w).length + 1) hO
  have c2 : CompF WP D2 := cf_dp2 WP oneL Dz cO cD (fun w => (fE w).length + 1) hO
  have cB : CompF WP (fun w => tr (bitv (beqL (Uz w) (oneL w)))) := Found.Owf310.cf_eq2 WP Uz oneL cU cO
  have cBl : CompF WP (fun w => tr (lead [beqL (Uz w) (oneL w)])) :=
    cf_ext WP _ _ cB (fun w _ => by cases beqL (Uz w) (oneL w) <;> rfl)
  have cJ : CompF WP Jz := cf_selS WP (fun w => cmpl (oneL w)) Uz (fun _ => 1)
    (fun w => lead [beqL (Uz w) (oneL w)]) (cf_cmpl WP oneL cO) cU (cf_one WP) cBl
  have ck : CompF WP (fun _ => tr k1) := trk WP k1
  have cK : CompF WP (fun _ => tr K3) := trk WP K3
  have cBf : CompF WP (fun w => tk k1 (D2 w)) := cf_tk2 WP _ D2 ck c2 (fun _ => k1) (fun _ _ => rfl)
  have cBw : CompF WP (fun w => tr (lead (tk k1 (D2 w)))) :=
    cf_comp WP (fun _ => True) _ (fun y => tr (lead y)) cBf (cf_lead _) (fun _ _ => True.intro)
  have cP1 : CompF WP (fun w => dp k1 (D2 w)) := cf_dp2 WP _ D2 ck c2 (fun _ => k1) (fun _ _ => rfl)
  have cP : CompF WP (fun w => tk K3 (dp k1 (D2 w))) := cf_tk2 WP _ _ cK cP1 (fun _ => K3) (fun _ _ => rfl)
  have cTw : CompF WP (fun w => tk (fE w).length (sE w) ++ [false]) := cf_app2 WP _ _ cT (cf_const WP [false])
  exact cf_cons2 WP _ _ cTw (cf_cons2 WP _ _ cJ (cf_cons2 WP _ _ cO (cf_cons2 WP _ _ cBw cP)))

end Found.Pnp300

#print axioms Found.Pnp300.allT_beq
#print axioms Found.Pnp300.jfix_sel
#print axioms Found.Pnp300.ones_tr
#print axioms Found.Pnp300.widxE_eq
#print axioms Found.Pnp300.fE_tr
#print axioms Found.Pnp300.cf_widxE

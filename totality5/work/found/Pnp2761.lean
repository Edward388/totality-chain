/-
  T330 piece 2761. found/Pnp2761 -- H67 path (i), piece K6f-21d3: the prefix-extension language is in NP_RM.
  PrefL reads an input x = enc 1^k (enc C (enc u [])) where C = enc 1^(n+1) (enc 1^L Q) is the context of the block
  test of Pnp2673 (Q codes the pairs (z, f z) for z in ps) and u is a prefix. Its verifier accepts a witness W of
  length k when the block test pB accepts u ++ W. PrefL = srch PV pk is in NP_RM (np_PrefL). On honest inputs with
  |u| + k = L it is exactly the prefix oracle of Pnp2759 for QW n L f ps (pref_iff): PrefL is true iff some string of
  length L extending u codes a good circuit right on ps. So under NP_RM in P/poly the search of Pnp2759 runs on
  polynomial-size circuits.
    * gC, gN, gL, gQ, gU, pbody, cf_pbody, pk, PV, PrefL, np_PrefL, pIn, pbody_val, pk_pIn, lcancel, len_pIn, pref_iff.
  CIC dependence: none.
-/
import found.Pnp2760
import found.Pnp2676
namespace Found.Pnp2761
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp679 (rdW)
open Found.Owf1 (beqL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp266 (wR wR_enc cf_wR)
open Found.Pnp1049 (T)
open Found.Pnp2673 (pB andL_gen pairsOf)
open Found.Pnp2665 (toV goodB)
open Found.Pnp2607 (rightAll)
open Found.Pnp2759 (Ext)
open Found.Pnp2760 (QW)

/-- The fields of X = enc x W with x = enc 1^k (enc C (enc u [])) and C = enc N1 (enc Lt Q). -/
def gC (X : List Bool) : List Bool := fET (sET (fET X))
def gN (X : List Bool) : List Bool := fET (gC X)
def gL (X : List Bool) : List Bool := fET (sET (gC X))
def gQ (X : List Bool) : List Bool := sET (sET (gC X))
def gU (X : List Bool) : List Bool := fET (sET (sET (fET X)))

/-- The verifier body: the block test on the prefix followed by the witness. -/
def pbody (X : List Bool) : Bool := rdW (pB (gN X) (gL X) (gQ X) (gU X ++ wR X)) 0

theorem cf_pbody : Found.Pnp1010.BF T pbody := by
  have c1 : CompF T (fun X => sET (fET X)) := Found.Pnp1013.cf_fs fET sET cf_fET cf_sET
  have cC : CompF T gC := Found.Pnp1013.cf_fs _ fET c1 cf_fET
  have cN : CompF T gN := Found.Pnp1013.cf_fs _ fET cC cf_fET
  have c2 : CompF T (fun X => sET (gC X)) := Found.Pnp1013.cf_fs _ sET cC cf_sET
  have cL : CompF T gL := Found.Pnp1013.cf_fs _ fET c2 cf_fET
  have cQ : CompF T gQ := Found.Pnp1013.cf_fs _ sET c2 cf_sET
  have c3 : CompF T (fun X => sET (sET (fET X))) := Found.Pnp1013.cf_fs _ sET c1 cf_sET
  have cU : CompF T gU := Found.Pnp1013.cf_fs _ fET c3 cf_fET
  have cW : CompF T (fun X => gU X ++ wR X) := Found.Owf274.cf_app2 T _ _ cU cf_wR
  have cB : CompF T (fun X => pB (gN X) (gL X) (gQ X) (gU X ++ wR X)) := Found.Pnp2673.cf_pB _ _ _ _ cN cL cQ cW
  refine cf_ext T _ _ cB (fun X _ => ?_)
  show [rdW (pB (gN X) (gL X) (gQ X) (gU X ++ wR X)) 0] = pB (gN X) (gL X) (gQ X) (gU X ++ wR X)
  unfold pB
  rw [andL_gen]
  rfl

def pk (x : List Bool) : Nat := (fET x).length
def PV : List Bool -> Bool := Found.Pnp2451.chk pk pbody
/-- **The prefix-extension language.** -/
def PrefL : List Bool -> Bool := Found.Pnp2449.srch PV pk

theorem np_PrefL : Found.Owf4.InNPrm PrefL :=
  Found.Pnp2449.np_exact PV pk
    (Found.Pnp2451.cf_chk pk pbody (cf_comp T T fET (fun y => tr y.length) cf_fET (Found.Owf222.cf_len _) (fun _ _ => True.intro)) cf_pbody)
    (fun x w h => Found.Pnp2451.chk_len pk pbody x w h)

/-- The honest input. -/
def pIn (n L : Nat) (Q u : List Bool) (k : Nat) : List Bool := enc (tr k) (enc (enc (tr (n + 1)) (enc (tr L) Q)) (enc u []))

theorem pbody_val (n L : Nat) (Q u : List Bool) (k : Nat) (W : List Bool) :
    pbody (enc (pIn n L Q u k) W) = rdW (pB (tr (n + 1)) (tr L) Q (u ++ W)) 0 := by
  unfold pbody gN gL gQ gU gC pIn
  rw [fET_enc, wR_enc, sET_enc, fET_enc, sET_enc, fET_enc, sET_enc, sET_enc, fET_enc, fET_enc]

theorem pk_pIn (n L : Nat) (Q u : List Bool) (k : Nat) : pk (pIn n L Q u k) = k := by
  unfold pk pIn
  rw [fET_enc, Found.Owf147.tr_len]

theorem lcancel (a b c : Nat) (h : a + b = a + c) : b = c :=
  Nat.le_antisymm
    (Found.Owf117.cancel_r b c a (by rw [Nat.add_comm b a, Nat.add_comm c a, h]; exact Nat.le_refl _))
    (Found.Owf117.cancel_r c b a (by rw [Nat.add_comm b a, Nat.add_comm c a, h]; exact Nat.le_refl _))

theorem len_pIn (n L : Nat) (Q u : List Bool) (k : Nat) : k ≤ (pIn n L Q u k).length := by
  unfold pIn
  rw [Found.Owf140.enc_len, Found.Owf147.tr_len]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-- **On honest inputs PrefL is the prefix oracle for QW.** -/
theorem pref_iff (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) (u : List Bool) (k : Nat) (hk : u.length + k = L) :
    PrefL (pIn n L (enc (tr (pairsOf f ps).length) (Found.Pnp2629.pchain (pairsOf f ps))) u k) = true <->
      Ext L (QW n L f ps) u := by
  refine (Found.Pnp2449.srch_iff PV pk _).trans ⟨fun ⟨W, _, hV⟩ => ?_, fun ⟨v, hl, hq⟩ => ?_⟩
  · have hb : pbody (enc (pIn n L (enc (tr (pairsOf f ps).length) (Found.Pnp2629.pchain (pairsOf f ps))) u k) W) = true := by
      have h' := hV
      unfold PV Found.Pnp2451.chk at h'
      exact Found.Pnp2665.and_r (Found.Pnp2665.and_r (Found.Pnp2665.and_r h'))
    rw [pbody_val, Found.Pnp2673.pB_bit] at hb
    have hg := Found.Pnp2665.and_l (Found.Pnp2665.and_l hb)
    have hl : (u ++ W).length = L := Found.Pnp2673.tr_inj _ _ (Found.Pnp2656.beqL_eq _ _ (Found.Pnp2665.and_r (Found.Pnp2665.and_l hb)))
    have ha := (Found.Pnp2673.agree_right f (u ++ W) ps).mp ((Found.Pnp2629.agree_all (u ++ W) _).mp (Found.Pnp2665.and_r hb))
    rw [hl] at hg ha
    exact ⟨W, hl, hg, ha⟩
  · have hvk : v.length = k := lcancel u.length _ _ ((Found.Pnp2557.len_app u v).symm.trans (hl.trans hk.symm))
    refine ⟨v, by rw [pk_pIn]; exact hvk, ?_⟩
    show Found.Pnp2451.chk pk pbody _ = true
    unfold Found.Pnp2451.chk
    rw [fET_enc, wR_enc, pk_pIn, pbody_val, Found.Pnp2673.pB_bit, hl, hq.1, Found.Pnp2654.beqL_self,
      (Found.Pnp2629.agree_all (u ++ v) _).mpr ((Found.Pnp2673.agree_right f (u ++ v) ps).mpr (by rw [hl]; exact hq.2)),
      Nat.ble_eq_true_of_le (by rw [hvk]; exact len_pIn n L _ u k), Nat.ble_eq_true_of_le (Nat.le_of_eq hvk.symm),
      Nat.ble_eq_true_of_le (Nat.le_of_eq hvk)]
    rfl

end Found.Pnp2761

#print axioms Found.Pnp2761.cf_pbody
#print axioms Found.Pnp2761.np_PrefL
#print axioms Found.Pnp2761.pbody_val
#print axioms Found.Pnp2761.pk_pIn
#print axioms Found.Pnp2761.lcancel
#print axioms Found.Pnp2761.len_pIn
#print axioms Found.Pnp2761.pref_iff

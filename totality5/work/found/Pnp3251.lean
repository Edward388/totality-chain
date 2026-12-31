/-
  T330 piece 3251. found/Pnp3251 -- chain 3, step C3-7 s4 (TLA9f-18s-10): the front term frontT has bounded values at
  the width WF X = WT X X X X X + cSN X X + cSU X X + (6 X + 2). The seed search is bounded by vb_seedI (Pnp3247), the
  candidates vecs E' n' are good (allG_vecs), the ng term by vb_ngT (Pnp3242), the seed table by vb_seedEF (Pnp3250)
  raised to WF by vb_mono (Pnp3248), and the let-chain by vb_frontG (Pnp3249) (vb_frontT).
    * WF, le_WF, allG_of, vb_frontT.
  CIC dependence: none.
-/
import found.Pnp3250
import found.Pnp3247
namespace Found.Pnp3251
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2999 (cvN_le)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3007 (allBB)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL len_mulL)
open Found.Pnp3070 (SFd)
open Found.Pnp3128 (AllL len_vecs vecsT den_vecsT)
open Found.Pnp3159 (le3)
open Found.Pnp3202 (allBB_vecs vb_vecsT)
open Found.Pnp3209 (Wsd w_h8 w_h3 w_hW w_hP w_hS w_hE)
open Found.Pnp3212 (vb_var var_le)
open Found.Pnp3215 (Mz_le_W)
open Found.Pnp3218 (WT le_WT w_hLL w_hPN w_hQQ w_hQL)
open Found.Pnp3225 (seedE)
open Found.Pnp3240 (GI hvF env7 envF G8 env8 ngE frontT)
open Found.Pnp3244 (cSN)
open Found.Pnp3245 (cSU)
open Found.Pnp3247 (AllG GoodC vb_seedI)
open LibAccQElems (vecs)

def WF (X : Nat) : Nat := WT X X X X X + (cSN X X + (cSU X X + (6 * X + 2)))

theorem le_WF {X a : Nat} (h : a <= WT X X X X X) : a <= WF X := Nat.le_trans h (Nat.le_add_right _ _)

theorem allG_of (q X e n : Nat) (hn : n + 1 <= X) (hK : Nat.le (Nat.pow e n) X) :
    forall V : List (List Nat), AllL n V -> allBB q n V -> AllG (GoodC q X e X) V
  | [], _, _ => True.intro
  | _ :: V, hl, hb => ⟨⟨hb.1.1, hl.1 ▸ hn, hl.1 ▸ hK⟩, allG_of q X e n hn hK V hl.2 hb.2⟩

/-- **the front term has bounded values.** -/
theorem vb_frontT (q g0 X : Nat) (g : List Nat) (r : Env GI)
    (hcr : (cV (envCode r)).length <= X) (hc8 : (cV (envCode (env8 r))).length <= X)
    (hX : (cV (envCode (envF q r))).length <= X) (hg : (hvF r).2 = g0 :: g)
    (hp : r.get (.s .z) = q + 1) (hn' : r.get (.s (.s .z)) = g.length + 1)
    (hAA : q + q * q <= X) (hq2 : q + q <= X) (hq1 : Nat.lt (q + 1) X)
    (hDM : g.length + 1 <= X) (hN2 : g.length + 1 + (g.length + 1) + 1 <= X) (hDN : g.length + 1 + 1 <= X)
    (hEB : allB q (r.get .z)) (hE1 : 1 <= (r.get .z).length) (hEN : (r.get .z).length <= X)
    (hEK : Nat.le (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) X) (hX1 : 1 <= Nat.pow (r.get .z).length (r.get (.s (.s .z))))
    (hXX : Nat.le (Nat.mul (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (Nat.pow (r.get .z).length (r.get (.s (.s .z))))) X)
    (hK : Nat.le (Nat.pow (Nat.mul (Nat.pow (r.get .z).length (r.get (.s (.s .z)))) (Nat.pow (r.get .z).length (r.get (.s (.s .z)))))
      (r.get (.s (.s (.s (.s (.s .z))))))) X)
    (htT : Nat.le (r.get (.s (.s (.s (.s (.s .z)))))) X) (hnM : Nat.le (r.get (.s (.s (.s (.s .z))))) X)
    (hgB : allB q (g0 :: g)) :
    VB (WF X) frontT r := by
  have h8 : 8 <= WF X := le_WF (le_WT (w_h8 X X X X X))
  have h3 : 3 * (6 * X + 2) + 2 <= WF X := le_WF (le_WT (w_h3 X X X X X))
  have hW : cL X X + cL X X + 2 + (6 * X + 2) <= WF X := le_WF (le_WT (w_hW X X X X X))
  have hM : 6 * X + 2 <= WF X := le3 (6 * X + 2) (WF X) h3
  have hcL : cL X X <= WF X := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have hSN : cSN X X <= WF X := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hSU : cSU X X <= WF X := Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_left _ (cSN X X)) (Nat.le_add_left _ _))
  have hNV : 6 * X + 2 <= WF X := Nat.le_trans (Nat.le_add_left _ (cSU X X))
    (Nat.le_trans (Nat.le_add_left _ (cSN X X)) (Nat.le_add_left _ _))
  have hXW : X <= WF X := le_WF (le_WT (Mz_le_W X X X X X))
  have hqX : q <= X := Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt hq1)
  have hrW : (cV (envCode r)).length <= WF X := Nat.le_trans hcr hXW
  have hn1 : Nat.succ (r.get (.s (.s .z))) <= X := Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ hn')) hDN
  -- the candidate list
  have vE : VB (WF X) (G := GI) (.var .z) r := vb_var _ r _ hrW
  have vn : VB (WF X) (G := GI) (.var (.s (.s .z))) r := vb_var _ r _ hrW
  have vl : VB (WF X) (vecsT (G := GI) (.var .z) (.var (.s (.s .z)))) r :=
    vb_vecsT X X X (WF X) hM hcL (le_WF (w_hLL X X X X X))
      (le_WF (w_hPN X X X X X)) (le_WF (w_hQQ X X X X X)) (le_WF (w_hQL X X X X X))
      (.var .z) (.var (.s (.s .z))) r vE vn (allB_mono q X hqX _ hEB) hE1 hEN (Nat.le_trans (Nat.le_succ _) hn1) hEK
  have vS := vb_seedI q X X X (WF X) h8 h3 hW (le_WF (le_WT (w_hP X X X X X))) (le_WF (le_WT (w_hS X X X X X)))
    hSN hSU hAA hq2 hq1 hNV (le_WF (w_hLL X X X X X)) (le_WF (w_hPN X X X X X)) (le_WF (w_hQQ X X X X X))
    (le_WF (w_hQL X X X X X)) (le_WF (le_WT (w_hE X X X X X)))
    (G := GI) (.var .z) (.var (.s .z)) (vecsT (.var .z) (.var (.s (.s .z)))) .nil r vE (vb_var _ r _ hrW) vl
    (Nat.le_trans (codeL X X [] True.intro (Nat.zero_le X)) hcL) hp hEB hE1 hEN
    ⟨True.intro, Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hn1, Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hn1⟩
    (Eq.mpr (congrArg (AllG (GoodC q X (r.get .z).length X)) (den_vecsT (.var .z) (.var (.s (.s .z))) r))
      (allG_of q X _ _ hn1 hEK _ (len_vecs _ _) (allBB_vecs q _ hEB _)))
  -- the ng term
  have h8W : (cV (envCode (env8 r))).length <= WF X := Nat.le_trans hc8 hXW
  have vmb : VB (WF X) (G := G8) (.snd (.var (.s (.s (.s (.s (.s (.s (.s .z))))))))) (env8 r) :=
    ⟨Nat.le_trans (Nat.le_of_eq (congrArg (fun l => (cV (vc (.list .nat) l)).length) hg))
      (Nat.le_trans (codeL X X _ (allB_mono q X hqX _ hgB) (Nat.le_trans (Nat.le_succ _) hDN)) hcL), vb_var _ _ _ h8W⟩
  have hxc : forall x, List.Mem x (g0 :: g) -> Nat.mul x q <= X := fun x hx =>
    Nat.le_trans (Nat.mul_le_mul_right q (Found.Pnp3244.mem_allB q x _ hgB hx)) (Nat.le_trans (Nat.le_add_left _ _) hAA)
  have vng : VB (WF X) ngE (env8 r) :=
    Found.Pnp3242.vb_ngT X X (WF X) h8 h3 hW _ _ (env8 r) q vmb (vb_var _ _ _ h8W) hp hq1
      (Eq.mpr (congrArg (allB X) hg) (allB_mono q X hqX _ hgB))
      (Eq.mpr (congrArg (fun l : List Nat => l.length <= X) hg) (Nat.le_trans (Nat.le_succ _) hDN))
      (fun x hx => hxc x (hg ▸ hx))
      (Eq.mpr (congrArg (fun l => allB X (mulL q l)) hg) (Found.Pnp3163.allB_mulL X q _ hxc))
      (Eq.mpr (congrArg (fun l : List Nat => (mulL q l).length <= X) hg)
        (Nat.le_trans (Nat.le_of_eq (len_mulL q _)) (Nat.le_trans (Nat.le_succ _) hDN)))
  have vtm := Found.Pnp3248.vb_mono _ (WF X) (Nat.le_add_right _ _) seedE (envF q r)
    (Found.Pnp3250.vb_seedEF q g0 X g r hX hg hp hn' hAA hq2 hq1 hDM hN2 hDN hEB hE1 hEN hEK hX1 hXX hK htT hnM)
  exact Found.Pnp3249.vb_frontG (WF X) seedE q r hp vS (fun t v => Nat.le_trans (var_le r v) hrW) vng vtm

end Found.Pnp3251

#print axioms Found.Pnp3251.le_WF
#print axioms Found.Pnp3251.allG_of
#print axioms Found.Pnp3251.vb_frontT

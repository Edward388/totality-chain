/-
  T330 piece 3374. found/Pnp3374 -- H67 route (i), near-linear decider, step (c4a): the small threshold query.
  ans_local (Pnp3370) says that a candidate's answer for seed m needs only the pair list P of the chosen points and
  the candidate. Here the threshold query of Pnp3117 is run on a small input: the threshold hh in unary, a context
  ctx a1 .. a5 (tr K) of Pnp3122 and the coded seed words (DS). qsS maps the per-word program wrapW of Pnp3125 over the
  words after the threshold, so under NPinP (a theorem hypothesis, never an axiom) the threshold query is one program
  on DS (cf_thrS). At the context ctxP built from P (no table) the per-word string is hQP (hW_hQP), so at the input
  enc (tr hh) (enc (ctxP n L l m P) (enc (cList (g m)) [])) the query's value is the answer ansP of Pnp3370 (ans_thrS).
  The input length depends only on P, the seed words and the parameters, not on the table.
    * DS, qsS, hhS, cf_qsS, cf_hhS, rm_qsS, cf_thrS, thrS_val, ctxP, hW_hQP, mapL_hQP, ans_thrS, ds_of.
  CIC dependence: none.
-/
import found.Pnp3370
import found.Pnp3175
namespace Found.Pnp3374
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp1001 (mapR)
open Found.Pnp3125 (wrapW cf_mapW)
open Found.Pnp3149 (rm_wrapW)
open Found.Pnp3151 (mapW_cl rm_ans)
open Found.Pnp3035 (NPinP)
open Found.Pnp3122 (ctx hW hW_val)
open Found.Owf304 (popc)
open Found.Pnp2676 (HitL)
open Found.Pnp3037 (mapB)
open LibAccFqRounds (mapL)

/-- small threshold inputs: a unary threshold, a context and coded seed words. -/
def DS (z : List Bool) : Prop :=
  Exists fun hh : Nat => Exists fun a1 => Exists fun a2 => Exists fun a3 => Exists fun a4 => Exists fun a5 =>
    Exists fun K : Nat => Exists fun ws : List (List Bool) =>
      z = enc (tr hh) (enc (ctx a1 a2 a3 a4 a5 (tr K)) (enc (cList (fun x => x) ws) []))

/-- the per-word strings of a small input. -/
def qsS (z : List Bool) : List Bool := enc [] (enc (mapR wrapW [] (sET z)) [])

/-- the threshold of a small input. -/
def hhS (z : List Bool) : Nat := (fET z).length

theorem cf_qsS : CompF DS qsS := by
  have cI : CompF DS sET := cf_mono _ _ sET cf_sET (fun _ _ => True.intro)
  have cM : CompF DS (fun z => mapR wrapW [] (sET z)) :=
    cf_comp DS _ sET (mapR wrapW []) cI (cf_mapW (.add (.add .x .x) (.add .x .x))) (fun z hz => by
      have ⟨_, a1, a2, a3, a4, a5, K, ws, e⟩ := hz
      subst e
      show Found.Pnp1001.RM Found.Pnp3122.Ctx Found.Pnp3125.CtxOK wrapW _ (sET (enc _ _))
      rw [sET_enc]
      exact rm_wrapW a1 a2 a3 a4 a5 K ws)
  exact cf_cons2 DS _ _ (Found.Owf222.cf_nil _) (cf_cons2 DS _ _ cM (Found.Owf222.cf_nil _))

theorem cf_hhS : CompF DS (fun z => tr (hhS z)) :=
  cf_ext DS fET (fun z => tr (hhS z)) (cf_mono _ _ fET cf_fET (fun _ _ => True.intro)) (fun z hz => by
    have ⟨hh, a1, a2, a3, a4, a5, K, ws, e⟩ := hz
    subst e
    show tr (fET (enc (tr hh) _)).length = fET (enc (tr hh) _)
    rw [fET_enc, tr_len])

theorem rm_qsS (z : List Bool) (hz : DS z) :
    Found.Pnp1001.RM Found.Pnp267.T (fun _ => True) (Found.Pnp3037.ansH Found.Pnp3117.qx) (.c 1) (qsS z) := by
  have ⟨hh, a1, a2, a3, a4, a5, K, ws, e⟩ := hz
  subst e
  show Found.Pnp1001.RM Found.Pnp267.T (fun _ => True) (Found.Pnp3037.ansH Found.Pnp3117.qx) (.c 1)
    (enc [] (enc (mapR wrapW [] (sET (enc (tr hh) _))) []))
  rw [sET_enc, mapW_cl]
  exact rm_ans _

/-- **the small threshold query is one program under NPinP.** -/
theorem cf_thrS (hp : NPinP) : CompF DS (Found.Pnp3115.qT (Found.Pnp3117.thrQ qsS hhS)) :=
  Found.Pnp3117.cf_qT_thr hp DS qsS hhS (.c 1) cf_qsS cf_hhS rm_qsS

theorem thrS_val (hh : Nat) (c : List Bool) (ws : List (List Bool)) :
    Found.Pnp3117.thrQ qsS hhS (enc (tr hh) (enc c (enc (cList (fun x => x) ws) []))) =
      Nat.ble hh (popc (mapB HitL (mapL (fun x => hW (enc c (enc x []))) ws))) := by
  have hq : qsS (enc (tr hh) (enc c (enc (cList (fun x => x) ws) []))) =
      enc [] (enc (cList (fun x => x) (mapL (fun x => hW (enc c (enc x []))) ws)) []) := by
    show enc [] (enc (mapR wrapW [] (sET (enc (tr hh) (enc c (enc (cList (fun x => x) ws) []))))) []) = _
    rw [sET_enc, mapW_cl]
  have hv := Found.Pnp3117.thrQ_val qsS hhS _ [] _ hq
  have hH : hhS (enc (tr hh) (enc c (enc (cList (fun x => x) ws) []))) = hh := by
    show (fET (enc (tr hh) _)).length = hh
    rw [fET_enc, tr_len]
  rw [hH] at hv
  exact hv

/-- the context of seed m built from the pair list P alone. -/
def ctxP (n L l m : Nat) (P : List (Prod (List Bool) Bool)) : List Bool :=
  ctx (tr (l * L)) (tr l) (enc (tr (n + 1)) (enc (tr L) (enc (tr P.length) (Found.Pnp2629.pchain P))))
    (false :: Found.Pnp2654.zs (l * L)) (tr m) (tr (m * (l * L + 1)))

theorem hW_hQP (n L l m : Nat) (P : List (Prod (List Bool) Bool)) (z : List Bool) :
    hW (enc (ctxP n L l m P) (enc z [])) = Found.Pnp3370.hQP n L l m P z := by
  unfold ctxP
  rw [hW_val]
  rfl

theorem mapL_hQP (n L l m : Nat) (P : List (Prod (List Bool) Bool)) : forall ws : List (List Bool),
    mapL (fun x => hW (enc (ctxP n L l m P) (enc x []))) ws = Found.Pnp3370.hQsP n L l m P ws
  | [] => rfl
  | z :: ws => by
    show hW (enc (ctxP n L l m P) (enc z [])) :: mapL (fun x => hW (enc (ctxP n L l m P) (enc x []))) ws = _
    rw [hW_hQP, mapL_hQP n L l m P ws]
    rfl

/-- **the answer ansP is the small threshold query at the pair-list context.** -/
theorem ans_thrS (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (m : Nat)
    (hm : m + 1 <= M) :
    Found.Pnp3370.ansP n L l M hh g P m =
      Found.Pnp3117.thrQ qsS hhS (enc (tr hh) (enc (ctxP n L l m P) (enc (cList (fun x => x) (g m)) []))) := by
  rw [thrS_val, mapL_hQP]
  unfold Found.Pnp3370.ansP
  rw [Nat.ble_eq_true_of_le hm]
  rfl

theorem ds_of (n L l m hh : Nat) (P : List (Prod (List Bool) Bool)) (ws : List (List Bool)) :
    DS (enc (tr hh) (enc (ctxP n L l m P) (enc (cList (fun x => x) ws) []))) :=
  ⟨hh, _, _, _, _, _, _, ws, rfl⟩

end Found.Pnp3374

#print axioms Found.Pnp3374.cf_qsS
#print axioms Found.Pnp3374.cf_hhS
#print axioms Found.Pnp3374.rm_qsS
#print axioms Found.Pnp3374.cf_thrS
#print axioms Found.Pnp3374.thrS_val
#print axioms Found.Pnp3374.hW_hQP
#print axioms Found.Pnp3374.mapL_hQP
#print axioms Found.Pnp3374.ans_thrS
#print axioms Found.Pnp3374.ds_of

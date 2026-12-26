/-
  T330 piece 3162. found/Pnp3162 -- H67 route (i), MagU piece MU3c-28b-6m: the round query with the context readers.
  Round inputs whose seed read gR is a coded list (RG) carry the round query with the readers gR, hR of Pnp3160: under
  NPinP (a theorem hypothesis, never an axiom) it is one program there (cf_roundQG), and so is the loop query after the
  rearrangement reG (cf_qLG). With the context ctxG hh gs rest whose seed table gs lists the codes of g m for m < M,
  the loop with this query computes the hitZ rounds of Pnp2685 (loop_qLG): the reader hypotheses of loop_qL (Pnp3158)
  are discharged by gR_val and hR_val.
    * RG, cf_qsFG, cf_roundQG, cf_qLG, loop_qLG.
  CIC dependence: none.
-/
import found.Pnp3160
import found.Pnp3158
namespace Found.Pnp3162
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp9 (pow2)
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp1001 (mapR)
open Found.Pnp3125 (wrapW cf_mapW)
open Found.Pnp3139 (stQ)
open Found.Pnp3147 (QIn ctxF cf_ctxF)
open Found.Pnp3149 (qsF qIn rm_wrapW)
open Found.Pnp3151 (mapW_cl rm_ans)
open Found.Pnp3035 (NPinP)
open Found.Pnp3160 (gR hR cf_gR cf_hR ctxG selS gR_val hR_val)
open Found.Pnp2636 (amin)
open Found.Pnp2638 (iterP)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR ptOf)
open Found.Pnp3069 (st)
open Found.Pnp3076 (decC)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL ptL)
open Found.Pnp3111 (qfL)
open Found.Pnp3112 (seedL)
open Found.Pnp2655 (allIn)
open LibAccFqRounds (mapL)

/-- round inputs whose seed read is a coded list. -/
def RG (z : List Bool) : Prop := QIn z /\ Exists fun ws : List (List Bool) => gR z = cList (fun y => y) ws

theorem cf_qsFG : CompF RG (qsF gR) := by
  have cI : CompF RG (qIn gR) :=
    cf_cons2 RG _ _ (cf_mono _ _ _ cf_ctxF (fun _ h => h.1))
      (cf_cons2 RG _ _ (cf_mono _ _ _ cf_gR (fun _ h => h.1)) (Found.Owf222.cf_nil _))
  have cM : CompF RG (fun z => mapR wrapW [] (qIn gR z)) :=
    cf_comp RG _ (qIn gR) (mapR wrapW []) cI (cf_mapW (.add (.add .x .x) (.add .x .x))) (fun z hz => by
      have ⟨ws, e⟩ := hz.2
      show Found.Pnp1001.RM Found.Pnp3122.Ctx Found.Pnp3125.CtxOK wrapW _ (enc (ctxF z) (enc (gR z) []))
      rw [e]
      exact rm_wrapW _ _ _ _ _ _ ws)
  exact cf_cons2 RG _ _ (Found.Owf222.cf_nil _) (cf_cons2 RG _ _ cM (Found.Owf222.cf_nil _))

/-- **the round query with the context readers is one program under NPinP.** -/
theorem cf_roundQG (hp : NPinP) : CompF RG (Found.Pnp3115.qT (Found.Pnp3117.thrQ (qsF gR) hR)) :=
  Found.Pnp3117.cf_qT_thr hp RG (qsF gR) hR (.c 1) cf_qsFG (cf_mono _ _ _ cf_hR (fun _ h => h.1)) (fun z hz => by
    have ⟨ws, e⟩ := hz.2
    have hv : qsF gR z = enc [] (enc (cList (fun x => x) (mapL (fun x => Found.Pnp3122.hW (enc (ctxF z) (enc x []))) ws)) []) := by
      show enc [] (enc (mapR wrapW [] (enc (ctxF z) (enc (gR z) []))) []) = _
      rw [e, mapW_cl]
    rw [hv]
    exact rm_ans _)

/-- **the loop query with the context readers is one program under NPinP.** -/
theorem cf_qLG (hp : NPinP) : CompF (fun z => RG (Found.Pnp3156.reG z)) (Found.Pnp3156.qL gR hR) :=
  cf_comp (fun z => RG (Found.Pnp3156.reG z)) RG Found.Pnp3156.reG _
    (cf_mono _ _ Found.Pnp3156.reG Found.Pnp3156.cf_reG (fun _ _ => True.intro)) (cf_roundQG hp) (fun _ h => h)

/-- **the loop with the context readers computes the hitZ rounds.** -/
theorem loop_qLG (g : Nat -> List (List Bool)) (n L l M c hh : Nat) (gs : List (List Bool)) (rest T d : List Bool)
    (pts : List (List Bool)) (hne : pts ≠ [])
    (hlen : forall y, List.Mem y pts -> pow2 y.length = T.length)
    (hval : forall y, List.Mem y pts -> Found.Owf295.val y < T.length)
    (hMg : M <= gs.length) (hsel : forall m, m < M -> selS gs m = cList (fun x => x) (g m))
    (hgl : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (j : Nat) :
    revL (decC (CT (.list (.list .bool))) (ptOf (iterL (stepR (Fr2 (qfL (Found.Pnp3156.qL gR hR)) (ptL (P := .list .bool) (fun y => y)))) j
      (st (cList (fun x => x) (seedL tr M)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))) (enc (cList (fun x => x) pts) [])
        (cV (vc (CT (.list (.list .bool))) (((0 : Nat), []) : Ty.D (CT (.list (.list .bool)))))))))).2 =
      iterP (fun ps => amin (Found.Pnp2685.ctrH n L l M c hh (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) g ps) d pts) j [] :=
  Found.Pnp3158.loop_qL gR hR g n L l M c hh (ctxG hh gs rest) T d pts hne hlen hval
    (fun ps _ y' _ m hm => (gR_val m n L l hh gs rest y' T ps (Nat.lt_of_lt_of_le hm hMg)).trans (hsel m hm))
    hgl (fun ps _ y' _ m _ => hR_val m n L l hh gs rest y' T ps) j

end Found.Pnp3162

#print axioms Found.Pnp3162.cf_qsFG
#print axioms Found.Pnp3162.cf_roundQG
#print axioms Found.Pnp3162.cf_qLG
#print axioms Found.Pnp3162.loop_qLG

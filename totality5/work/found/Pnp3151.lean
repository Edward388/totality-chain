/-
  T330 piece 3151. found/Pnp3151 -- H67 route (i), MagU piece MU3c-28b-6g: one decider round query by one program.
  The word program's output is always an encoded list (catW, mapW_cl), so the round query list qsF (Pnp3149) has the
  shape enc [] (enc (cList id ws) []) on every round input (qs_cl), where the answer map's list condition RM holds with
  bound 1 (rm_ans). Plugging qsF into the threshold program of Pnp3117 gives, under NPinP (a theorem hypothesis, never
  an axiom) and a computable threshold hhF, one program for the round query qT (thrQ qsF hhF) (cf_roundQ). At a round
  input whose seed word list is g m its threshold is window 4's round answer ansH n L l M hh f g ps y m (round_val).
    * catW, mapW_cl, qs_cl, rm_ans, cf_roundQ, round_val.
  CIC dependence: none.
-/
import found.Pnp3149
import found.Pnp3117
import found.Pnp3119
namespace Found.Pnp3151
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF)
open Found.Pnp1001 (mapR catM RM mapR_val)
open Found.Pnp3122 (hW)
open Found.Pnp3125 (wrapW)
open Found.Pnp3139 (stQ)
open Found.Pnp3147 (QIn)
open Found.Pnp3149 (qsF qIn cf_qsF qsF_val)
open Found.Pnp3035 (NPinP)
open LibAccFqRounds (mapL)

theorem catW (c : List Bool) : forall ws : List (List Bool),
    catM (fun x => wrapW (enc c (enc x []))) ws = cList (fun x => x) (mapL (fun x => hW (enc c (enc x []))) ws)
  | [] => rfl
  | z :: ws => by
    show enc (hW (enc c (enc z []))) [] ++ catM (fun x => wrapW (enc c (enc x []))) ws =
      enc (hW (enc c (enc z []))) (cList (fun x => x) (mapL (fun x => hW (enc c (enc x []))) ws))
    rw [catW c ws, Found.Owf318.enc_app]

theorem mapW_cl (c : List Bool) (ws : List (List Bool)) :
    mapR wrapW [] (enc c (enc (cList (fun x => x) ws) [])) = cList (fun x => x) (mapL (fun x => hW (enc c (enc x []))) ws) :=
  (mapR_val wrapW [] c ws).trans (catW c ws)

section
variable (gF : List Bool -> List Bool) (hg : forall z, QIn z -> Exists fun ws : List (List Bool) => gF z = cList (fun y => y) ws)

include hg in
theorem qs_cl (z : List Bool) (hz : QIn z) :
    Exists fun vs : List (List Bool) => qsF gF z = enc [] (enc (cList (fun x => x) vs) []) := by
  have ⟨ws, e⟩ := hg z hz
  refine ⟨mapL (fun x => hW (enc (Found.Pnp3147.ctxF z) (enc x []))) ws, ?_⟩
  show enc [] (enc (mapR wrapW [] (enc (Found.Pnp3147.ctxF z) (enc (gF z) []))) []) = _
  rw [e, mapW_cl]

end

theorem rm_ans (vs : List (List Bool)) :
    RM Found.Pnp267.T (fun _ => True) (Found.Pnp3037.ansH Found.Pnp3117.qx) (.c 1) (enc [] (enc (cList (fun x => x) vs) [])) :=
  ⟨[], vs, rfl, True.intro, fun _ _ => True.intro, fun _ _ => Nat.le_refl 1⟩

/-- **one decider round query by one program under NPinP.** -/
theorem cf_roundQ (hp : NPinP) (gF : List Bool -> List Bool) (cg : CompF QIn gF)
    (hg : forall z, QIn z -> Exists fun ws : List (List Bool) => gF z = cList (fun y => y) ws)
    (hhF : List Bool -> Nat) (chh : CompF QIn (fun z => tr (hhF z))) :
    CompF QIn (Found.Pnp3115.qT (Found.Pnp3117.thrQ (qsF gF) hhF)) :=
  Found.Pnp3117.cf_qT_thr hp QIn (qsF gF) hhF (.c 1) (cf_qsF gF cg hg) chh (fun z hz => by
    have ⟨vs, e⟩ := qs_cl gF hg z hz
    rw [e]
    exact rm_ans vs)

/-- **its threshold at a round input is window 4's round answer.** -/
theorem round_val (gF : List Bool -> List Bool) (g : Nat -> List (List Bool)) (hhF : List Bool -> Nat)
    (m n L l M hh : Nat) (c'' y T : List Bool) (ps : List (List Bool))
    (hL : Found.Pnp3129.LenT T.length (ps ++ [y])) (hI : Found.Pnp3127.InT T (ps ++ [y]))
    (hgv : gF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = cList (fun x => x) (g m))
    (hm : m + 1 <= M) (hgl : forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (hh' : hhF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = hh) :
    Found.Pnp3117.thrQ (qsF gF) hhF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) =
      Found.Pnp3114.ansH n L l M hh (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) g ps y m :=
  Found.Pnp3119.thrQ_ansH n L l M hh m _ g ps y (qsF gF) hhF _ [] hm hgl
    (qsF_val gF g m n L l c'' y T ps hL hI hgv) hh'

end Found.Pnp3151

#print axioms Found.Pnp3151.catW
#print axioms Found.Pnp3151.mapW_cl
#print axioms Found.Pnp3151.qs_cl
#print axioms Found.Pnp3151.rm_ans
#print axioms Found.Pnp3151.cf_roundQ
#print axioms Found.Pnp3151.round_val

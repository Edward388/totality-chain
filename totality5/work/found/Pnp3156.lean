/-
  T330 piece 3156. found/Pnp3156 -- H67 route (i), MagU piece MU3c-28b-6i: the round query in the loop's query shape.
  The loop of Pnp3114 (loop_ctrH) asks q on elements enc (enc (enc P cR) y') (enc s []), with the newest-first point
  code P = cV (revL ps) before the loop context cR. reG rearranges such an element into enc s (enc y' (enc cR (enc P [])));
  when cR = enc T c' and s = tr m this is the round input enc (tr m) (stQ y' T c' ps) (reG_val). The loop query
  qL := qT (thrQ qsF hhF) after reG is one program under NPinP (cf_qL; a theorem hypothesis, never an axiom), and its
  HitL answer at a round element is window 4's round answer ansH (hq_round), the form of the hypothesis hq of loop_ctrH
  at the points the loop visits.
    * reG, cf_reG, reG_val, qL, cf_qL, hq_round.
  CIC dependence: none.
-/
import found.Pnp3153
import found.Pnp3114
namespace Found.Pnp3156
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3127 (cf_c)
open Found.Pnp3139 (stQ)
open Found.Pnp3147 (QIn)
open Found.Pnp3149 (qsF)
open Found.Pnp3035 (NPinP)

/-- rearrange a loop query element enc (enc (enc P cR) y') (enc s []) into enc s (enc y' (enc cR (enc P []))). -/
def reG (z : List Bool) : List Bool :=
  enc (fET (sET z)) (enc (sET (fET z)) (enc (sET (fET (fET z))) (enc (fET (fET (fET z))) [])))

theorem cf_reG : CompF (fun _ => True) reG :=
  cf_cons2 _ _ _ (cf_c sET fET cf_sET cf_fET)
    (cf_cons2 _ _ _ (cf_c fET sET cf_fET cf_sET)
      (cf_cons2 _ _ _ (cf_c (fun z => fET (fET z)) sET (cf_c fET fET cf_fET cf_fET) cf_sET)
        (cf_cons2 _ _ _ (cf_c (fun z => fET (fET z)) fET (cf_c fET fET cf_fET cf_fET) cf_fET) (Found.Owf222.cf_nil _))))

theorem reG_val (T c' y' : List Bool) (ps : List (List Bool)) (m : Nat) :
    reG (enc (enc (enc (Found.Pnp2965.cV (Found.Pnp2968.vc (.list (.list .bool)) (Found.Pnp3108.revL ps))) (enc T c')) y')
      (enc (tr m) [])) = enc (tr m) (stQ y' T c' ps) := by
  unfold reG
  rw [sET_enc, fET_enc, fET_enc, sET_enc, fET_enc, sET_enc, fET_enc]
  rfl

/-- the loop query: the round threshold query after the rearrangement. -/
def qL (gF : List Bool -> List Bool) (hhF : List Bool -> Nat) (z : List Bool) : List Bool :=
  Found.Pnp3115.qT (Found.Pnp3117.thrQ (qsF gF) hhF) (reG z)

/-- **the loop query is one program under NPinP.** -/
theorem cf_qL (hp : NPinP) (gF : List Bool -> List Bool) (cg : CompF QIn gF)
    (hg : forall z, QIn z -> Exists fun ws : List (List Bool) => gF z = cList (fun y => y) ws)
    (hhF : List Bool -> Nat) (chh : CompF QIn (fun z => tr (hhF z))) :
    CompF (fun z => QIn (reG z)) (qL gF hhF) :=
  cf_comp (fun z => QIn (reG z)) QIn reG _ (Found.Owf219.cf_mono _ _ reG cf_reG (fun _ _ => True.intro))
    (Found.Pnp3151.cf_roundQ hp gF cg hg hhF chh) (fun _ h => h)

/-- **at a round element, the HitL answer of the loop query is window 4's round answer.** -/
theorem hq_round (gF : List Bool -> List Bool) (g : Nat -> List (List Bool)) (hhF : List Bool -> Nat)
    (m n L l M hh : Nat) (c'' y T : List Bool) (ps : List (List Bool))
    (hL : Found.Pnp3129.LenT T.length (ps ++ [y])) (hI : Found.Pnp3127.InT T (ps ++ [y]))
    (hgv : gF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = cList (fun x => x) (g m))
    (hm : m + 1 <= M) (hgl : forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (hh' : hhF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = hh) :
    Found.Pnp2676.HitL (qL gF hhF (enc (enc (enc (Found.Pnp2965.cV (Found.Pnp2968.vc (.list (.list .bool)) (Found.Pnp3108.revL ps)))
      (enc T (enc (tr n) (enc (tr L) (enc (tr l) c''))))) y) (enc (tr m) []))) =
      Found.Pnp3114.ansH n L l M hh (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) g ps y m := by
  unfold qL
  rw [Found.Pnp3115.hit_qT, reG_val]
  exact Found.Pnp3151.round_val gF g hhF m n L l M hh c'' y T ps hL hI hgv hm hgl hh'

end Found.Pnp3156

#print axioms Found.Pnp3156.cf_reG
#print axioms Found.Pnp3156.reG_val
#print axioms Found.Pnp3156.cf_qL
#print axioms Found.Pnp3156.hq_round

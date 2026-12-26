/-
  T330 piece 3153. found/Pnp3153 -- H67 route (i), MagU piece MU3c-28b-6h: the loop's query element to the round input.
  The answer map of the round loop (ansC, Pnp3056) asks qf on elements z = enc (enc c0 y') (enc s []) (context c0,
  candidate y', seed s). reF rearranges such an element into enc s (enc y' c0); when the context is
  c0 = enc (enc T c') (enc (cV (revL ps)) []) and the seed is tr m this is the round input
  enc (tr m) (stQ y' T c' ps) of Pnp3147 (reF_val). So the loop query qfR := qT (thrQ qsF hhF) after reF is one program
  under NPinP (cf_qfR, a theorem hypothesis, never an axiom), and at such an element its threshold is window 4's round
  answer (qfR_thr).
    * reF, cf_reF, reF_val, qfR, cf_qfR, qfR_thr.
  CIC dependence: none.
-/
import found.Pnp3151
namespace Found.Pnp3153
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

/-- rearrange a loop query element enc (enc c0 y') (enc s []) into enc s (enc y' c0). -/
def reF (z : List Bool) : List Bool := enc (fET (sET z)) (enc (sET (fET z)) (fET (fET z)))

theorem cf_reF : CompF (fun _ => True) reF :=
  cf_cons2 _ _ _ (cf_c sET fET cf_sET cf_fET)
    (cf_cons2 _ _ _ (cf_c fET sET cf_fET cf_sET) (cf_c fET fET cf_fET cf_fET))

theorem reF_val (T c' y' : List Bool) (ps : List (List Bool)) (m : Nat) :
    reF (enc (enc (enc (enc T c') (enc (Found.Pnp2965.cV (Found.Pnp2968.vc (.list (.list .bool)) (Found.Pnp3108.revL ps))) [])) y')
      (enc (tr m) [])) = enc (tr m) (stQ y' T c' ps) := by
  unfold reF
  rw [sET_enc, fET_enc, fET_enc, sET_enc, fET_enc]
  rfl

/-- the loop query: the round threshold query after the rearrangement. -/
def qfR (gF : List Bool -> List Bool) (hhF : List Bool -> Nat) (z : List Bool) : List Bool :=
  Found.Pnp3115.qT (Found.Pnp3117.thrQ (qsF gF) hhF) (reF z)

/-- **the loop query is one program under NPinP.** -/
theorem cf_qfR (hp : NPinP) (gF : List Bool -> List Bool) (cg : CompF QIn gF)
    (hg : forall z, QIn z -> Exists fun ws : List (List Bool) => gF z = cList (fun y => y) ws)
    (hhF : List Bool -> Nat) (chh : CompF QIn (fun z => tr (hhF z))) :
    CompF (fun z => QIn (reF z)) (qfR gF hhF) :=
  cf_comp (fun z => QIn (reF z)) QIn reF _ (Found.Owf219.cf_mono _ _ reF cf_reF (fun _ _ => True.intro))
    (Found.Pnp3151.cf_roundQ hp gF cg hg hhF chh) (fun _ h => h)

/-- **at a loop element with the round context, the threshold is window 4's round answer.** -/
theorem qfR_thr (gF : List Bool -> List Bool) (g : Nat -> List (List Bool)) (hhF : List Bool -> Nat)
    (m n L l M hh : Nat) (c'' y T : List Bool) (ps : List (List Bool))
    (hL : Found.Pnp3129.LenT T.length (ps ++ [y])) (hI : Found.Pnp3127.InT T (ps ++ [y]))
    (hgv : gF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = cList (fun x => x) (g m))
    (hm : m + 1 <= M) (hgl : forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (hh' : hhF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = hh) :
    Found.Pnp3117.thrQ (qsF gF) hhF (reF (enc (enc (enc (enc T (enc (tr n) (enc (tr L) (enc (tr l) c''))))
      (enc (Found.Pnp2965.cV (Found.Pnp2968.vc (.list (.list .bool)) (Found.Pnp3108.revL ps))) [])) y) (enc (tr m) []))) =
      Found.Pnp3114.ansH n L l M hh (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) g ps y m := by
  rw [reF_val]
  exact Found.Pnp3151.round_val gF g hhF m n L l M hh c'' y T ps hL hI hgv hm hgl hh'

end Found.Pnp3153

#print axioms Found.Pnp3153.cf_reF
#print axioms Found.Pnp3153.reF_val
#print axioms Found.Pnp3153.cf_qfR
#print axioms Found.Pnp3153.qfR_thr

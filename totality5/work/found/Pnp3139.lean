/-
  T330 piece 3139. found/Pnp3139 -- H67 route (i), MagU piece MU3c-28b-6d: the query pair chain of a round by one
  program. The round context carries the table first (c = enc T c'). On inputs enc y (enc (enc T c') (enc (cV (vc _
  (revL ps))) [])), feedF pairs T with the points in query order (ptsF, Pnp3137) and runs the pair program ppF
  (Pnp3131). When every point of ps ++ [y] has the padded length of T, feedF is one program (cf_feedF), and when every
  point also indexes inside T its value is the pair chain of the points with their table bits (feedF_val).
    * InQ, feedF, feed_in, cf_feedF, feedF_val.
  CIC dependence: none.
-/
import found.Pnp3137
namespace Found.Pnp3139
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3108 (revL)
open Found.Pnp3127 (cf_c InT)
open Found.Pnp3129 (LenT)
open Found.Pnp3131 (PP ppF cf_ppF ppF_val)
open Found.Pnp3137 (InP ptsF ptsF_val cf_ptsF)

/-- a round state. -/
def stQ (y T c' : List Bool) (ps : List (List Bool)) : List Bool :=
  enc y (enc (enc T c') (enc (Found.Pnp2965.cV (Found.Pnp2968.vc (.list (.list .bool)) (revL ps))) []))

/-- the inputs: a new point, a context that starts with the table, and the stored points, all of the table's
  padded length. -/
def InQ (z : List Bool) : Prop :=
  Exists fun y : List Bool => Exists fun T : List Bool => Exists fun c' : List Bool => Exists fun ps : List (List Bool) =>
    z = stQ y T c' ps /\ LenT T.length (ps ++ [y])

/-- the round query pair chain. -/
def feedF (z : List Bool) : List Bool := ppF (enc (fET (fET (sET z))) (enc (ptsF z) []))

theorem feed_in (y T c' : List Bool) (ps : List (List Bool)) :
    enc (fET (fET (sET (stQ y T c' ps)))) (enc (ptsF (stQ y T c' ps)) []) =
    enc T (enc (cList (fun x => x) (ps ++ [y])) []) := by
  unfold stQ
  rw [sET_enc, fET_enc, fET_enc, ptsF_val]

/-- **feedF is one program.** -/
theorem cf_feedF : CompF InQ feedF := by
  have cT : CompF InQ (fun z => fET (fET (sET z))) :=
    cf_mono _ _ _ (cf_c sET (fun z => fET (fET z)) cf_sET (cf_c fET fET cf_fET cf_fET)) (fun _ _ => True.intro)
  have cP : CompF InQ ptsF := cf_mono _ _ ptsF (cf_ptsF (fun _ => True)) (fun z hz => by
    match hz with
    | ⟨y, T, c', ps, e, _⟩ => exact ⟨y, enc T c', revL ps, e, True.intro⟩)
  have cE : CompF InQ (fun z => enc (ptsF z) []) := cf_cons2 InQ ptsF (fun _ => []) cP (Found.Owf222.cf_nil _)
  have cI : CompF InQ (fun z => enc (fET (fET (sET z))) (enc (ptsF z) [])) := cf_cons2 InQ _ _ cT cE
  exact cf_comp InQ PP _ ppF cI cf_ppF (fun z hz => by
    match hz with
    | ⟨y, T, c', ps, e, hL⟩ =>
      refine ⟨T, ps ++ [y], ?_, hL⟩
      rw [e]
      exact feed_in y T c' ps)

/-- **the value: the pair chain of the round points with their table bits.** -/
theorem feedF_val (y T c' : List Bool) (ps : List (List Bool)) (hL : LenT T.length (ps ++ [y])) (hI : InT T (ps ++ [y])) :
    feedF (stQ y T c' ps) =
      Found.Pnp2629.pchain (Found.Pnp2673.pairsOf (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) (ps ++ [y])) := by
  unfold feedF
  rw [feed_in]
  exact ppF_val T (ps ++ [y]) hL hI

end Found.Pnp3139

#print axioms Found.Pnp3139.feed_in
#print axioms Found.Pnp3139.cf_feedF
#print axioms Found.Pnp3139.feedF_val

/-
  T330 piece 3137. found/Pnp3137 -- H67 route (i), MagU piece MU3c-28b-6c: the round's points in query order by one
  program. On inputs enc y (enc c (enc (cV (vc (list (list bool)) l)) [])) with Cc c, ptsF reads the stored list back
  as plain strings (mapR ptE, Pnp3133), puts y in front and reverses (revCL, Pnp3135). For l = revL ps the value is
  cList id (ps ++ [y]) (ptsF_val), the points of the round oldest first with the new point last (revL_snoc), and ptsF
  is one program (cf_ptsF).
    * revL_app1, revL_revL, revL_snoc, InP, cf_ptsF, ptsF, ptsF_gen, ptsF_val.
  CIC dependence: none.
-/
import found.Pnp3135
namespace Found.Pnp3137
set_option autoImplicit false
open Found.Pnp3 (PE)
open Found.Pnp4 (enc)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3108 (revL)
open Found.Pnp1001 (RM mapR)
open Found.Pnp3133 (ptE decLL_val cf_decLL rm_decLL CL)
open Found.Pnp3135 (revCL revCL_val cf_revCL IsCL)
open Found.Pnp2968 (Ty)

theorem revL_app1 {X : Type} : forall (a : List X) (y : X), revL (a ++ [y]) = y :: revL a
  | [], _ => rfl
  | x :: a, y => by
    show revL (a ++ [y]) ++ [x] = y :: (revL a ++ [x])
    rw [revL_app1 a y]
    rfl

theorem revL_revL {X : Type} : forall a : List X, revL (revL a) = a
  | [] => rfl
  | x :: a => by
    show revL (revL a ++ [x]) = x :: a
    rw [revL_app1, revL_revL a]

theorem revL_snoc {X : Type} (ps : List X) (y : X) : revL (y :: revL ps) = ps ++ [y] := by
  show revL (revL ps) ++ [y] = ps ++ [y]
  rw [revL_revL]

/-- the inputs: a new point, a context and a stored point list. -/
def InP (Cc : List Bool -> Prop) (z : List Bool) : Prop :=
  Exists fun y : List Bool => Exists fun c : List Bool => Exists fun l : List (List Bool) =>
    z = enc y (enc c (enc (Found.Pnp2965.cV (Found.Pnp2968.vc (.list (.list .bool)) l)) [])) /\ Cc c

/-- the points in query order. -/
def ptsF (z : List Bool) : List Bool := revCL (enc (fET z) (mapR ptE [] (sET z)))

theorem ptsF_gen (y c : List Bool) (l : List (List Bool)) :
    ptsF (enc y (enc c (enc (Found.Pnp2965.cV (Found.Pnp2968.vc (.list (.list .bool)) l)) []))) =
      cList (fun x => x) (revL (y :: l)) := by
  unfold ptsF
  rw [fET_enc, sET_enc, decLL_val]
  exact revCL_val (y :: l)

/-- **the points of the round, oldest first, then the new point.** -/
theorem ptsF_val (y c : List Bool) (ps : List (List Bool)) :
    ptsF (enc y (enc c (enc (Found.Pnp2965.cV (Found.Pnp2968.vc (.list (.list .bool)) (revL ps))) []))) =
      cList (fun x => x) (ps ++ [y]) := by
  exact (ptsF_gen y c (revL ps)).trans (congrArg (cList (fun x => x)) (revL_snoc ps y))

/-- **ptsF is one program.** -/
theorem cf_ptsF (Cc : List Bool -> Prop) : CompF (InP Cc) ptsF := by
  have cS : CompF (InP Cc) (fun z => mapR ptE [] (sET z)) :=
    cf_comp (InP Cc) (RM CL Cc ptE (.add (.add .x .x) (.c 2))) sET (mapR ptE [])
      (cf_mono _ _ sET cf_sET (fun _ _ => True.intro)) (cf_decLL Cc _) (fun z hz => by
        match hz with
        | ⟨y, c, l, e, hc⟩ =>
          rw [e, sET_enc]
          exact rm_decLL Cc c l hc)
  have cE : CompF (InP Cc) (fun z => enc (fET z) (mapR ptE [] (sET z))) :=
    cf_cons2 (InP Cc) fET _ (cf_mono _ _ fET cf_fET (fun _ _ => True.intro)) cS
  exact cf_comp (InP Cc) IsCL _ revCL cE cf_revCL (fun z hz => by
    match hz with
    | ⟨y, c, l, e, _⟩ =>
      refine ⟨y :: l, ?_⟩
      rw [e, fET_enc, sET_enc, decLL_val]
      rfl)

end Found.Pnp3137

#print axioms Found.Pnp3137.revL_app1
#print axioms Found.Pnp3137.revL_revL
#print axioms Found.Pnp3137.revL_snoc
#print axioms Found.Pnp3137.ptsF_gen
#print axioms Found.Pnp3137.ptsF_val
#print axioms Found.Pnp3137.cf_ptsF

/-
  T330 piece 3381. found/Pnp3381 -- H67 route (i), near-linear decider, step (c4e): adding a pair to the shared context.
  The candidate of point y with bit b uses the pair list P ++ [(y, b)]. In the context cSP of Pnp3379 the pair list sits
  as the tail pchain P of the third part, after its length in unary. Adding the pair code enc y [b] means: one more true
  in the length, and the pair code appended at the end of the tail (pchain_snoc). The map addP does exactly this, using
  only field projections, a cons, and one append (cf_app of Owf219); so it is one program (cf_addP), and on a context
  and a pair code it gives the context of the longer pair list (addP_val).
    * appF, cf_appF, pchain_snoc, a3F, addP, cf_c3, cf_a3F, cf_addP, addP_val.
  CIC dependence: none.
-/
import found.Pnp3379
import found.Pnp2192
import found.Pnp3005
namespace Found.Pnp3381
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_pair cf_app IsE2 fE sE)
open Found.Owf274 (cf_cons2)
open Found.Pnp2181 (fldT cf_fldT fldT_enc0 fldT_encS sEkT cf_sEkT sEkT_encS)
open Found.Pnp3377 (cS cf_pp)
open Found.Pnp3379 (cSP)
open Found.Pnp2629 (pchain)

/-- the concatenation of two computed lists. -/
def appF (h1 h2 : List Bool -> List Bool) (z : List Bool) : List Bool := h1 z ++ h2 z

theorem cf_appF (h1 h2 : List Bool -> List Bool) (c1 : CompF (fun _ => True) h1) (c2 : CompF (fun _ => True) h2) :
    CompF (fun _ => True) (appF h1 h2) := by
  have cN := Found.Owf222.cf_nil (fun _ : List Bool => True)
  have cp : CompF (fun _ => True) (fun z => enc (h1 z) (enc (h2 z) [])) := cf_cons2 _ _ _ c1 (cf_cons2 _ _ _ c2 cN)
  have c := cf_comp (fun _ => True) IsE2 _ _ cp cf_app (fun z _ => ⟨h1 z, h2 z, [], rfl⟩)
  exact Found.Owf219.cf_ext _ _ _ c (fun z _ => by
    show h1 z ++ h2 z = fE (enc (h1 z) (enc (h2 z) [])) ++ fE (sE (enc (h1 z) (enc (h2 z) [])))
    rw [Found.Owf219.fE_enc, Found.Owf219.sE_enc, Found.Owf219.fE_enc])

/-- **the chain of a longer pair list.** -/
theorem pchain_snoc (p : Prod (List Bool) Bool) : forall P : List (Prod (List Bool) Bool),
    pchain (P ++ [p]) = pchain P ++ enc (enc p.1 [p.2]) []
  | [] => rfl
  | q :: P => by
    show enc (enc q.1 [q.2]) (pchain (P ++ [p])) = enc (enc q.1 [q.2]) (pchain P) ++ enc (enc p.1 [p.2]) []
    rw [pchain_snoc p P, Found.Pnp2192.enc_app]

/-- the new third part of the context. -/
def a3F (e : List Bool) : List Bool :=
  enc (fldT 0 (fldT 3 (fldT 0 e))) (enc (fldT 1 (fldT 3 (fldT 0 e)))
    (enc (true :: fldT 2 (fldT 3 (fldT 0 e))) (sEkT 3 (fldT 3 (fldT 0 e)) ++ enc (fldT 1 e) [])))

/-- **add the pair code fldT 1 e to the context fldT 0 e.** -/
def addP (e : List Bool) : List Bool :=
  enc (fldT 0 (fldT 0 e)) (enc (fldT 1 (fldT 0 e)) (enc (fldT 2 (fldT 0 e)) (enc (a3F e) (enc (fldT 4 (fldT 0 e)) []))))

theorem cf_c3 (h : List Bool -> List Bool) (c : CompF (fun _ => True) h) :
    CompF (fun _ => True) (fun e => h (fldT 3 (fldT 0 e))) :=
  Found.Pnp3127.cf_c _ h (cf_pp 3 0) c

theorem cf_a3F : CompF (fun _ => True) a3F := by
  have cN := Found.Owf222.cf_nil (fun _ : List Bool => True)
  have ct : CompF (fun _ => True) (fun e => true :: fldT 2 (fldT 3 (fldT 0 e))) :=
    Found.Pnp2946.cf_cons1 _ (cf_c3 _ (cf_fldT 2))
  have ca : CompF (fun _ => True) (appF (fun e => sEkT 3 (fldT 3 (fldT 0 e))) (fun e => enc (fldT 1 e) [])) :=
    cf_appF _ _ (cf_c3 _ (cf_sEkT 3)) (cf_cons2 _ _ _ (cf_fldT 1) cN)
  exact cf_cons2 _ _ _ (cf_c3 _ (cf_fldT 0)) (cf_cons2 _ _ _ (cf_c3 _ (cf_fldT 1)) (cf_cons2 _ _ _ ct ca))

theorem cf_addP : CompF (fun _ => True) addP := by
  have cN := Found.Owf222.cf_nil (fun _ : List Bool => True)
  exact cf_cons2 _ _ _ (cf_pp 0 0) (cf_cons2 _ _ _ (cf_pp 1 0) (cf_cons2 _ _ _ (cf_pp 2 0)
    (cf_cons2 _ _ _ cf_a3F (cf_cons2 _ _ _ (cf_pp 4 0) cN))))

/-- **adding the pair code of (y, b) gives the context of P ++ [(y, b)].** -/
theorem addP_val (n L l hh : Nat) (P : List (Prod (List Bool) Bool)) (y : List Bool) (b : Bool) :
    addP (enc (cSP n L l hh P) (enc (enc y [b]) [])) = cSP n L l hh (P ++ [(y, b)]) := by
  have c0 : fldT 0 (enc (cSP n L l hh P) (enc (enc y [b]) [])) = cSP n L l hh P := fldT_enc0 _ _
  have c1 : fldT 1 (enc (cSP n L l hh P) (enc (enc y [b]) [])) = enc y [b] := (fldT_encS 0 _ _).trans (fldT_enc0 _ _)
  have a3e : fldT 3 (cSP n L l hh P) = enc (tr (n + 1)) (enc (tr L) (enc (tr P.length) (pchain P))) :=
    (fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _)))
  have s0 : fldT 0 (cSP n L l hh P) = tr hh := fldT_enc0 _ _
  have s1 : fldT 1 (cSP n L l hh P) = tr (l * L) := (fldT_encS 0 _ _).trans (fldT_enc0 _ _)
  have s2 : fldT 2 (cSP n L l hh P) = tr l := (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))
  have s4 : fldT 4 (cSP n L l hh P) = false :: Found.Pnp2654.zs (l * L) :=
    (fldT_encS 3 _ _).trans ((fldT_encS 2 _ _).trans ((fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))))
  have t0 : fldT 0 (enc (tr (n + 1)) (enc (tr L) (enc (tr P.length) (pchain P)))) = tr (n + 1) := fldT_enc0 _ _
  have t1 : fldT 1 (enc (tr (n + 1)) (enc (tr L) (enc (tr P.length) (pchain P)))) = tr L :=
    (fldT_encS 0 _ _).trans (fldT_enc0 _ _)
  have t2 : fldT 2 (enc (tr (n + 1)) (enc (tr L) (enc (tr P.length) (pchain P)))) = tr P.length :=
    (fldT_encS 1 _ _).trans ((fldT_encS 0 _ _).trans (fldT_enc0 _ _))
  have t3 : sEkT 3 (enc (tr (n + 1)) (enc (tr L) (enc (tr P.length) (pchain P)))) = pchain P :=
    (sEkT_encS 2 _ _).trans ((sEkT_encS 1 _ _).trans (sEkT_encS 0 _ _))
  unfold addP a3F
  rw [c0, c1, a3e, s0, s1, s2, s4, t0, t1, t2, t3]
  show cS hh (tr (l * L)) (tr l) (enc (tr (n + 1)) (enc (tr L) (enc (tr (P.length + 1)) (pchain P ++ enc (enc y [b]) []))))
    (false :: Found.Pnp2654.zs (l * L)) = _
  unfold cSP
  rw [Found.Pnp3005.len_app1, pchain_snoc]

end Found.Pnp3381

#print axioms Found.Pnp3381.cf_appF
#print axioms Found.Pnp3381.pchain_snoc
#print axioms Found.Pnp3381.cf_c3
#print axioms Found.Pnp3381.cf_a3F
#print axioms Found.Pnp3381.cf_addP
#print axioms Found.Pnp3381.addP_val

/-
  T330 piece 3294. found/Pnp3294 -- H67 route (i), MagU piece U3c-5c: the last round's query input from the loop state.
  The loop state st X cR Tl Yc stores the chosen points as Yc = cV (vc (CT TP) (c, revL P)), newest first. When
  P = ps ++ [y] the stored list starts with y (revL_app1), so the code of y is the first entry and the code of the
  stored list of ps is the rest. lastQ reads both (ptE of Pnp3133 turns the entry code back into the string), keeps the
  context cR = enc T c' and puts them into the round query shape enc (tr 0) (stQ y T c' ps) (lastQ_val). lastQ is one
  program on states whose stored list is not empty (cf_lastQ).
    * LS, lastQ, restOf_st, ptOf_st, code_split, lastQ_cons, lastQ_val, cf_lastQ.
  CIC dependence: none.
-/
import found.Pnp3291
import found.Pnp3133
import found.Pnp3069
import found.Pnp3192
namespace Found.Pnp3294
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Pnp2965 (cV)
open Found.Pnp2968 (vc vcL vcN Ty)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3028 (CT)
open Found.Pnp3192 (TP)
open Found.Pnp3069 (st)
open Found.Pnp3067 (ptOf restOf ptOf_val cf_ptOf cf_restOf)
open Found.Pnp3108 (revL)
open Found.Pnp3133 (CL ptE cf_ptE ptE_val cV_vcL lcF)
open Found.Pnp3139 (stQ)

/-- states whose stored point list is not empty. -/
def LS (z : List Bool) : Prop :=
  Exists fun X : List Bool => Exists fun cR : List Bool => Exists fun Tl : List Bool => Exists fun c : Nat =>
  Exists fun y : List Bool => Exists fun l : List (List Bool) =>
    z = st X cR Tl (cV (vc (CT TP) ((c, y :: l) : Ty.D (CT TP))))

/-- the last round's query input read from the state. -/
def lastQ (z : List Bool) : List Bool :=
  enc [] (enc (fET (ptE (enc [] (enc (fET (sET (ptOf z))) [])))) (enc (restOf z) (enc (sET (sET (ptOf z))) [])))

theorem restOf_st (X cR Tl Yc : List Bool) : restOf (st X cR Tl Yc) = cR := by
  show sET (sET (fET (enc (enc X (enc Yc cR)) Tl))) = cR
  rw [fET_enc, sET_enc, sET_enc]

theorem ptOf_st (X cR Tl Yc : List Bool) : ptOf (st X cR Tl Yc) = Yc := ptOf_val X Yc cR Tl

theorem code_split (c : Nat) (y : List Bool) (l : List (List Bool)) :
    cV (vc (CT TP) ((c, y :: l) : Ty.D (CT TP))) =
      enc (cV (vcN c)) (enc (cV (vc (.list .bool) y)) (cV (vc TP l))) := rfl

theorem lastQ_cons (X T c' Tl : List Bool) (c : Nat) (ps : List (List Bool)) (y : List Bool) :
    lastQ (st X (enc T c') Tl (cV (vc (CT TP) ((c, y :: revL ps) : Ty.D (CT TP))))) = enc (tr 0) (stQ y T c' ps) := by
  unfold lastQ
  rw [ptOf_st, restOf_st]
  show enc [] (enc (fET (ptE (enc [] (enc (fET (sET (enc (cV (vcN c)) (enc (cV (vc (.list .bool) y))
      (cV (vc TP (revL ps))))))) [])))) (enc (enc T c') (enc (sET (sET (enc (cV (vcN c)) (enc (cV (vc (.list .bool) y))
      (cV (vc TP (revL ps))))))) []))) = _
  rw [sET_enc, sET_enc, fET_enc, ptE_val, fET_enc]
  rfl

/-- **the value: the round query input of the last chosen point.** -/
theorem lastQ_val (X T c' Tl : List Bool) (c : Nat) (ps : List (List Bool)) (y : List Bool) :
    lastQ (st X (enc T c') Tl (cV (vc (CT TP) ((c, revL (ps ++ [y])) : Ty.D (CT TP))))) = enc (tr 0) (stQ y T c' ps) :=
  (Found.Pnp3137.revL_app1 ps y).symm ▸ lastQ_cons X T c' Tl c ps y

/-- **lastQ is one program.** -/
theorem cf_lastQ : CompF LS lastQ := by
  have cP : CompF LS ptOf := cf_mono _ LS ptOf cf_ptOf (fun _ _ => True.intro)
  have cR : CompF LS restOf := cf_mono _ LS restOf cf_restOf (fun _ _ => True.intro)
  have cY : CompF LS (fun z => fET (sET (ptOf z))) :=
    cf_comp LS (fun _ => True) ptOf (fun w => fET (sET w)) cP (Found.Pnp3127.cf_c sET fET cf_sET cf_fET)
      (fun _ _ => True.intro)
  have cL : CompF LS (fun z => sET (sET (ptOf z))) :=
    cf_comp LS (fun _ => True) ptOf (fun w => sET (sET w)) cP (Found.Pnp3127.cf_c sET sET cf_sET cf_sET)
      (fun _ _ => True.intro)
  have cE : CompF LS (fun z => enc [] (enc (fET (sET (ptOf z))) [])) :=
    cf_cons2 LS _ _ (Found.Owf222.cf_nil _) (cf_cons2 LS _ _ cY (Found.Owf222.cf_nil _))
  have cD : CompF LS (fun z => ptE (enc [] (enc (fET (sET (ptOf z))) []))) :=
    cf_comp LS CL _ ptE cE cf_ptE (fun z hz => by
      match hz with
      | ⟨X, cR', Tl, c, y, l, e⟩ =>
        rw [e, ptOf_st, code_split, sET_enc, fET_enc]
        exact ⟨[], lcF (vc Ty.bool) (y : List (Ty.D .bool)),
          congrArg (fun w => enc [] (enc w [])) (cV_vcL (vc Ty.bool) (y : List (Ty.D .bool)))⟩)
  have cF : CompF LS (fun z => fET (ptE (enc [] (enc (fET (sET (ptOf z))) [])))) :=
    cf_comp LS (fun _ => True) _ fET cD cf_fET (fun _ _ => True.intro)
  exact cf_cons2 LS _ _ (Found.Owf222.cf_nil _) (cf_cons2 LS _ _ cF (cf_cons2 LS _ _ cR
    (cf_cons2 LS _ _ cL (Found.Owf222.cf_nil _))))

end Found.Pnp3294

#print axioms Found.Pnp3294.restOf_st
#print axioms Found.Pnp3294.ptOf_st
#print axioms Found.Pnp3294.code_split
#print axioms Found.Pnp3294.lastQ_cons
#print axioms Found.Pnp3294.lastQ_val
#print axioms Found.Pnp3294.cf_lastQ

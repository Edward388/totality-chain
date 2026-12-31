/-
  T330 piece 3271. found/Pnp3271 -- H67 route (i), MagU piece MU3c-28b-6r16g-3: the round loop on the layout input.
  RZ z says z is a layout input zI M T n L l hh gs rest pts (Pnp3265) with the seed and point conditions of cf_loopG8.
  On RZ the loop start is x0Z (projections), the shape hypotheses hold (hst_zI, hx0_of), and the size hypotheses
  hold with the polynomials 2x, x, x (Pnp3269). So under NPinP the whole loop from x0Z is one program as soon as the
  round count jl is computed and polynomially bounded (cf_loopZ): the only hypotheses left are on jl and the point
  program Pt of cf_loopG8.
    * RZ, dec_eqs, rz_form, cf_loopZ.
  CIC dependence: none.
-/
import found.Pnp3269
namespace Found.Pnp3271
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Owf219 (CompF)
open Found.Owf215 (iterL)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp2181 (sET sET_enc)
open Found.Pnp3028 (CT)
open Found.Pnp3067 (stepR)
open Found.Pnp3069 (st)
open Found.Pnp3078 (unL_cList)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (ptL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3166 (QF)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)
open Found.Pnp3078 (c0S)
open Found.Pnp3265 (x0Z cf_x0Z zI hst_zI xsZ cRZ ysZ len_A len_P hx0_of)
open Found.Pnp3269 (len_xsZ len_ysZ len_stZ)

/-- the layout inputs with the seed and point conditions. -/
def RZ (z : List Bool) : Prop :=
  Exists fun M : Nat => Exists fun T : List Bool => Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat =>
  Exists fun hh : Nat => Exists fun gs : List (List Bool) => Exists fun rest : List Bool =>
  Exists fun pts : List (List Bool) =>
    z = zI M T n L l hh gs rest pts /\ M <= gs.length /\ 0 < gs.length /\
    (forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws) /\
    (forall y, List.Mem y pts -> pow2 y.length = T.length)

theorem dec_eqs (xs ys : List (List Bool)) (C : List Bool) :
    xsZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))) = xs /\
    ysZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))) = ys /\
    cRZ (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) []))) = C := by
  refine ⟨?_, ?_, ?_⟩
  · show Found.Pnp3078.unL _ (fET (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])))) = xs
    rw [fET_enc]
    exact unL_cList xs _ (len_A _ _ _)
  · show Found.Pnp3078.unL _ (fET (sET (sET (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])))))) = ys
    rw [sET_enc, sET_enc, fET_enc]
    exact unL_cList ys _ (len_P _ _ _ _)
  · show fET (sET (enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])))) = C
    rw [sET_enc, fET_enc]

/-- every RZ input is a layout code of a seed list, a context and a point list. -/
theorem rz_form (z : List Bool) (hz : RZ z) :
    Exists fun xs : List (List Bool) => Exists fun ys : List (List Bool) => Exists fun C : List Bool =>
      z = enc (cList (fun x => x) xs) (enc C (enc (cList (fun x => x) ys) [])) :=
  match hz with
  | ⟨M, T, n, L, l, hh, gs, rest, pts, hzI, _⟩ =>
    ⟨seedL tr M, pts, enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))), hzI⟩

/-- **the round loop from the layout start is one program** (hypotheses left: the round count and Pt). -/
theorem cf_loopZ (hpN : Found.Pnp3035.NPinP) (Pt : List Bool -> List Bool)
    (Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k) (cPt : CompF (fun _ => True) Pt)
    (hPt : forall s, SShP s -> forall y, Pt (enc (c0S s) y) = cV (vc TP ((ptL (P := .list .bool) (fun z => z)) (enc (c0S s) y))))
    (jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cj : CompF RZ jf)
    (hjn : forall z, RZ z -> jf z = tr (jl z)) (PJ : PE) (hJ : forall z, RZ z -> jl z <= pe PJ z.length) :
    CompF RZ (fun z => iterL (stepR (Fr2 QF (ptL (P := .list .bool) (fun z => z)))) (jl z) (x0Z z)) := by
  refine Found.Pnp3238.cf_loopG8 hpN RZ Pt Bh2 hB2 cPt hPt x0Z jf jl (cf_x0Z RZ) cj hjn ?_ xsZ ysZ cRZ (fun z => z.length)
    ?_ ?_ (.mul (.c 2) .x) PJ .x .x ?_ hJ ?_ (fun z _ => Nat.le_refl _)
  · intro z hz
    match hz with
    | ⟨M, T, n, L, l, hh, gs, rest, pts, hzI, h1, h2, h3, h4⟩ =>
      exact ⟨M, T, n, L, l, hh, gs, rest, pts, by rw [hzI]; exact hst_zI M T n L l hh gs rest pts, h1, h2, h3, h4⟩
  · intro z hz
    match rz_form z hz with
    | ⟨xs, ys, C, hzf⟩ => rw [hzf]; exact hx0_of xs ys C
  · intro z hz y' hy
    match rz_form z hz with
    | ⟨xs, ys, C, hzf⟩ => rw [hzf] at hy; rw [hzf]; exact len_ysZ xs ys C y' hy
  · intro z hz
    match rz_form z hz with
    | ⟨xs, ys, C, hzf⟩ =>
      rw [hzf]
      have ⟨ex, ey, ec⟩ := dec_eqs xs ys C
      rw [ex, ey, ec]
      exact len_stZ xs ys C
  · intro z hz
    match rz_form z hz with
    | ⟨xs, ys, C, hzf⟩ => rw [hzf]; exact len_xsZ xs ys C

end Found.Pnp3271

#print axioms Found.Pnp3271.dec_eqs
#print axioms Found.Pnp3271.rz_form
#print axioms Found.Pnp3271.cf_loopZ

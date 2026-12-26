/-
  T330 piece 3174. found/Pnp3174 -- H67 route (i), MagU piece MU3c-28b-6r2: the round query context on rounds whose new
  point may be empty. feedF0 runs the pair program ppF0 (Pnp3173) instead of ppF, so it is one program on round states
  whose points are empty or of the padded length (InQ0, cf_feedF0), and it equals feedF when every point has the padded
  length (feedF0_eq). ctxF0 assembles the same six parts as ctxF (Pnp3147) with feedF0; it is one program on QIn0 (the
  round input shape with LenT0) (cf_ctxF0) and equals ctxF on QIn (ctxF0_eq). In particular the round input with the
  empty new point lies in QIn0 (qin0_nil).
    * InQ0, feedF0, cf_feedF0, feedF0_eq, QIn0, ctxF0, cf_ctxF0, ctxF0_eq, qin0_of, len0_app, qin0_nil.
  CIC dependence: none.
-/
import found.Pnp3147
import found.Pnp3173
namespace Found.Pnp3174
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf274 (cf_cons2 cf_app2 cf_mul2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp3108 (revL)
open Found.Pnp3129 (LenT)
open Found.Pnp3131 (ppF)
open Found.Pnp3137 (ptsF ptsF_val cf_ptsF)
open Found.Pnp3139 (stQ InQ feedF feed_in)
open Found.Pnp3147 (cntF cf_cntF QIn pS pC pN pL pl pS_v pL_v pl_v pm_v len_tr tot ctxF)
open Found.Pnp3173 (LenT0 PP0 ppF0 cf_ppF0 ppF0_eq len0_of)
open Found.Pnp3122 (ctx)

/-- round states whose points are empty or of the padded length. -/
def InQ0 (z : List Bool) : Prop :=
  Exists fun y : List Bool => Exists fun T : List Bool => Exists fun c' : List Bool => Exists fun ps : List (List Bool) =>
    z = stQ y T c' ps /\ LenT0 T.length (ps ++ [y])

def feedF0 (z : List Bool) : List Bool := ppF0 (enc (fET (fET (sET z))) (enc (ptsF z) []))

theorem cf_feedF0 : CompF InQ0 feedF0 := by
  have cT : CompF InQ0 (fun z => fET (fET (sET z))) :=
    cf_mono _ _ _ (Found.Pnp3127.cf_c sET (fun z => fET (fET z)) cf_sET (Found.Pnp3127.cf_c fET fET cf_fET cf_fET))
      (fun _ _ => True.intro)
  have cP : CompF InQ0 ptsF := cf_mono _ _ ptsF (cf_ptsF (fun _ => True)) (fun z hz => by
    match hz with
    | ⟨y, T, c', ps, e, _⟩ => exact ⟨y, enc T c', revL ps, e, True.intro⟩)
  have cE : CompF InQ0 (fun z => enc (ptsF z) []) := cf_cons2 InQ0 ptsF (fun _ => []) cP (Found.Owf222.cf_nil _)
  have cI : CompF InQ0 (fun z => enc (fET (fET (sET z))) (enc (ptsF z) [])) := cf_cons2 InQ0 _ _ cT cE
  exact cf_comp InQ0 PP0 _ ppF0 cI cf_ppF0 (fun z hz => by
    match hz with
    | ⟨y, T, c', ps, e, hL⟩ =>
      refine ⟨T, ps ++ [y], ?_, hL⟩
      rw [e]
      exact feed_in y T c' ps)

theorem feedF0_eq (y T c' : List Bool) (ps : List (List Bool)) (hL : LenT T.length (ps ++ [y])) :
    feedF0 (stQ y T c' ps) = feedF (stQ y T c' ps) := by
  unfold feedF0 feedF
  rw [feed_in]
  exact ppF0_eq T (ps ++ [y]) hL

/-- the round inputs whose points are empty or of the padded length. -/
def QIn0 (z : List Bool) : Prop :=
  Exists fun m : Nat => Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat =>
  Exists fun c'' : List Bool => Exists fun y : List Bool => Exists fun T : List Bool => Exists fun ps : List (List Bool) =>
    z = enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps) /\ LenT0 T.length (ps ++ [y])

theorem qin0_of (z : List Bool) (h : QIn z) : QIn0 z :=
  match h with
  | ⟨m, n, L, l, c'', y, T, ps, e, hL⟩ => ⟨m, n, L, l, c'', y, T, ps, e, len0_of T.length _ hL⟩

/-- the round query context with feedF0. -/
def ctxF0 (z : List Bool) : List Bool :=
  ctx (tr ((pl z).length * (pL z).length)) (pl z)
    (enc (true :: pN z) (enc (pL z) (enc (cntF (enc [] (enc (ptsF (pS z)) []))) (feedF0 (pS z)))))
    ([false] ++ Found.Owf20.zs ((pl z).length * (pL z).length)) (fET z)
    (tr ((fET z).length * ((pl z).length * (pL z).length + 1)))

theorem ctxF0_eq (z : List Bool) (h : QIn z) : ctxF0 z = ctxF z := by
  match h with
  | ⟨m, n, L, l, c'', y, T, ps, e, hL⟩ =>
    unfold ctxF0 ctxF
    rw [e, pS_v, feedF0_eq y T _ ps hL]

theorem tot0 {h : List Bool -> List Bool} (c : CompF (fun _ => True) h) : CompF QIn0 h :=
  cf_mono _ _ h c (fun _ _ => True.intro)

/-- **ctxF0 is one program on QIn0.** -/
theorem cf_ctxF0 : CompF QIn0 ctxF0 := by
  have cS : CompF (fun _ => True) pS := cf_sET
  have cC : CompF (fun _ => True) pC :=
    Found.Pnp3127.cf_c (fun z => sET (sET z)) (fun z => sET (fET z)) (Found.Pnp3127.cf_c sET sET cf_sET cf_sET)
      (Found.Pnp3127.cf_c fET sET cf_fET cf_sET)
  have cN : CompF QIn0 pN := tot0 (Found.Pnp3127.cf_c pC fET cC cf_fET)
  have cL : CompF QIn0 pL := tot0 (Found.Pnp3127.cf_c pC (fun z => fET (sET z)) cC (Found.Pnp3127.cf_c sET fET cf_sET cf_fET))
  have cl : CompF QIn0 pl := tot0 (Found.Pnp3127.cf_c pC (fun z => fET (sET (sET z))) cC
    (Found.Pnp3127.cf_c (fun z => sET (sET z)) fET (Found.Pnp3127.cf_c sET sET cf_sET cf_sET) cf_fET))
  have cm : CompF QIn0 fET := tot0 cf_fET
  have eL : forall z, QIn0 z -> pL z = tr (pL z).length := fun z hz => by
    match hz with
    | ⟨m, n, L, l, c'', y, T, ps, e, _⟩ => rw [e, pL_v, len_tr]
  have el : forall z, QIn0 z -> pl z = tr (pl z).length := fun z hz => by
    match hz with
    | ⟨m, n, L, l, c'', y, T, ps, e, _⟩ => rw [e, pl_v, len_tr]
  have em : forall z, QIn0 z -> fET z = tr (fET z).length := fun z hz => by
    match hz with
    | ⟨m, n, L, l, c'', y, T, ps, e, _⟩ => rw [e, pm_v, len_tr]
  have c1 : CompF QIn0 (fun z => tr ((pl z).length * (pL z).length)) :=
    cf_mul2 QIn0 pL pl cL cl (fun z => (pL z).length) (fun z => (pl z).length) eL el
  have cZ : CompF QIn0 (fun z => Found.Owf20.zs ((pl z).length * (pL z).length)) := by
    have c := cf_comp QIn0 Found.Owf220.IsU _ (fun w => Found.Owf20.zs w.length) c1 Found.Owf280.cf_zsU
      (fun z _ => ⟨_, rfl⟩)
    exact cf_ext QIn0 _ _ c (fun z _ => by rw [len_tr])
  have c4 : CompF QIn0 (fun z => [false] ++ Found.Owf20.zs ((pl z).length * (pL z).length)) :=
    cf_app2 QIn0 _ _ (Found.Pnp271.cf_const _ [false]) cZ
  have c1s : CompF QIn0 (fun z => true :: tr ((pl z).length * (pL z).length)) := Found.Pnp2946.cf_cons1 _ c1
  have c6 : CompF QIn0 (fun z => tr ((fET z).length * ((pl z).length * (pL z).length + 1))) :=
    cf_mul2 QIn0 _ fET c1s cm (fun z => (pl z).length * (pL z).length + 1) (fun z => (fET z).length) (fun _ _ => rfl) em
  have cP : CompF QIn0 (fun z => ptsF (pS z)) :=
    cf_comp QIn0 (Found.Pnp3137.InP (fun _ => True)) pS ptsF (tot0 cS) (cf_ptsF _) (fun z hz => by
      match hz with
      | ⟨m, n, L, l, c'', y, T, ps, e, _⟩ =>
        rw [e, pS_v]
        exact ⟨y, enc T (enc (tr n) (enc (tr L) (enc (tr l) c''))), revL ps, rfl, True.intro⟩)
  have cK : CompF QIn0 (fun z => cntF (enc [] (enc (ptsF (pS z)) []))) :=
    cf_comp QIn0 _ (fun z => enc [] (enc (ptsF (pS z)) [])) cntF
      (cf_cons2 QIn0 _ _ (Found.Owf222.cf_nil _) (cf_cons2 QIn0 _ _ cP (Found.Owf222.cf_nil _))) cf_cntF (fun z hz => by
        match hz with
        | ⟨m, n, L, l, c'', y, T, ps, e, _⟩ =>
          rw [e, pS_v]
          have hp : ptsF (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps) = cList (fun x => x) (ps ++ [y]) :=
            ptsF_val y _ ps
          rw [hp]
          refine ⟨[], ps ++ [y], rfl, True.intro, fun _ _ => True.intro, fun _ _ => Nat.le_refl 1⟩)
  have cF : CompF QIn0 (fun z => feedF0 (pS z)) :=
    cf_comp QIn0 InQ0 pS feedF0 (tot0 cS) cf_feedF0 (fun z hz => by
      match hz with
      | ⟨m, n, L, l, c'', y, T, ps, e, hL⟩ =>
        rw [e, pS_v]
        exact ⟨y, T, _, ps, rfl, hL⟩)
  have c3 : CompF QIn0 (fun z => enc (true :: pN z) (enc (pL z) (enc (cntF (enc [] (enc (ptsF (pS z)) []))) (feedF0 (pS z))))) :=
    cf_cons2 QIn0 _ _ (Found.Pnp2946.cf_cons1 _ cN) (cf_cons2 QIn0 _ _ cL (cf_cons2 QIn0 _ _ cK cF))
  exact cf_cons2 QIn0 _ _ c1 (cf_cons2 QIn0 _ _ cl (cf_cons2 QIn0 _ _ c3 (cf_cons2 QIn0 _ _ c4 (cf_cons2 QIn0 _ _ cm
    (cf_cons2 QIn0 _ _ c6 (Found.Owf222.cf_nil _))))))

theorem len0_app (k : Nat) : forall (ps : List (List Bool)) (y : List Bool), LenT0 k ps ->
    (y.length = 0 \/ Found.Pnp9.pow2 y.length = k) -> LenT0 k (ps ++ [y])
  | [], _, _, hy => ⟨hy, True.intro⟩
  | _ :: ps, y, h, hy => ⟨h.1, len0_app k ps y h.2 hy⟩

/-- **the round input with the empty new point is in QIn0.** -/
theorem qin0_nil (m n L l : Nat) (c'' T : List Bool) (ps : List (List Bool)) (h : LenT0 T.length ps) :
    QIn0 (enc (tr m) (stQ [] T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) :=
  ⟨m, n, L, l, c'', [], T, ps, rfl, len0_app T.length ps [] h (Or.inl rfl)⟩

end Found.Pnp3174

#print axioms Found.Pnp3174.cf_feedF0
#print axioms Found.Pnp3174.feedF0_eq
#print axioms Found.Pnp3174.qin0_of
#print axioms Found.Pnp3174.ctxF0_eq
#print axioms Found.Pnp3174.tot0
#print axioms Found.Pnp3174.cf_ctxF0
#print axioms Found.Pnp3174.len0_app
#print axioms Found.Pnp3174.qin0_nil

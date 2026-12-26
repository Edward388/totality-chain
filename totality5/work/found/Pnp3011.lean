/-
  T330 piece 3011. found/Pnp3011 -- cell 3, step C3-7 (s3, TL6n): value bounds are kept by renaming.
  If f maps the variables of r to the same values in r' (Agree f r r'), then VB V tm r gives VB V (ren tm f) r'
  (vb_ren): the renamed term computes the same values everywhere (den_ren of Pnp2987), so every bound carries over.
  This lets the table program use its arguments inside binders (memT, maskT, insT) without new bounds.
    * rs, lrec_imp, vb_ren.
  CIC dependence: none.
-/
import found.Pnp3010
namespace Found.Pnp3011
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (Rn lift ren Agree agree_lift den_ren nrec_congr lrec_congr)
open Found.Pnp3001 (VB)

theorem rs {G H : List Ty} {t : Ty} (V : Nat) (tm : Tm G t) (f : Rn G H) (r : Env G) (r' : Env H) (hA : Agree f r r')
    (h : (cV (vc t (den tm r))).length <= V) : (cV (vc t (den (ren tm f) r'))).length <= V :=
  Eq.mpr (congrArg (fun v => (cV (vc t v)).length <= V) (den_ren tm f r r' hA)) h

theorem lrec_imp {A : Type} (P P' : A -> List A -> Prop) (h : forall x tl, P x tl -> P' x tl) : forall u : List A,
    lrec True (fun x tl q => q /\ P x tl) u -> lrec True (fun x tl q => q /\ P' x tl) u
  | [], _ => True.intro
  | x :: u, hu => ⟨lrec_imp P P' h u hu.1, h x u hu.2⟩

/-- **value bounds are kept by renaming.** -/
theorem vb_ren (V : Nat) : forall {G H : List Ty} {t : Ty} (tm : Tm G t) (f : Rn G H) (r : Env G) (r' : Env H), Agree f r r' ->
    VB V tm r -> VB V (ren tm f) r'
  | _, _, _, .var v, f, r, r', hA, h => rs V (.var v) f r r' hA h
  | _, _, _, .zero, f, r, r', hA, h => rs V .zero f r r' hA h
  | _, _, _, .succ n, f, r, r', hA, h => ⟨rs V (.succ n) f r r' hA h.1, vb_ren V n f r r' hA h.2⟩
  | _, _, _, .tt, f, r, r', hA, h => rs V .tt f r r' hA h
  | _, _, _, .ff, f, r, r', hA, h => rs V .ff f r r' hA h
  | _, _, _, .ite c x y, f, r, r', hA, h =>
    ⟨rs V (.ite c x y) f r r' hA h.1, vb_ren V c f r r' hA h.2.1, vb_ren V x f r r' hA h.2.2.1, vb_ren V y f r r' hA h.2.2.2⟩
  | _, _, _, .nil, f, r, r', hA, h => rs V .nil f r r' hA h
  | _, _, _, .cons a l, f, r, r', hA, h => ⟨rs V (.cons a l) f r r' hA h.1, vb_ren V a f r r' hA h.2.1, vb_ren V l f r r' hA h.2.2⟩
  | _, _, _, .pair a l, f, r, r', hA, h => ⟨rs V (.pair a l) f r r' hA h.1, vb_ren V a f r r' hA h.2.1, vb_ren V l f r r' hA h.2.2⟩
  | _, _, _, .fst p, f, r, r', hA, h => ⟨rs V (.fst p) f r r' hA h.1, vb_ren V p f r r' hA h.2⟩
  | _, _, _, .snd p, f, r, r', hA, h => ⟨rs V (.snd p) f r r' hA h.1, vb_ren V p f r r' hA h.2⟩
  | _, _, _, .lett (a := a0) a tm, f, r, r', hA, h => by
    refine ⟨rs V (.lett a tm) f r r' hA h.1, vb_ren V a f r r' hA h.2.1, ?_⟩
    have hb := vb_ren V tm (lift a0 f) _ _ (agree_lift a0 f r r' hA (den a r)) h.2.2
    exact Eq.mpr (congrArg (fun v => VB V (ren tm (lift a0 f)) (Env.cons v r')) (den_ren a f r r' hA)) hb
  | _, _, _, .natcase n z s, f, r, r', hA, h => by
    refine ⟨rs V (.natcase n z s) f r r' hA h.1, vb_ren V n f r r' hA h.2.1, vb_ren V z f r r' hA h.2.2.1, fun i hi => ?_⟩
    have hi' : Nat.succ i = den n r := hi.trans (den_ren n f r r' hA)
    exact vb_ren V s (lift .nat f) _ _ (agree_lift .nat f r r' hA i) (h.2.2.2 i hi')
  | _, _, _, .listcase (a := a0) l z s, f, r, r', hA, h => by
    refine ⟨rs V (.listcase l z s) f r r' hA h.1, vb_ren V l f r r' hA h.2.1, vb_ren V z f r r' hA h.2.2.1, fun x tl hxt => ?_⟩
    have hxt' : x :: tl = den l r := hxt.trans (den_ren l f r r' hA)
    exact vb_ren V s _ _ _ (agree_lift a0 _ _ _ (agree_lift (.list a0) f r r' hA tl) x) (h.2.2.2 x tl hxt')
  | _, _, t, .natrec n z s, f, r, r', hA, h => by
    refine ⟨rs V (.natrec n z s) f r r' hA h.1, vb_ren V n f r r' hA h.2.1, vb_ren V z f r r' hA h.2.2.1, fun j hj => ?_⟩
    have hj' : Nat.lt j (den n r) := Eq.mpr (congrArg (fun m => Nat.lt j m) (den_ren n f r r' hA).symm) hj
    have e : nrec (den (ren z f) r') (fun i acc => den (ren s (lift t (lift .nat f))) (.cons acc (.cons i r'))) j
        = nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) j := by
      rw [den_ren z f r r' hA]
      exact nrec_congr _ _ _ (fun i acc => den_ren s _ _ _ (agree_lift t _ _ _ (agree_lift .nat f r r' hA i) acc)) j
    have hb := vb_ren V s (lift t (lift .nat f)) _ _ (agree_lift t _ _ _ (agree_lift .nat f r r' hA j)
      (nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) j)) (h.2.2.2 j hj')
    exact Eq.mpr (congrArg (fun v => VB V (ren s (lift t (lift .nat f))) (Env.cons v (Env.cons j r'))) e) hb
  | _, _, t, .listrec (a := a0) l z s, f, r, r', hA, h => by
    refine ⟨rs V (.listrec l z s) f r r' hA h.1, vb_ren V l f r r' hA h.2.1, vb_ren V z f r r' hA h.2.2.1, ?_⟩
    have hl := h.2.2.2
    refine Eq.mpr (congrArg (fun u => lrec True (fun x tl q => q /\ VB V (ren s (lift t (lift a0 (lift (.list a0) f))))
      (.cons (lrec (den (ren z f) r') (fun a tl acc => den (ren s (lift t (lift a0 (lift (.list a0) f)))) (.cons acc (.cons a (.cons tl r')))) tl)
        (.cons x (.cons tl r')))) u) (den_ren l f r r' hA)) ?_
    refine lrec_imp _ _ (fun x tl hp => ?_) _ hl
    have e : lrec (den (ren z f) r') (fun a tl acc => den (ren s (lift t (lift a0 (lift (.list a0) f)))) (.cons acc (.cons a (.cons tl r')))) tl
        = lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl := by
      rw [den_ren z f r r' hA]
      exact lrec_congr _ _ _ (fun a tl acc => den_ren s _ _ _
        (agree_lift t _ _ _ (agree_lift a0 _ _ _ (agree_lift (.list a0) f r r' hA tl) a) acc)) tl
    have hb := vb_ren V s (lift t (lift a0 (lift (.list a0) f))) _ _ (agree_lift t _ _ _ (agree_lift a0 _ _ _
      (agree_lift (.list a0) f r r' hA tl) x) (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl)) hp
    exact Eq.mpr (congrArg (fun v => VB V (ren s (lift t (lift a0 (lift (.list a0) f)))) (Env.cons v (Env.cons x (Env.cons tl r')))) e) hb

end Found.Pnp3011

#print axioms Found.Pnp3011.rs
#print axioms Found.Pnp3011.lrec_imp
#print axioms Found.Pnp3011.vb_ren

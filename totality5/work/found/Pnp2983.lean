/-
  T330 piece 2983. found/Pnp2983 -- cell 3, step C3-7 (s3, TL4i): size-bounded correctness on the two recursions.
  As in Pnp2973, the recursive function calls itself on the predecessor (or the tail) and then the step part on the
  environment extended by the result and the predecessor (or the head and the tail). SzOK bounds the environment of
  every round; the argument of each recursive call is a sub-code of the one before (vcN_sz, vcL_sz). nrec_imp and
  lrec_imp carry a property through all rounds.
    * nrec_imp, lrec_imp, dispB_nr, okB_natrec, dispB_lr, okB_listrec.
  CIC dependence: none.
-/
import found.Pnp2982
namespace Found.Pnp2983
set_option autoImplicit false
open Found.Pnp2963 (V E nthE hdV tlV)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2969
open Found.Pnp2971 (cst)
open Found.Pnp2979
open Found.Pnp2980
open Found.Pnp2981
open Found.Pnp2982

theorem nrec_imp (A B : Nat -> Prop) (h : forall j, A j -> B j) :
    forall k, nrec True (fun j q => q /\ A j) k -> nrec True (fun j q => q /\ B j) k
  | 0, _ => True.intro
  | k + 1, hk => ⟨nrec_imp A B h k hk.1, h k hk.2⟩

theorem lrec_imp {X : Type} (A B : X -> List X -> Prop) (h : forall x tl, A x tl -> B x tl) :
    forall l, lrec True (fun x tl q => q /\ A x tl) l -> lrec True (fun x tl q => q /\ B x tl) l
  | [], _ => True.intro
  | x :: l, hk => ⟨lrec_imp A B h l hk.1, h x l hk.2⟩

section
variable (P : List E) {G : List Ty}

theorem dispB_nr {t : Ty} (z : Tm G t) (s : Tm (t :: .nat :: G) t) (r : Env G) (b M : Nat)
    (hd : nthE P b = dNR b) (hz : EvB P (envCode r) (nthE P (b + 1)) (vc t (den z r)) (cst z r) M) :
    forall k : Nat, (cV (V.cons (vcN k) (envCode r))).length <= M ->
    nrec True (fun j q => q /\
      ((cV (envCode (Env.cons (t := t) (nrec (den z r) (fun i acc => den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) j)
        (Env.cons (t := Ty.nat) j r)))).length <= M /\
       EvB P (envCode (Env.cons (t := t) (nrec (den z r) (fun i acc => den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) j)
        (Env.cons (t := Ty.nat) j r))) (nthE P (b + 2))
        (vc t (den s (Env.cons (t := t) (nrec (den z r) (fun i acc => den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) j)
          (Env.cons (t := Ty.nat) j r))))
        (cst s (Env.cons (t := t) (nrec (den z r) (fun i acc => den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) j)
          (Env.cons (t := Ty.nat) j r))) M)) k ->
    EvB P (V.cons (vcN k) (envCode r)) (nthE P b)
      (vc t (nrec (den z r) (fun i acc => den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) k))
      (nrec (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
        (fun j q => 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2) + 2 + 2 + q) + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 +
          cst s (Env.cons (t := t) (nrec (den z r) (fun i acc => den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) j)
            (Env.cons (t := Ty.nat) j r)))) k) M
  | 0, hy, _ => by
    rw [hd]
    have hc : EvB P (V.cons (vcN 0) (envCode r)) (.call (b + 1) (.tl .x)) (vc t (den z r)) (1 + 2 + 2 + cst z r) M :=
      EvB_call P _ M (b + 1) (.tl .x) (envCode r) _ (1 + 2) (cst z r) (EvB_tlx P _ M hy) hz
    exact EvB_ifn0 P _ M (.hd .x) _ _ (1 + 2) (1 + 2 + 2 + cst z r) _ (EvB_hdx P _ M hy) hc
  | j + 1, hy, hk => by
    have hv : (cV (V.cons (vcN j) (envCode r))).length <= M := Nat.le_trans (vcN_sz _ j) hy
    have ih := dispB_nr z s r b M hd hz j hv hk.1
    rw [hd]
    have hin := EvB_call P (V.cons (vcN (j + 1)) (envCode r)) M b _ (V.cons (vcN j) (envCode r)) _
      (1 + 2 + 2 + (1 + 2) + 2) _ (EvB_argN P _ M hy hv) ih
    have hcn := EvB_cn P (V.cons (vcN (j + 1)) (envCode r)) M _ _ _ (V.cons (vcN j) (envCode r)) _ (1 + 2 + 2 + (1 + 2) + 2)
      hin (EvB_argN P _ M hy hv) hk.2.1
    have hc := EvB_call P (V.cons (vcN (j + 1)) (envCode r)) M (b + 2) _ _ _ _ _ hcn hk.2.2
    exact EvB_ifn1 P _ M (.hd .x) _ _ (1 + 2) _ _ .nil (vcN j) (EvB_hdx P _ M hy) hc

theorem okB_natrec {t : Ty} (n : Tm G .nat) (z : Tm G t) (s : Tm (t :: .nat :: G) t) (hn : CompOKB P n) (hz : CompOKB P z)
    (hs : CompOKB P s) : CompOKB P (.natrec n z s) := by
  intro b r M h hsz
  have hd : nthE P b = dNR b := h.1
  have hzb : nthE P (b + 1) = (comp z (b + 3)).1 := h.2.1
  have hsb : nthE P (b + 1 + 1) = (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 := h.2.2.1
  have ⟨h1, h23⟩ := inP_app P _ _ (b + 1 + 1 + 1) h.2.2.2
  have ⟨h2, h3⟩ := inP_app P _ _ _ h23
  have ez := hz (b + 3) r M h1 hsz.2.2.2.1
  rw [← hzb] at ez
  exact EvB_call P (envCode r) M b _ _ _ _ _
    (EvB_cn P (envCode r) M _ _ _ _ _ _ (hn _ r M h3 hsz.2.1) (EvB_x P _ M hsz.1.1) hsz.2.2.1)
    (dispB_nr P z s r b M hd ez (den n r) hsz.2.2.1
      (nrec_imp (fun j => SzOK M s (Env.cons (t := t) (nrec (den z r) (fun i acc => den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) j)
          (Env.cons (t := Ty.nat) j r))) _ (fun j hj => by
        have e := hs _ _ M h2 hj
        rw [← hsb] at e
        exact ⟨(szok_bd M s _ hj).1, e⟩) (den n r) hsz.2.2.2.2))

theorem dispB_lr {a0 t : Ty} (z : Tm G t) (s : Tm (t :: a0 :: .list a0 :: G) t) (r : Env G) (b M : Nat)
    (hd : nthE P b = dLR b) (hz : EvB P (envCode r) (nthE P (b + 1)) (vc t (den z r)) (cst z r) M) :
    forall l : List (Ty.D a0), (cV (V.cons (vc (.list a0) l) (envCode r))).length <= M ->
    lrec True (fun x tl q => q /\
      ((cV (envCode (Env.cons (t := t)
          (lrec (den z r) (fun x tl acc => den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) tl)
          (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))))).length <= M /\
       EvB P (envCode (Env.cons (t := t)
          (lrec (den z r) (fun x tl acc => den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) tl)
          (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) (nthE P (b + 2))
        (vc t (den s (Env.cons (t := t)
          (lrec (den z r) (fun x tl acc => den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) tl)
          (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))))
        (cst s (Env.cons (t := t)
          (lrec (den z r) (fun x tl acc => den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) tl)
          (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) M)) l ->
    EvB P (V.cons (vc (.list a0) l) (envCode r)) (nthE P b)
      (vc t (lrec (den z r) (fun x tl acc => den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) l))
      (lrec (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
        (fun x tl q => 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2) + 2 + 2 + q) + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2) + 2 + 2 +
          cst s (Env.cons (t := t)
            (lrec (den z r) (fun x tl acc => den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) tl)
            (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))))) l) M
  | [], hy, _ => by
    rw [hd]
    have hc : EvB P (V.cons (vc (.list a0) []) (envCode r)) (.call (b + 1) (.tl .x)) (vc t (den z r)) (1 + 2 + 2 + cst z r) M :=
      EvB_call P _ M (b + 1) (.tl .x) (envCode r) _ (1 + 2) (cst z r) (EvB_tlx P _ M hy) hz
    exact EvB_ifn0 P _ M (.hd .x) _ _ (1 + 2) (1 + 2 + 2 + cst z r) _ (EvB_hdx P _ M hy) hc
  | x :: l, hy, hk => by
    have hv : (cV (V.cons (vc (.list a0) l) (envCode r))).length <= M := Nat.le_trans (vcL_sz (vc a0) _ x l) hy
    have ih := dispB_lr z s r b M hd hz l hv hk.1
    rw [hd]
    have hin := EvB_call P (V.cons (vc (.list a0) (x :: l)) (envCode r)) M b _ (V.cons (vc (.list a0) l) (envCode r)) _
      (1 + 2 + 2 + (1 + 2) + 2) _ (EvB_argN P _ M hy hv) ih
    have hL : (cV (V.cons (vc a0 x) (V.cons (vc (.list a0) l) (envCode r)))).length <= M :=
      Nat.le_trans (Found.Pnp2977.enc_r _ _) hk.2.1
    have hcn := EvB_cn P (V.cons (vc (.list a0) (x :: l)) (envCode r)) M _ _ _
      (V.cons (vc a0 x) (V.cons (vc (.list a0) l) (envCode r))) _ (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2) hin
      (EvB_argL P _ M hy hL) hk.2.1
    have hc := EvB_call P (V.cons (vc (.list a0) (x :: l)) (envCode r)) M (b + 2) _ _ _ _ _ hcn hk.2.2
    exact EvB_ifn1 P _ M (.hd .x) _ _ (1 + 2) _ _ (vc a0 x) (vc (.list a0) l) (EvB_hdx P _ M hy) hc

theorem okB_listrec {a0 t : Ty} (l : Tm G (.list a0)) (z : Tm G t) (s : Tm (t :: a0 :: .list a0 :: G) t) (hl : CompOKB P l)
    (hz : CompOKB P z) (hs : CompOKB P s) : CompOKB P (.listrec l z s) := by
  intro b r M h hsz
  have hd : nthE P b = dLR b := h.1
  have hzb : nthE P (b + 1) = (comp z (b + 3)).1 := h.2.1
  have hsb : nthE P (b + 1 + 1) = (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 := h.2.2.1
  have ⟨h1, h23⟩ := inP_app P _ _ (b + 1 + 1 + 1) h.2.2.2
  have ⟨h2, h3⟩ := inP_app P _ _ _ h23
  have ez := hz (b + 3) r M h1 hsz.2.2.2.1
  rw [← hzb] at ez
  exact EvB_call P (envCode r) M b _ _ _ _ _
    (EvB_cn P (envCode r) M _ _ _ _ _ _ (hl _ r M h3 hsz.2.1) (EvB_x P _ M hsz.1.1) hsz.2.2.1)
    (dispB_lr P z s r b M hd ez (den l r) hsz.2.2.1
      (lrec_imp (fun x tl => SzOK M s (Env.cons (t := t)
          (lrec (den z r) (fun x tl acc => den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) tl)
          (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) _ (fun x tl hj => by
        have e := hs _ _ M h2 hj
        rw [← hsb] at e
        exact ⟨(szok_bd M s _ hj).1, e⟩) (den l r) hsz.2.2.2.2))

end

end Found.Pnp2983

#print axioms Found.Pnp2983.nrec_imp
#print axioms Found.Pnp2983.lrec_imp
#print axioms Found.Pnp2983.dispB_nr
#print axioms Found.Pnp2983.okB_natrec
#print axioms Found.Pnp2983.dispB_lr
#print axioms Found.Pnp2983.okB_listrec

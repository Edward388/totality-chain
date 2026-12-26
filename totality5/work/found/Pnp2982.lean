/-
  T330 piece 2982. found/Pnp2982 -- cell 3, step C3-7 (s3, TL4h): size-bounded correctness on let and the two cases.
  As in Pnp2972: a binder calls a new function on the new environment code, and the dispatchers test the value and
  call the zero part or the step part. The new environment codes are bounded by SzOK; the codes built inside the
  dispatchers are sub-codes of the argument (vcN_sz, enc_r). Only the branch taken is needed (ncase and lcase over the
  hypotheses).
    * EvB_hdx, EvB_tlx, EvB_tlhdx, EvB_hdhdx, EvB_argN, EvB_argL, okB_lett, dispB_nc, okB_natcase, dispB_lc, okB_listcase.
  CIC dependence: none.
-/
import found.Pnp2981
namespace Found.Pnp2982
set_option autoImplicit false
open Found.Pnp2963 (V E nthE hdV tlV)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2969
open Found.Pnp2971 (cst)
open Found.Pnp2979
open Found.Pnp2980
open Found.Pnp2981

section
variable (P : List E) (y : V) (M : Nat) (hy : (cV y).length <= M)
include hy
theorem EvB_hdx : EvB P y (.hd .x) (hdV y) (1 + 2) M := EvB_hd P y M _ _ _ (EvB_x P y M hy)
theorem EvB_tlx : EvB P y (.tl .x) (tlV y) (1 + 2) M := EvB_tl P y M _ _ _ (EvB_x P y M hy)
theorem EvB_tlhdx : EvB P y (.tl (.hd .x)) (tlV (hdV y)) (1 + 2 + 2) M := EvB_tl P y M _ _ _ (EvB_hdx P y M hy)
theorem EvB_hdhdx : EvB P y (.hd (.hd .x)) (hdV (hdV y)) (1 + 2 + 2) M := EvB_hd P y M _ _ _ (EvB_hdx P y M hy)
theorem EvB_argN (hv : (cV (V.cons (tlV (hdV y)) (tlV y))).length <= M) :
    EvB P y (.cn (.tl (.hd .x)) (.tl .x)) (V.cons (tlV (hdV y)) (tlV y)) (1 + 2 + 2 + (1 + 2) + 2) M :=
  EvB_cn P y M (.tl (.hd .x)) (.tl .x) (tlV (hdV y)) (tlV y) (1 + 2 + 2) (1 + 2) (EvB_tlhdx P y M hy) (EvB_tlx P y M hy) hv
theorem EvB_argL (hv : (cV (V.cons (hdV (hdV y)) (V.cons (tlV (hdV y)) (tlV y)))).length <= M) :
    EvB P y (.cn (.hd (.hd .x)) (.cn (.tl (.hd .x)) (.tl .x))) (V.cons (hdV (hdV y)) (V.cons (tlV (hdV y)) (tlV y)))
      (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2) M :=
  EvB_cn P y M (.hd (.hd .x)) _ (hdV (hdV y)) _ (1 + 2 + 2) (1 + 2 + 2 + (1 + 2) + 2) (EvB_hdhdx P y M hy)
    (EvB_argN P y M hy (Nat.le_trans (Found.Pnp2977.enc_r _ _) hv)) hv
end

section
variable (P : List E) {G : List Ty}

theorem okB_lett {a0 t : Ty} (a : Tm G a0) (tm : Tm (a0 :: G) t) (ha : CompOKB P a) (ht : CompOKB P tm) :
    CompOKB P (.lett a tm) := by
  intro b r M h hs
  have hb0 : nthE P b = (comp tm (b + 1)).1 := h.1
  have ⟨h1, h2⟩ := inP_app P _ _ (b + 1) h.2
  have eb := ht (b + 1) (.cons (den a r) r) M h1 hs.2.2
  rw [← hb0] at eb
  have hv := (szok_bd M tm (.cons (den a r) r) hs.2.2).1
  exact EvB_call P (envCode r) M b _ _ _ _ _
    (EvB_cn P (envCode r) M _ _ _ _ _ _ (ha _ r M h2 hs.2.1) (EvB_x P _ M hs.1.1) hv) eb

theorem dispB_nc {t : Ty} (z : Tm G t) (s : Tm (.nat :: G) t) (r : Env G) (b : Nat) (M : Nat)
    (hd : nthE P b = dNC b) : forall k : Nat, (cV (V.cons (vcN k) (envCode r))).length <= M ->
    ncase (EvB P (envCode r) (nthE P (b + 1)) (vc t (den z r)) (cst z r) M)
      (fun i => EvB P (envCode (Env.cons (t := Ty.nat) i r)) (nthE P (b + 2)) (vc t (den s (Env.cons (t := Ty.nat) i r)))
        (cst s (Env.cons (t := Ty.nat) i r)) M) k ->
    EvB P (.cons (vcN k) (envCode r)) (nthE P b) (vc t (ncase (den z r) (fun i => den s (Env.cons (t := Ty.nat) i r)) k))
      (ncase (1 + 2 + 2 + (1 + 2 + 2 + cst z r)) (fun i => 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2 + 2 + cst s (Env.cons (t := Ty.nat) i r))) k) M
  | 0, hy, hz => by
    rw [hd]
    have hc : EvB P (V.cons (vcN 0) (envCode r)) (.call (b + 1) (.tl .x)) (vc t (den z r)) (1 + 2 + 2 + cst z r) M :=
      EvB_call P _ M (b + 1) (.tl .x) (envCode r) _ (1 + 2) (cst z r) (EvB_tlx P _ M hy) hz
    exact EvB_ifn0 P _ M (.hd .x) _ _ (1 + 2) (1 + 2 + 2 + cst z r) _ (EvB_hdx P _ M hy) hc
  | i + 1, hy, hsi => by
    rw [hd]
    have hv : (cV (V.cons (vcN i) (envCode r))).length <= M := Nat.le_trans (vcN_sz _ i) hy
    have hc : EvB P (V.cons (vcN (i + 1)) (envCode r)) (.call (b + 2) (.cn (.tl (.hd .x)) (.tl .x)))
        (vc t (den s (Env.cons (t := Ty.nat) i r))) (1 + 2 + 2 + (1 + 2) + 2 + 2 + cst s (Env.cons (t := Ty.nat) i r)) M :=
      EvB_call P _ M (b + 2) _ (V.cons (vcN i) (envCode r)) _ (1 + 2 + 2 + (1 + 2) + 2) _ (EvB_argN P _ M hy hv) hsi
    exact EvB_ifn1 P _ M (.hd .x) _ _ (1 + 2) _ _ .nil (vcN i) (EvB_hdx P _ M hy) hc

theorem okB_natcase {t : Ty} (n : Tm G .nat) (z : Tm G t) (s : Tm (.nat :: G) t) (hn : CompOKB P n) (hz : CompOKB P z)
    (hs : CompOKB P s) : CompOKB P (.natcase n z s) := by
  intro b r M h hsz
  have hd : nthE P b = dNC b := h.1
  have hzb : nthE P (b + 1) = (comp z (b + 3)).1 := h.2.1
  have hsb : nthE P (b + 1 + 1) = (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 := h.2.2.1
  have ⟨h1, h23⟩ := inP_app P _ _ (b + 1 + 1 + 1) h.2.2.2
  have ⟨h2, h3⟩ := inP_app P _ _ _ h23
  have hsel : ncase (EvB P (envCode r) (nthE P (b + 1)) (vc t (den z r)) (cst z r) M)
      (fun i => EvB P (envCode (Env.cons (t := Ty.nat) i r)) (nthE P (b + 2)) (vc t (den s (Env.cons (t := Ty.nat) i r)))
        (cst s (Env.cons (t := Ty.nat) i r)) M) (den n r) := by
    have hq := hsz.2.2.2
    revert hq
    cases den n r with
    | zero =>
      intro hq
      have e := hz (b + 3) r M h1 hq
      rw [← hzb] at e
      exact e
    | succ i =>
      intro hq
      have e := hs _ (Env.cons (t := Ty.nat) i r) M h2 hq
      rw [← hsb] at e
      exact e
  exact EvB_call P (envCode r) M b _ _ _ _ _
    (EvB_cn P (envCode r) M _ _ _ _ _ _ (hn _ r M h3 hsz.2.1) (EvB_x P _ M hsz.1.1) hsz.2.2.1)
    (dispB_nc P z s r b M hd (den n r) hsz.2.2.1 hsel)

theorem dispB_lc {a0 t : Ty} (z : Tm G t) (s : Tm (a0 :: .list a0 :: G) t) (r : Env G) (b : Nat) (M : Nat)
    (hd : nthE P b = dLC b) : forall l : List (Ty.D a0), (cV (V.cons (vc (.list a0) l) (envCode r))).length <= M ->
    lcase (EvB P (envCode r) (nthE P (b + 1)) (vc t (den z r)) (cst z r) M)
      (fun x tl => (cV (envCode (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))).length <= M /\
        EvB P (envCode (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))) (nthE P (b + 2))
        (vc t (den s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) (cst s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))) M) l ->
    EvB P (.cons (vc (.list a0) l) (envCode r)) (nthE P b)
      (vc t (lcase (den z r) (fun x tl => den s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))) l))
      (lcase (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
        (fun x tl => 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + cst s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) l) M
  | [], hy, hz => by
    rw [hd]
    have hc : EvB P (V.cons (vc (.list a0) []) (envCode r)) (.call (b + 1) (.tl .x)) (vc t (den z r)) (1 + 2 + 2 + cst z r) M :=
      EvB_call P _ M (b + 1) (.tl .x) (envCode r) _ (1 + 2) (cst z r) (EvB_tlx P _ M hy) hz
    exact EvB_ifn0 P _ M (.hd .x) _ _ (1 + 2) (1 + 2 + 2 + cst z r) _ (EvB_hdx P _ M hy) hc
  | x :: l, hy, hsi => by
    rw [hd]
    have hc : EvB P (V.cons (vc (.list a0) (x :: l)) (envCode r))
        (.call (b + 2) (.cn (.hd (.hd .x)) (.cn (.tl (.hd .x)) (.tl .x))))
        (vc t (den s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) l r))))
        (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + cst s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) l r))) M :=
      EvB_call P _ M (b + 2) _ (V.cons (vc a0 x) (V.cons (vc (.list a0) l) (envCode r))) _
        (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2) _ (EvB_argL P _ M hy hsi.1) hsi.2
    exact EvB_ifn1 P _ M (.hd .x) _ _ (1 + 2) _ _ (vc a0 x) (vc (.list a0) l) (EvB_hdx P _ M hy) hc

theorem okB_listcase {a0 t : Ty} (l : Tm G (.list a0)) (z : Tm G t) (s : Tm (a0 :: .list a0 :: G) t) (hl : CompOKB P l)
    (hz : CompOKB P z) (hs : CompOKB P s) : CompOKB P (.listcase l z s) := by
  intro b r M h hsz
  have hd : nthE P b = dLC b := h.1
  have hzb : nthE P (b + 1) = (comp z (b + 3)).1 := h.2.1
  have hsb : nthE P (b + 1 + 1) = (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 := h.2.2.1
  have ⟨h1, h23⟩ := inP_app P _ _ (b + 1 + 1 + 1) h.2.2.2
  have ⟨h2, h3⟩ := inP_app P _ _ _ h23
  have hsel : lcase (EvB P (envCode r) (nthE P (b + 1)) (vc t (den z r)) (cst z r) M)
      (fun x tl => (cV (envCode (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))).length <= M /\
        EvB P (envCode (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))) (nthE P (b + 2))
        (vc t (den s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) (cst s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))) M)
      (den l r) := by
    have hq := hsz.2.2.2
    revert hq
    cases den l r with
    | nil =>
      intro hq
      have e := hz (b + 3) r M h1 hq
      rw [← hzb] at e
      exact e
    | cons x tl =>
      intro hq
      have e := hs _ (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)) M h2 hq
      rw [← hsb] at e
      exact ⟨(szok_bd M s _ hq).1, e⟩
  exact EvB_call P (envCode r) M b _ _ _ _ _
    (EvB_cn P (envCode r) M _ _ _ _ _ _ (hl _ r M h3 hsz.2.1) (EvB_x P _ M hsz.1.1) hsz.2.2.1)
    (dispB_lc P z s r b M hd (den l r) hsz.2.2.1 hsel)

end

end Found.Pnp2982

#print axioms Found.Pnp2982.EvB_hdx
#print axioms Found.Pnp2982.EvB_tlx
#print axioms Found.Pnp2982.EvB_tlhdx
#print axioms Found.Pnp2982.EvB_hdhdx
#print axioms Found.Pnp2982.EvB_argN
#print axioms Found.Pnp2982.EvB_argL
#print axioms Found.Pnp2982.okB_lett
#print axioms Found.Pnp2982.dispB_nc
#print axioms Found.Pnp2982.okB_natcase
#print axioms Found.Pnp2982.dispB_lc
#print axioms Found.Pnp2982.okB_listcase

/-
  T330 piece 2972. found/Pnp2972 -- cell 3, step C3-7 (s3, TL3c): the compiler is correct on let and on the two cases.
  A binder calls a new function on the new environment code. Its body is the compiled bound part, read from the program
  with InP; the dispatchers dNC and dLC test the value for nil and call the zero part or the step part on the
  environment extended by the predecessor (or by the head and the tail). The step counts are those of cst.
    * Ev_hdx, Ev_tlx, Ev_tlhdx, Ev_hdhdx, ok_lett, disp_nc, ok_natcase, disp_lc, ok_listcase.
  CIC dependence: none.
-/
import found.Pnp2971
namespace Found.Pnp2972
set_option autoImplicit false
open Found.Pnp2963 (V E nthE hdV tlV)
open Found.Pnp2968
open Found.Pnp2969
open Found.Pnp2970
open Found.Pnp2971

section
variable (P : List E) (y : V)
theorem Ev_hdx : Ev P y (.hd .x) (hdV y) (1 + 2) := Ev_hd P y _ _ _ (Ev_x P y)
theorem Ev_tlx : Ev P y (.tl .x) (tlV y) (1 + 2) := Ev_tl P y _ _ _ (Ev_x P y)
theorem Ev_tlhdx : Ev P y (.tl (.hd .x)) (tlV (hdV y)) (1 + 2 + 2) := Ev_tl P y _ _ _ (Ev_hdx P y)
theorem Ev_hdhdx : Ev P y (.hd (.hd .x)) (hdV (hdV y)) (1 + 2 + 2) := Ev_hd P y _ _ _ (Ev_hdx P y)
theorem Ev_argN : Ev P y (.cn (.tl (.hd .x)) (.tl .x)) (V.cons (tlV (hdV y)) (tlV y)) (1 + 2 + 2 + (1 + 2) + 2) :=
  Ev_cn P y (.tl (.hd .x)) (.tl .x) (tlV (hdV y)) (tlV y) (1 + 2 + 2) (1 + 2) (Ev_tlhdx P y) (Ev_tlx P y)
theorem Ev_argL : Ev P y (.cn (.hd (.hd .x)) (.cn (.tl (.hd .x)) (.tl .x))) (V.cons (hdV (hdV y)) (V.cons (tlV (hdV y)) (tlV y)))
    (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2) :=
  Ev_cn P y (.hd (.hd .x)) _ (hdV (hdV y)) _ (1 + 2 + 2) (1 + 2 + 2 + (1 + 2) + 2) (Ev_hdhdx P y) (Ev_argN P y)
end

section
variable (P : List E) {G : List Ty}

theorem ok_lett {a0 t : Ty} (a : Tm G a0) (tm : Tm (a0 :: G) t) (ha : CompOK P a) (ht : CompOK P tm) :
    CompOK P (.lett a tm) := by
  intro b r h
  have hb0 : nthE P b = (comp tm (b + 1)).1 := h.1
  have ⟨h1, h2⟩ := inP_app P _ _ (b + 1) h.2
  have eb := ht (b + 1) (.cons (den a r) r) h1
  rw [← hb0] at eb
  exact Ev_call P (envCode r) b _ _ _ _ _ (Ev_cn P (envCode r) _ _ _ _ _ _ (ha _ r h2) (Ev_x P _)) eb

theorem disp_nc {t : Ty} (z : Tm G t) (s : Tm (.nat :: G) t) (r : Env G) (b : Nat)
    (hd : nthE P b = dNC b) (hz : Ev P (envCode r) (nthE P (b + 1)) (vc t (den z r)) (cst z r))
    (hs : forall i : Nat, Ev P (envCode (Env.cons (t := Ty.nat) i r)) (nthE P (b + 2)) (vc t (den s (Env.cons (t := Ty.nat) i r))) (cst s (Env.cons (t := Ty.nat) i r))) :
    forall k : Nat, Ev P (.cons (vcN k) (envCode r)) (nthE P b) (vc t (ncase (den z r) (fun i => den s (Env.cons (t := Ty.nat) i r)) k))
      (ncase (1 + 2 + 2 + (1 + 2 + 2 + cst z r)) (fun i => 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2 + 2 + cst s (Env.cons (t := Ty.nat) i r))) k)
  | 0 => by
    rw [hd]
    have hc : Ev P (V.cons (vcN 0) (envCode r)) (.call (b + 1) (.tl .x)) (vc t (den z r)) (1 + 2 + 2 + cst z r) :=
      Ev_call P _ (b + 1) (.tl .x) (envCode r) _ (1 + 2) (cst z r) (Ev_tlx P _) hz
    exact Ev_ifn0 P _ (.hd .x) _ _ (1 + 2) (1 + 2 + 2 + cst z r) _ (Ev_hdx P _) hc
  | i + 1 => by
    rw [hd]
    have hc : Ev P (V.cons (vcN (i + 1)) (envCode r)) (.call (b + 2) (.cn (.tl (.hd .x)) (.tl .x)))
        (vc t (den s (Env.cons (t := Ty.nat) i r))) (1 + 2 + 2 + (1 + 2) + 2 + 2 + cst s (Env.cons (t := Ty.nat) i r)) :=
      Ev_call P _ (b + 2) _ (V.cons (vcN i) (envCode r)) _ (1 + 2 + 2 + (1 + 2) + 2) _ (Ev_argN P _) (hs i)
    exact Ev_ifn1 P _ (.hd .x) _ _ (1 + 2) _ _ .nil (vcN i) (Ev_hdx P _) hc

theorem ok_natcase {t : Ty} (n : Tm G .nat) (z : Tm G t) (s : Tm (.nat :: G) t) (hn : CompOK P n) (hz : CompOK P z)
    (hs : CompOK P s) : CompOK P (.natcase n z s) := by
  intro b r h
  have hd : nthE P b = dNC b := h.1
  have hzb : nthE P (b + 1) = (comp z (b + 3)).1 := h.2.1
  have hsb : nthE P (b + 1 + 1) = (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 := h.2.2.1
  have ⟨h1, h23⟩ := inP_app P _ _ (b + 1 + 1 + 1) h.2.2.2
  have ⟨h2, h3⟩ := inP_app P _ _ _ h23
  have ez := hz (b + 3) r h1
  rw [← hzb] at ez
  have es : forall i : Nat, Ev P (envCode (Env.cons (t := Ty.nat) i r)) (nthE P (b + 2)) (vc t (den s (Env.cons (t := Ty.nat) i r))) (cst s (Env.cons (t := Ty.nat) i r)) := by
    intro i
    have e := hs _ (Env.cons (t := Ty.nat) i r) h2
    rw [← hsb] at e
    exact e
  exact Ev_call P (envCode r) b _ _ _ _ _ (Ev_cn P (envCode r) _ _ _ _ _ _ (hn _ r h3) (Ev_x P _))
    (disp_nc P z s r b hd ez es (den n r))

theorem disp_lc {a0 t : Ty} (z : Tm G t) (s : Tm (a0 :: .list a0 :: G) t) (r : Env G) (b : Nat)
    (hd : nthE P b = dLC b) (hz : Ev P (envCode r) (nthE P (b + 1)) (vc t (den z r)) (cst z r))
    (hs : forall (x : Ty.D a0) (l : List (Ty.D a0)), Ev P (envCode (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) l r))) (nthE P (b + 2))
      (vc t (den s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) l r)))) (cst s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) l r)))) :
    forall l : List (Ty.D a0), Ev P (.cons (vc (.list a0) l) (envCode r)) (nthE P b)
      (vc t (lcase (den z r) (fun x tl => den s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))) l))
      (lcase (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
        (fun x tl => 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + cst s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) l)
  | [] => by
    rw [hd]
    have hc : Ev P (V.cons (vc (.list a0) []) (envCode r)) (.call (b + 1) (.tl .x)) (vc t (den z r)) (1 + 2 + 2 + cst z r) :=
      Ev_call P _ (b + 1) (.tl .x) (envCode r) _ (1 + 2) (cst z r) (Ev_tlx P _) hz
    exact Ev_ifn0 P _ (.hd .x) _ _ (1 + 2) (1 + 2 + 2 + cst z r) _ (Ev_hdx P _) hc
  | x :: l => by
    rw [hd]
    have hc : Ev P (V.cons (vc (.list a0) (x :: l)) (envCode r))
        (.call (b + 2) (.cn (.hd (.hd .x)) (.cn (.tl (.hd .x)) (.tl .x))))
        (vc t (den s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) l r))))
        (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + cst s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) l r))) :=
      Ev_call P _ (b + 2) _ (V.cons (vc a0 x) (V.cons (vc (.list a0) l) (envCode r))) _
        (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2) _ (Ev_argL P _) (hs x l)
    exact Ev_ifn1 P _ (.hd .x) _ _ (1 + 2) _ _ (vc a0 x) (vc (.list a0) l) (Ev_hdx P _) hc

theorem ok_listcase {a0 t : Ty} (l : Tm G (.list a0)) (z : Tm G t) (s : Tm (a0 :: .list a0 :: G) t) (hl : CompOK P l)
    (hz : CompOK P z) (hs : CompOK P s) : CompOK P (.listcase l z s) := by
  intro b r h
  have hd : nthE P b = dLC b := h.1
  have hzb : nthE P (b + 1) = (comp z (b + 3)).1 := h.2.1
  have hsb : nthE P (b + 1 + 1) = (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 := h.2.2.1
  have ⟨h1, h23⟩ := inP_app P _ _ (b + 1 + 1 + 1) h.2.2.2
  have ⟨h2, h3⟩ := inP_app P _ _ _ h23
  have ez := hz (b + 3) r h1
  rw [← hzb] at ez
  have es : forall (x : Ty.D a0) (tl : List (Ty.D a0)), Ev P (envCode (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))) (nthE P (b + 2))
      (vc t (den s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) (cst s (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))) := by
    intro x tl
    have e := hs _ (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)) h2
    rw [← hsb] at e
    exact e
  exact Ev_call P (envCode r) b _ _ _ _ _ (Ev_cn P (envCode r) _ _ _ _ _ _ (hl _ r h3) (Ev_x P _))
    (disp_lc P z s r b hd ez es (den l r))

end

end Found.Pnp2972

#print axioms Found.Pnp2972.Ev_hdx
#print axioms Found.Pnp2972.Ev_tlx
#print axioms Found.Pnp2972.Ev_tlhdx
#print axioms Found.Pnp2972.Ev_hdhdx
#print axioms Found.Pnp2972.Ev_argN
#print axioms Found.Pnp2972.Ev_argL
#print axioms Found.Pnp2972.ok_lett
#print axioms Found.Pnp2972.disp_nc
#print axioms Found.Pnp2972.ok_natcase
#print axioms Found.Pnp2972.disp_lc
#print axioms Found.Pnp2972.ok_listcase

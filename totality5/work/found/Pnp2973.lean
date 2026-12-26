/-
  T330 piece 2973. found/Pnp2973 -- cell 3, step C3-7 (s3, TL3d): the compiler is correct on the two recursions.
  The recursive function at index b tests its argument for nil; on a successor (or a cons) it first calls itself on the
  predecessor (or the tail) and then calls the step part on the environment extended by that result and the
  predecessor (or the head and the tail). An inner induction on the value (disp_nr, disp_lr) gives the value of nrec
  (or lrec) and the step count of cst.
    * disp_nr, ok_natrec, disp_lr, ok_listrec.
  CIC dependence: none.
-/
import found.Pnp2972
namespace Found.Pnp2973
set_option autoImplicit false
open Found.Pnp2963 (V E nthE hdV tlV)
open Found.Pnp2968
open Found.Pnp2969
open Found.Pnp2970
open Found.Pnp2971
open Found.Pnp2972

section
variable (P : List E) {G : List Ty}

theorem disp_nr {t : Ty} (z : Tm G t) (s : Tm (t :: .nat :: G) t) (r : Env G) (b : Nat)
    (hd : nthE P b = dNR b) (hz : Ev P (envCode r) (nthE P (b + 1)) (vc t (den z r)) (cst z r))
    (hs : forall (acc : Ty.D t) (i : Nat), Ev P (envCode (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) (nthE P (b + 2))
      (vc t (den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))))
      (cst s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r)))) :
    forall k : Nat, Ev P (V.cons (vcN k) (envCode r)) (nthE P b)
      (vc t (nrec (den z r) (fun i acc => den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) k))
      (nrec (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
        (fun j q => 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2) + 2 + 2 + q) + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 +
          cst s (Env.cons (t := t) (nrec (den z r) (fun i acc => den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) j)
            (Env.cons (t := Ty.nat) j r)))) k)
  | 0 => by
    rw [hd]
    have hc : Ev P (V.cons (vcN 0) (envCode r)) (.call (b + 1) (.tl .x)) (vc t (den z r)) (1 + 2 + 2 + cst z r) :=
      Ev_call P _ (b + 1) (.tl .x) (envCode r) _ (1 + 2) (cst z r) (Ev_tlx P _) hz
    exact Ev_ifn0 P _ (.hd .x) _ _ (1 + 2) (1 + 2 + 2 + cst z r) _ (Ev_hdx P _) hc
  | j + 1 => by
    have ih := disp_nr z s r b hd hz hs j
    rw [hd]
    have hin := Ev_call P (V.cons (vcN (j + 1)) (envCode r)) b _ (V.cons (vcN j) (envCode r)) _
      (1 + 2 + 2 + (1 + 2) + 2) _ (Ev_argN P _) ih
    have hcn := Ev_cn P (V.cons (vcN (j + 1)) (envCode r)) _ _ _ (V.cons (vcN j) (envCode r)) _ (1 + 2 + 2 + (1 + 2) + 2)
      hin (Ev_argN P _)
    have hc := Ev_call P (V.cons (vcN (j + 1)) (envCode r)) (b + 2) _ _ _ _ _ hcn
      (hs (nrec (den z r) (fun i acc => den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) j) j)
    exact Ev_ifn1 P _ (.hd .x) _ _ (1 + 2) _ _ .nil (vcN j) (Ev_hdx P _) hc

theorem ok_natrec {t : Ty} (n : Tm G .nat) (z : Tm G t) (s : Tm (t :: .nat :: G) t) (hn : CompOK P n) (hz : CompOK P z)
    (hs : CompOK P s) : CompOK P (.natrec n z s) := by
  intro b r h
  have hd : nthE P b = dNR b := h.1
  have hzb : nthE P (b + 1) = (comp z (b + 3)).1 := h.2.1
  have hsb : nthE P (b + 1 + 1) = (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 := h.2.2.1
  have ⟨h1, h23⟩ := inP_app P _ _ (b + 1 + 1 + 1) h.2.2.2
  have ⟨h2, h3⟩ := inP_app P _ _ _ h23
  have ez := hz (b + 3) r h1
  rw [← hzb] at ez
  have es : forall (acc : Ty.D t) (i : Nat), Ev P (envCode (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r)))
      (nthE P (b + 2)) (vc t (den s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))))
      (cst s (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r))) := by
    intro acc i
    have e := hs _ (Env.cons (t := t) acc (Env.cons (t := Ty.nat) i r)) h2
    rw [← hsb] at e
    exact e
  exact Ev_call P (envCode r) b _ _ _ _ _ (Ev_cn P (envCode r) _ _ _ _ _ _ (hn _ r h3) (Ev_x P _))
    (disp_nr P z s r b hd ez es (den n r))

theorem disp_lr {a0 t : Ty} (z : Tm G t) (s : Tm (t :: a0 :: .list a0 :: G) t) (r : Env G) (b : Nat)
    (hd : nthE P b = dLR b) (hz : Ev P (envCode r) (nthE P (b + 1)) (vc t (den z r)) (cst z r))
    (hs : forall (acc : Ty.D t) (x : Ty.D a0) (l : List (Ty.D a0)),
      Ev P (envCode (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) l r)))) (nthE P (b + 2))
      (vc t (den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) l r)))))
      (cst s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) l r))))) :
    forall l : List (Ty.D a0), Ev P (V.cons (vc (.list a0) l) (envCode r)) (nthE P b)
      (vc t (lrec (den z r) (fun x tl acc => den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) l))
      (lrec (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
        (fun x tl q => 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2) + 2 + 2 + q) + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2) + 2 + 2 +
          cst s (Env.cons (t := t)
            (lrec (den z r) (fun x tl acc => den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) tl)
            (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))))) l)
  | [] => by
    rw [hd]
    have hc : Ev P (V.cons (vc (.list a0) []) (envCode r)) (.call (b + 1) (.tl .x)) (vc t (den z r)) (1 + 2 + 2 + cst z r) :=
      Ev_call P _ (b + 1) (.tl .x) (envCode r) _ (1 + 2) (cst z r) (Ev_tlx P _) hz
    exact Ev_ifn0 P _ (.hd .x) _ _ (1 + 2) (1 + 2 + 2 + cst z r) _ (Ev_hdx P _) hc
  | x :: l => by
    have ih := disp_lr z s r b hd hz hs l
    rw [hd]
    have hin := Ev_call P (V.cons (vc (.list a0) (x :: l)) (envCode r)) b _ (V.cons (vc (.list a0) l) (envCode r)) _
      (1 + 2 + 2 + (1 + 2) + 2) _ (Ev_argN P _) ih
    have hcn := Ev_cn P (V.cons (vc (.list a0) (x :: l)) (envCode r)) _ _ _
      (V.cons (vc a0 x) (V.cons (vc (.list a0) l) (envCode r))) _ (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2) hin (Ev_argL P _)
    have hc := Ev_call P (V.cons (vc (.list a0) (x :: l)) (envCode r)) (b + 2) _ _ _ _ _ hcn
      (hs (lrec (den z r) (fun x tl acc => den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) l) x l)
    exact Ev_ifn1 P _ (.hd .x) _ _ (1 + 2) _ _ (vc a0 x) (vc (.list a0) l) (Ev_hdx P _) hc

theorem ok_listrec {a0 t : Ty} (l : Tm G (.list a0)) (z : Tm G t) (s : Tm (t :: a0 :: .list a0 :: G) t) (hl : CompOK P l)
    (hz : CompOK P z) (hs : CompOK P s) : CompOK P (.listrec l z s) := by
  intro b r h
  have hd : nthE P b = dLR b := h.1
  have hzb : nthE P (b + 1) = (comp z (b + 3)).1 := h.2.1
  have hsb : nthE P (b + 1 + 1) = (comp s ((b + 3) + (comp z (b + 3)).2.length)).1 := h.2.2.1
  have ⟨h1, h23⟩ := inP_app P _ _ (b + 1 + 1 + 1) h.2.2.2
  have ⟨h2, h3⟩ := inP_app P _ _ _ h23
  have ez := hz (b + 3) r h1
  rw [← hzb] at ez
  have es : forall (acc : Ty.D t) (x : Ty.D a0) (tl : List (Ty.D a0)),
      Ev P (envCode (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) (nthE P (b + 2))
      (vc t (den s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))))
      (cst s (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r)))) := by
    intro acc x tl
    have e := hs _ (Env.cons (t := t) acc (Env.cons (t := a0) x (Env.cons (t := Ty.list a0) tl r))) h2
    rw [← hsb] at e
    exact e
  exact Ev_call P (envCode r) b _ _ _ _ _ (Ev_cn P (envCode r) _ _ _ _ _ _ (hl _ r h3) (Ev_x P _))
    (disp_lr P z s r b hd ez es (den l r))

end

end Found.Pnp2973

#print axioms Found.Pnp2973.disp_nr
#print axioms Found.Pnp2973.ok_natrec
#print axioms Found.Pnp2973.disp_lr
#print axioms Found.Pnp2973.ok_listrec

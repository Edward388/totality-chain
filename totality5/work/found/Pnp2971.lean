/-
  T330 piece 2971. found/Pnp2971 -- cell 3, step C3-7 (s3, TL3b): the step count of compiled TL terms, and the
  correctness of the compiler on the forms that bind nothing.
  cst t rho is the exact step count of the compiled term (it follows the counting of the big-step semantics). CompOK P t
  says: whenever the program holds the bodies of comp t b from index b on, the compiled expression evaluates on the
  environment code to the value code of den t rho in cst t rho steps (from some budget on). A variable reads its value
  from the environment code (get_code). The lemmas ok_var ... ok_ite give CompOK for each form from CompOK of its parts.
    * cst, ctl, tlVk, tlVk_succ, Ev_tlk, get_code, CompOK, ok_var, ok_zero, ok_succ, ok_tt, ok_ff, ok_nil, ok_cons,
      ok_pair, ok_fst, ok_snd, ok_ite.
  CIC dependence: none.
-/
import found.Pnp2969
import found.Pnp2970
namespace Found.Pnp2971
set_option autoImplicit false
open Found.Pnp2963 (V E nthE hdV tlV)
open Found.Pnp2968
open Found.Pnp2969
open Found.Pnp2970

/-- the exact step count of a compiled term. -/
def cst : {G : List Ty} -> {t : Ty} -> Tm G t -> Env G -> Nat
  | _, _, .var v, _ => ctl0 (Var.idx v) + 2
  | _, _, .zero, _ => 1
  | _, _, .succ n, r => 1 + cst n r + 2
  | _, _, .tt, _ => 1 + 1 + 2
  | _, _, .ff, _ => 1
  | _, _, .ite c x y, r => cst c r + 2 + bite (cst x r) (cst y r) (den c r)
  | _, _, .nil, _ => 1
  | _, _, .cons a l, r => cst a r + cst l r + 2
  | _, _, .pair a l, r => cst a r + cst l r + 2
  | _, _, .fst p, r => cst p r + 2
  | _, _, .snd p, r => cst p r + 2
  | _, _, .lett a t, r => cst a r + 1 + 2 + 2 + cst t (.cons (den a r) r)
  | _, _, .natcase n z s, r => cst n r + 1 + 2 + 2 +
      ncase (1 + 2 + 2 + (1 + 2 + 2 + cst z r)) (fun i => 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2 + 2 + cst s (.cons i r))) (den n r)
  | _, _, .listcase l z s, r => cst l r + 1 + 2 + 2 +
      lcase (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
        (fun a tl => 1 + 2 + 2 + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 + cst s (.cons a (.cons tl r)))) (den l r)
  | _, _, .natrec n z s, r => cst n r + 1 + 2 + 2 +
      nrec (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
        (fun j q => 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2) + 2 + 2 + q) + (1 + 2 + 2 + (1 + 2) + 2) + 2 + 2 +
          cst s (.cons (nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) j) (.cons j r)))) (den n r)
  | _, _, .listrec l z s, r => cst l r + 1 + 2 + 2 +
      lrec (1 + 2 + 2 + (1 + 2 + 2 + cst z r))
        (fun a tl q => 1 + 2 + 2 + ((1 + 2 + 2 + (1 + 2) + 2 + 2 + q) + (1 + 2 + 2 + (1 + 2 + 2 + (1 + 2) + 2) + 2) + 2 + 2 +
          cst s (.cons (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl) (.cons a (.cons tl r)))))
        (den l r)
where
  ctl0 : Nat -> Nat
    | 0 => 1
    | k + 1 => ctl0 k + 2

def tlVk : Nat -> V -> V
  | 0, v => v
  | k + 1, v => tlV (tlVk k v)

theorem tlVk_succ : forall (k : Nat) (v : V), tlVk (k + 1) v = tlVk k (tlV v)
  | 0, _ => rfl
  | k + 1, v => by
    show tlV (tlVk (k + 1) v) = tlV (tlVk k (tlV v))
    rw [tlVk_succ k v]

theorem Ev_tlk (P : List E) (x : V) : forall k : Nat, Ev P x (tlk k .x) (tlVk k x) (cst.ctl0 k)
  | 0 => Ev_x P x
  | k + 1 => Ev_tl P x _ _ _ (Ev_tlk P x k)

theorem get_code : forall {G : List Ty} {t : Ty} (v : Var G t) (r : Env G), hdV (tlVk (Var.idx v) (envCode r)) = vc t (r.get v)
  | _, _, .z, .cons _ _ => rfl
  | _, _, .s v, .cons a r => by
    show hdV (tlVk (Var.idx v + 1) (envCode (Env.cons a r))) = vc _ (Env.get r v)
    rw [tlVk_succ]
    exact get_code v r

def CompOK (P : List E) {G : List Ty} {t : Ty} (tm : Tm G t) : Prop :=
  forall (b : Nat) (r : Env G), InP P b (comp tm b).2 -> Ev P (envCode r) (comp tm b).1 (vc t (den tm r)) (cst tm r)

section
variable (P : List E) {G : List Ty}

theorem ok_var {t : Ty} (v : Var G t) : CompOK P (.var v) := by
  intro b r _
  have h := Ev_hd P (envCode r) _ _ _ (Ev_tlk P (envCode r) (Var.idx v))
  rw [get_code v r] at h
  exact h

theorem ok_zero : CompOK P (G := G) .zero := fun _ r _ => Ev_nl P (envCode r)
theorem ok_ff : CompOK P (G := G) .ff := fun _ r _ => Ev_nl P (envCode r)
theorem ok_tt : CompOK P (G := G) .tt := fun _ r _ => Ev_cn P (envCode r) _ _ _ _ _ _ (Ev_nl P _) (Ev_nl P _)
theorem ok_nil {t : Ty} : CompOK P (G := G) (.nil (t := t)) := fun _ r _ => Ev_nl P (envCode r)

theorem ok_succ (n : Tm G .nat) (hn : CompOK P n) : CompOK P (.succ n) :=
  fun b r h => Ev_cn P (envCode r) _ _ _ _ _ _ (Ev_nl P _) (hn b r h)

theorem ok_cons {t : Ty} (a : Tm G t) (l : Tm G (.list t)) (ha : CompOK P a) (hl : CompOK P l) : CompOK P (.cons a l) := by
  intro b r h
  have ⟨h1, h2⟩ := inP_app P _ _ b h
  exact Ev_cn P (envCode r) _ _ _ _ _ _ (ha b r h1) (hl _ r h2)

theorem ok_pair {a0 b0 : Ty} (a : Tm G a0) (l : Tm G b0) (ha : CompOK P a) (hl : CompOK P l) : CompOK P (.pair a l) := by
  intro b r h
  have ⟨h1, h2⟩ := inP_app P _ _ b h
  exact Ev_cn P (envCode r) _ _ _ _ _ _ (ha b r h1) (hl _ r h2)

theorem ok_fst {a0 b0 : Ty} (p : Tm G (.prod a0 b0)) (hp : CompOK P p) : CompOK P (.fst p) :=
  fun b r h => Ev_hd P (envCode r) _ _ _ (hp b r h)

theorem ok_snd {a0 b0 : Ty} (p : Tm G (.prod a0 b0)) (hp : CompOK P p) : CompOK P (.snd p) :=
  fun b r h => Ev_tl P (envCode r) _ _ _ (hp b r h)

theorem ok_ite {t : Ty} (c : Tm G .bool) (x y : Tm G t) (hc : CompOK P c) (hx : CompOK P x) (hy : CompOK P y) :
    CompOK P (.ite c x y) := by
  intro b r h
  have ⟨h1, h23⟩ := inP_app P _ _ b h
  have ⟨h2, h3⟩ := inP_app P _ _ _ h23
  have ec := hc b r h1
  have ex := hx _ r h2
  have ey := hy _ r h3
  show Ev P (envCode r) (.ifn (comp c b).1 (comp y ((b + (comp c b).2.length) + (comp x (b + (comp c b).2.length)).2.length)).1
      (comp x (b + (comp c b).2.length)).1) (vc t (bite (den x r) (den y r) (den c r)))
    (cst c r + 2 + bite (cst x r) (cst y r) (den c r))
  revert ec
  cases den c r with
  | false => exact fun ec => Ev_ifn0 P (envCode r) _ _ _ _ _ _ ec ey
  | true => exact fun ec => Ev_ifn1 P (envCode r) _ _ _ _ _ _ .nil .nil ec ex

end

end Found.Pnp2971

#print axioms Found.Pnp2971.tlVk_succ
#print axioms Found.Pnp2971.Ev_tlk
#print axioms Found.Pnp2971.get_code
#print axioms Found.Pnp2971.ok_var
#print axioms Found.Pnp2971.ok_zero
#print axioms Found.Pnp2971.ok_ff
#print axioms Found.Pnp2971.ok_tt
#print axioms Found.Pnp2971.ok_nil
#print axioms Found.Pnp2971.ok_succ
#print axioms Found.Pnp2971.ok_cons
#print axioms Found.Pnp2971.ok_pair
#print axioms Found.Pnp2971.ok_fst
#print axioms Found.Pnp2971.ok_snd
#print axioms Found.Pnp2971.ok_ite

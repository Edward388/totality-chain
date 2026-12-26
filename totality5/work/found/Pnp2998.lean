/-
  T330 piece 2998. found/Pnp2998 -- cell 3, step C3-7 (s3, TL6a): bounding the computed size of TL terms by parts.
  tsz of Pnp2985 is a maximum over the evaluation. For every term former there is an introduction lemma: if the
  result and environment codes, the parts, and every recursion step stay below M, then tsz stays below M (tsz_*_le).
  The recursion steps are given as lrec/nrec conjunctions (the forms of Pnp2985) or, uniformly, for all arguments
  (nrecT_of, lrecT_of).
    * nrec_mx_le, lrec_mx_le, nrecT_of, lrecT_of, tsz_var_le, tsz_zero_le, tsz_succ_le, tsz_ite_le, tsz_nil_le, tsz_cons_le,
      tsz_pair_le, tsz_fst_le, tsz_snd_le, tsz_lett_le, tsz_natcase_le, tsz_listcase_le, tsz_natrec_le, tsz_listrec_le.
  CIC dependence: none.
-/
import found.Pnp2985
namespace Found.Pnp2998
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2975 (mx mx_le)
open Found.Pnp2985 (bdz tsz)

theorem nrec_mx_le (M : Nat) (A : Nat -> Nat) : forall k, (forall j, j < k -> A j <= M) -> nrec 0 (fun j q => mx q (A j)) k <= M
  | 0, _ => Nat.zero_le M
  | k + 1, h => mx_le _ _ _ (nrec_mx_le M A k (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem lrec_mx_le {X : Type} (M : Nat) (A : X -> List X -> Nat) : forall l : List X,
    lrec True (fun x tl q => q /\ A x tl <= M) l -> lrec 0 (fun x tl q => mx q (A x tl)) l <= M
  | [], _ => Nat.zero_le M
  | _x :: l, h => mx_le _ _ _ (lrec_mx_le M A l h.1) h.2

theorem nrecT_of (P : Nat -> Prop) (h : forall j, P j) : forall k, (forall j, j < k -> P j)
  | _, j, _ => h j

theorem lrecT_of {X : Type} (P : X -> List X -> Prop) (h : forall x tl, P x tl) : forall l : List X, lrec True (fun x tl q => q /\ P x tl) l
  | [] => True.intro
  | x :: l => ⟨lrecT_of P h l, h x l⟩

section
variable {G : List Ty} (M : Nat)

theorem tsz_var_le {t : Ty} (v : Var G t) (r : Env G) (hb : bdz (envCode r) (vc t (den (.var v) r)) <= M) :
    tsz (.var v) r <= M := hb

theorem tsz_zero_le (r : Env G) (hb : bdz (envCode r) (vc .nat (den (G := G) .zero r)) <= M) : tsz (G := G) .zero r <= M := hb

theorem tsz_succ_le (n : Tm G .nat) (r : Env G) (hb : bdz (envCode r) (vc .nat (den (.succ n) r)) <= M) (hn : tsz n r <= M) :
    tsz (.succ n) r <= M := mx_le _ _ _ hb hn

theorem tsz_ite_le {t : Ty} (c : Tm G .bool) (x y : Tm G t) (r : Env G) (hb : bdz (envCode r) (vc t (den (.ite c x y) r)) <= M)
    (hc : tsz c r <= M) (hx : tsz x r <= M) (hy : tsz y r <= M) : tsz (.ite c x y) r <= M := by
  refine mx_le _ _ _ hb (mx_le _ _ _ hc ?_)
  show bite (tsz x r) (tsz y r) (den c r) <= M
  cases den c r
  · exact hy
  · exact hx

theorem tsz_nil_le {t : Ty} (r : Env G) (hb : bdz (envCode r) (vc (.list t) (den (G := G) (Tm.nil (t := t)) r)) <= M) :
    tsz (G := G) (Tm.nil (t := t)) r <= M := hb

theorem tsz_cons_le {t : Ty} (a : Tm G t) (l : Tm G (.list t)) (r : Env G) (hb : bdz (envCode r) (vc (.list t) (den (.cons a l) r)) <= M)
    (ha : tsz a r <= M) (hl : tsz l r <= M) : tsz (.cons a l) r <= M := mx_le _ _ _ hb (mx_le _ _ _ ha hl)

theorem tsz_pair_le {t1 t2 : Ty} (a : Tm G t1) (l : Tm G t2) (r : Env G) (hb : bdz (envCode r) (vc (.prod t1 t2) (den (.pair a l) r)) <= M)
    (ha : tsz a r <= M) (hl : tsz l r <= M) : tsz (.pair a l) r <= M := mx_le _ _ _ hb (mx_le _ _ _ ha hl)

theorem tsz_fst_le {t1 t2 : Ty} (p : Tm G (.prod t1 t2)) (r : Env G) (hb : bdz (envCode r) (vc t1 (den (.fst p) r)) <= M)
    (hp : tsz p r <= M) : tsz (.fst p) r <= M := mx_le _ _ _ hb hp

theorem tsz_snd_le {t1 t2 : Ty} (p : Tm G (.prod t1 t2)) (r : Env G) (hb : bdz (envCode r) (vc t2 (den (.snd p) r)) <= M)
    (hp : tsz p r <= M) : tsz (.snd p) r <= M := mx_le _ _ _ hb hp

theorem tsz_lett_le {a t : Ty} (e : Tm G a) (tm : Tm (a :: G) t) (r : Env G) (hb : bdz (envCode r) (vc t (den (.lett e tm) r)) <= M)
    (he : tsz e r <= M) (ht : tsz tm (.cons (den e r) r) <= M) : tsz (.lett e tm) r <= M := mx_le _ _ _ hb (mx_le _ _ _ he ht)

theorem tsz_natcase_le {t : Ty} (n : Tm G .nat) (z : Tm G t) (s : Tm (.nat :: G) t) (r : Env G)
    (hb : bdz (envCode r) (vc t (den (.natcase n z s) r)) <= M) (hn : tsz n r <= M)
    (he : (cV (envCode (Env.cons (t := Ty.nat) (den n r) r))).length <= M) (hz : tsz z r <= M)
    (hs : forall i, tsz s (.cons i r) <= M) : tsz (.natcase n z s) r <= M := by
  refine mx_le _ _ _ hb (mx_le _ _ _ hn (mx_le _ _ _ he ?_))
  show ncase (tsz z r) (fun i => tsz s (.cons i r)) (den n r) <= M
  cases (den n r : Nat) with
  | zero => exact hz
  | succ i => exact hs i

theorem tsz_listcase_le {a t : Ty} (l : Tm G (.list a)) (z : Tm G t) (s : Tm (a :: .list a :: G) t) (r : Env G)
    (hb : bdz (envCode r) (vc t (den (.listcase l z s) r)) <= M) (hl : tsz l r <= M)
    (he : (cV (envCode (Env.cons (den l r) r))).length <= M) (hz : tsz z r <= M)
    (hs : forall x tl, tsz s (.cons x (.cons tl r)) <= M) : tsz (.listcase l z s) r <= M := by
  refine mx_le _ _ _ hb (mx_le _ _ _ hl (mx_le _ _ _ he ?_))
  show lcase (tsz z r) (fun x tl => tsz s (.cons x (.cons tl r))) (den l r) <= M
  cases (den l r : List (Ty.D a)) with
  | nil => exact hz
  | cons x tl => exact hs x tl

theorem tsz_natrec_le {t : Ty} (n : Tm G .nat) (z : Tm G t) (s : Tm (t :: .nat :: G) t) (r : Env G)
    (hb : bdz (envCode r) (vc t (den (.natrec n z s) r)) <= M) (hn : tsz n r <= M)
    (he : (cV (envCode (Env.cons (t := Ty.nat) (den n r) r))).length <= M) (hz : tsz z r <= M)
    (hs : forall j : Nat, Nat.lt j (den n r) -> tsz s (.cons (nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) j) (.cons j r)) <= M) :
    tsz (.natrec n z s) r <= M :=
  mx_le _ _ _ hb (mx_le _ _ _ hn (mx_le _ _ _ he (mx_le _ _ _ hz (nrec_mx_le M _ (den n r) hs))))

theorem tsz_listrec_le {a t : Ty} (l : Tm G (.list a)) (z : Tm G t) (s : Tm (t :: a :: .list a :: G) t) (r : Env G)
    (hb : bdz (envCode r) (vc t (den (.listrec l z s) r)) <= M) (hl : tsz l r <= M)
    (he : (cV (envCode (Env.cons (den l r) r))).length <= M) (hz : tsz z r <= M)
    (hs : lrec True (fun x tl q => q /\ tsz s (.cons (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl)
      (.cons x (.cons tl r))) <= M) (den l r)) :
    tsz (.listrec l z s) r <= M :=
  mx_le _ _ _ hb (mx_le _ _ _ hl (mx_le _ _ _ he (mx_le _ _ _ hz (lrec_mx_le M _ (den l r) hs))))

end

end Found.Pnp2998

#print axioms Found.Pnp2998.nrec_mx_le
#print axioms Found.Pnp2998.lrec_mx_le
#print axioms Found.Pnp2998.nrecT_of
#print axioms Found.Pnp2998.lrecT_of
#print axioms Found.Pnp2998.tsz_var_le
#print axioms Found.Pnp2998.tsz_zero_le
#print axioms Found.Pnp2998.tsz_succ_le
#print axioms Found.Pnp2998.tsz_ite_le
#print axioms Found.Pnp2998.tsz_nil_le
#print axioms Found.Pnp2998.tsz_cons_le
#print axioms Found.Pnp2998.tsz_pair_le
#print axioms Found.Pnp2998.tsz_fst_le
#print axioms Found.Pnp2998.tsz_snd_le
#print axioms Found.Pnp2998.tsz_lett_le
#print axioms Found.Pnp2998.tsz_natcase_le
#print axioms Found.Pnp2998.tsz_listcase_le
#print axioms Found.Pnp2998.tsz_natrec_le
#print axioms Found.Pnp2998.tsz_listrec_le

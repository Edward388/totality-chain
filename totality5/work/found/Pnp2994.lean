/-
  T330 piece 2994. found/Pnp2994 -- cell 3, step C3-7 (s3, TL5i): the whole zeta pass of window 4 as a TL term.
  mapST cuts a list into one-element blocks (den_mapS); zetaT k l repeats stageT k times on them and takes the first
  block. On the leaf list of a full tree of depth k its meaning is the leaf list of window 4's zeta transform
  (den_zetaT). The k stages are followed through zeta_iterT, the TL form of zeta_iter of Pnp2991, with the evenness of
  every merged list (ev_pairs).
    * mapST, zetaT, den_mapS, stF, zeta_iterT, den_zetaT.
  CIC dependence: none.
-/
import found.Pnp2993
namespace Found.Pnp2994
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2987
open Found.Pnp2989
open Found.Pnp2990
open Found.Pnp2991
open Found.Pnp2993
open LibAccZetaTree (BT Full zeta)

section
variable {G : List Ty}

def mapST (l : Tm G (.list .nat)) : Tm G (.list (.list .nat)) := .listrec l .nil (.cons (.cons (.var (.s .z)) .nil) (.var .z))

def zetaT (k : Tm G .nat) (l : Tm G (.list .nat)) : Tm G (.list .nat) := hdT .nil (.natrec k (mapST l) (stageT (.var .z)))

theorem den_mapS (l : Tm G (.list .nat)) (r : Env G) : den (mapST l) r = mapS (den l r) := by
  show lrec [] (fun x _ acc => [x] :: acc) (den l r) = _
  generalize den l r = u
  induction u with
  | nil => rfl
  | cons x u ih =>
    show [x] :: lrec [] (fun x _ acc => [x] :: acc) u = [x] :: mapS u
    rw [ih]

/-- the step function of the natrec in zetaT. -/
def stF (r : Env G) (i : Nat) (acc : List (List Nat)) : List (List Nat) :=
  den (G := Ty.list (Ty.list Ty.nat) :: Ty.nat :: G) (stageT (.var .z)) (Env.cons acc (Env.cons i r))

theorem zeta_iterT (r : Env G) : forall (j m : Nat) (t : BT), Full (m + j) t ->
    nrec (mapS (lv t)) (stF r) j = mapZ (cut m t)
  | 0, m, t, h => (cut_leaves m t h).symm
  | j + 1, m, t, h => by
    have h1 : Full ((m + 1) + j) t := by rw [succ_add']; exact h
    have h2 : Full ((j + 1) + m) t := by rw [Nat.add_comm]; exact h
    have ih := zeta_iterT r j (m + 1) t h1
    rw [cut_succ j m t h2] at ih
    have hev : EvL (A := List Nat) (nrec (mapS (lv t)) (stF r) j) :=
      (congrArg (EvL (A := List Nat)) ih).mpr (ev_pairs j _ (allF_cut (j + 1) m t h2))
    show stF r j (nrec (mapS (lv t)) (stF r) j) = _
    exact (den_stage (.var .z) (Env.cons (t := Ty.list (Ty.list Ty.nat)) (nrec (mapS (lv t)) (stF r) j) (Env.cons (t := Ty.nat) j r)) hev).trans
      ((congrArg stage ih).trans (stage_pairs j _ (allF_cut (j + 1) m t h2)))

/-- **the meaning of the zeta pass.** -/
theorem den_zetaT (k : Tm G .nat) (l : Tm G (.list .nat)) (r : Env G) (t : BT) (K : Nat) (hK : den k r = K)
    (h : Full K t) (hl : den l r = lv t) : den (zetaT k l) r = lv (zeta t) := by
  have h0 : Full (0 + K) t := by rw [Nat.zero_add]; exact h
  have e := zeta_iterT r K 0 t h0
  have e2 : den (mapST l) r = mapS (lv t) := (den_mapS l r).trans (congrArg mapS hl)
  show lcase [] (fun x _ => x) (nrec (den (mapST l) r) (stF r) (den k r)) = _
  rw [hK]
  exact (congrArg (fun z => lcase [] (fun x _ => x) (nrec z (stF r) K)) e2).trans (congrArg (lcase [] (fun x _ => x)) e)

end

end Found.Pnp2994

#print axioms Found.Pnp2994.den_mapS
#print axioms Found.Pnp2994.zeta_iterT
#print axioms Found.Pnp2994.den_zetaT

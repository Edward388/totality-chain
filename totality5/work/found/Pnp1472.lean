/-
  T330 piece 1472. found/Pnp1472 -- the recursive value list (route (a)-2, PNP_MAP note 91 progress 106
  design): for item block numbers blk 0, blk 1, ... the list wRec n gives item i the value
  F (blk i) of its predecessors read through J, g and the list of the earlier items wRec i. It is
  wOf blk (vR ...) n of Pnp1466, so the cover results apply to it. When the block numbers increase and
  every predecessor is smaller than its block, lk on the earlier items agrees with lk on the whole list
  for the predecessors (lk_pre), so wRec n is consistent in the sense of Pnp1279 as soon as every item
  block is off J and covered (cons_rec).

  wRec, vR, wrec_wOf, lk_app_ne, inc_ge, lk_pre, look_congr, cons_rec.
    * wRec, vR; wrec_wOf, lk_app_ne, inc_ge, lk_pre, look_congr, cons_rec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1470

namespace Found.Pnp1472

open Found.Pnp690 (look)
open Found.Pnp1279 (CovW Cons vw lk beq_self)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1466 (wOf)
open Found.Pnp1470 (cons_wOf)

/-- The list of the first n items with recursively computed values. -/
def wRec {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (blk : Nat -> Nat) : Nat -> List (Prod Nat α)
  | 0 => []
  | n + 1 => wRec d pr F J g blk n ++ [(blk n, F (blk n) (look (vw d J g (wRec d pr F J g blk n)) (pr (blk n))))]

/-- The value of item i. -/
def vR {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (blk : Nat -> Nat) (i : Nat) : α :=
  F (blk i) (look (vw d J g (wRec d pr F J g blk i)) (pr (blk i)))

theorem wrec_wOf {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (blk : Nat -> Nat) : forall n, wRec d pr F J g blk n = wOf blk (vR d pr F J g blk) n
  | 0 => rfl
  | n + 1 => by
    show wRec d pr F J g blk n ++ [(blk n, vR d pr F J g blk n)] = wOf blk (vR d pr F J g blk) n ++ _
    rw [wrec_wOf d pr F J g blk n]

theorem lk_app_ne {α : Type} (u : Nat) (e : Prod Nat α) (h : Nat.beq e.1 u = false) :
    forall l : List (Prod Nat α), lk (l ++ [e]) u = lk l u
  | [] => by show (match Nat.beq e.1 u with | true => some e.2 | false => lk [] u) = lk [] u; rw [h]
  | f :: l => by
    show (match Nat.beq f.1 u with | true => some f.2 | false => lk (l ++ [e]) u) =
      (match Nat.beq f.1 u with | true => some f.2 | false => lk l u)
    cases Nat.beq f.1 u with
    | true => rfl
    | false => exact lk_app_ne u e h l

theorem inc_ge (blk : Nat -> Nat) (n i : Nat) (hinc : forall t, t + 1 < n -> blk t < blk (t + 1)) :
    forall d, i + d < n -> blk i <= blk (i + d)
  | 0, _ => Nat.le_refl _
  | d + 1, h => Nat.le_trans (inc_ge blk n i hinc d (Nat.lt_of_succ_lt h))
      (Nat.le_of_lt (hinc (i + d) h))

theorem lk_pre {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (blk : Nat -> Nat) (n i u : Nat) (hinc : forall t, t + 1 < n -> blk t < blk (t + 1)) (hu : u < blk i) :
    forall e, i + e <= n -> lk (wRec d pr F J g blk (i + e)) u = lk (wRec d pr F J g blk i) u
  | 0, _ => rfl
  | e + 1, h => by
    show lk (wRec d pr F J g blk (i + e) ++ _) u = _
    have ge : blk i <= blk (i + e) := inc_ge blk n i hinc e h
    rw [lk_app_ne u _ (nb_gt _ _ (Nat.lt_of_lt_of_le hu ge))]
    exact lk_pre d pr F J g blk n i u hinc hu e (Nat.le_of_succ_le h)

theorem look_congr {α : Type} (f f' : Nat -> α) : forall l : List Nat, (forall u, u ∈ l -> f u = f' u) -> look f l = look f' l
  | [], _ => rfl
  | u :: l, h => by
    show f u :: look f l = f' u :: look f' l
    rw [h u (List.Mem.head _), look_congr f f' l (fun v hv => h v (List.Mem.tail _ hv))]

theorem cons_rec {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (blk : Nat -> Nat) (n : Nat) (hinc : forall t, t + 1 < n -> blk t < blk (t + 1))
    (hlt : forall i, i < n -> forall u, u ∈ pr (blk i) -> u < blk i)
    (hJ : forall i, i < n -> J (blk i) = false)
    (hC : forall i, i < n -> CovW pr J (wOf blk (vR d pr F J g blk) n) (blk i)) :
    Cons d pr F J g (wRec d pr F J g blk n) := by
  rw [wrec_wOf d pr F J g blk n]
  refine cons_wOf d pr F J g blk (vR d pr F J g blk) n hJ hC (fun i hi => ?_)
  rw [<- wrec_wOf d pr F J g blk n]
  show F (blk i) (look (vw d J g (wRec d pr F J g blk i)) (pr (blk i))) = _
  obtain ⟨e, he⟩ := Found.Pnp1466.ex_add i n hi
  have eq : n = i + (e + 1) := by rw [he, Nat.add_assoc, Nat.add_comm 1 e]
  have hle : i + (e + 1) <= n := by rw [eq]; exact Nat.le_refl _
  refine congrArg (F (blk i)) (look_congr _ _ (pr (blk i)) (fun u hu => ?_))
  show (match J u with | true => g u | false => match lk (wRec d pr F J g blk i) u with | some a => a | none => d) =
    (match J u with | true => g u | false => match lk (wRec d pr F J g blk n) u with | some a => a | none => d)
  rw [eq, lk_pre d pr F J g blk n i u hinc (hlt i hi u hu) (e + 1) hle]

end Found.Pnp1472

#print axioms Found.Pnp1472.wrec_wOf
#print axioms Found.Pnp1472.lk_app_ne
#print axioms Found.Pnp1472.inc_ge
#print axioms Found.Pnp1472.lk_pre
#print axioms Found.Pnp1472.look_congr
#print axioms Found.Pnp1472.cons_rec

/-
  T330 piece 498. found/Pnp498 -- the next-level circuit has width k (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3; the region constraints are k-CNFs, so the
  bottom fan-in stays k after conjoining them).

  Every clause of the region CNF has at most k literals when k >= 1: the unit clauses of the path
  and the negated long paths of length k (rc_wd). Hence every leaf term of the next-level circuit NX
  has at most k literals (nx_wd).
    * litC_wd, rcF_wd, rc_wd, nx_wd.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp494
import found.Pnp497
import found.Pnp337
import found.Pnp339
import found.Pnp344
import found.Pnp362
import found.Pnp369
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp387
import found.Pnp389
import found.Pnp391
import found.Pnp393
import found.Pnp444
import found.Pnp446
import found.Pnp461
import found.Pnp465
import found.Pnp467
import found.Pnp469
import found.Pnp471
import found.Pnp472
import found.Pnp483
import found.Pnp486
import found.Pnp488
import found.Pnp491
import found.Pnp493

namespace Found.Pnp498

open Found.RootComp (CNF Clause)
open Found.Pnp337 (Term DNF negT negD len_negT)
open Found.Pnp339 (ct)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp389 (renT len_ren)
open Found.Pnp391 (InS)
open Found.Pnp393 (freesK posL)
open Found.Pnp444 (longT long_len)
open Found.Pnp446 (regs)
open Found.Pnp461 (kd pre)
open Found.Pnp465 (allT_mono)
open Found.Pnp467 (layerA)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp483 (fill_len)
open Found.Pnp486 (cut)
open Found.Pnp488 (litC rcF rcAll)
open Found.Pnp491 (RCr selC NX)
open Found.Pnp493 (allT_addC allT_addD)

theorem litC_wd (k : Nat) (hk : 1 <= k) : forall (p : List (Nat × Bool)) (c : Clause), c ∈ litC p -> c.length <= k
  | [], _, h => nomatch h
  | (_, _) :: p, c, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact hk
    | inr h' => exact litC_wd k hk p c h'

theorem rcF_wd (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (m : List Bool)
    (c : Clause), c ∈ rcF k Ds rho p m -> c.length <= k
  | [], _, _, [], _, h => nomatch h
  | [], _, _, _ :: _, c, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact Nat.zero_le k
    | inr h' => exact nomatch h'
  | _ :: _, _, _, [], c, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact Nat.zero_le k
    | inr h' => exact nomatch h'
  | D :: Ds, rho, p, false :: m, c, h => by
    have h' : c ∈ negD (longT k (ct D rho)) ++ rcF k Ds rho p m := h
    cases mem_app_inv _ _ h' with
    | inl h1 =>
      obtain ⟨t, ht, e⟩ := mem_map_inv negT _ c h1
      rw [e, len_negT, long_len k (ct D rho) t ht]
      exact Nat.le_refl k
    | inr h2 => exact rcF_wd k Ds rho p m c h2
  | D :: Ds, rho, p, true :: m, c, h =>
    rcF_wd k Ds (updL rho (cut (ct D rho) p).1) (cut (ct D rho) p).2 m c h

theorem rc_wd (k : Nat) (hk : 1 <= k) (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool))
    (m : List Bool) (c : Clause) (h : c ∈ rcAll k Ds rho p m) : c.length <= k := by
  have h' : c ∈ litC p ++ rcF k Ds rho p m := h
  cases mem_app_inv _ _ h' with
  | inl h1 => exact litC_wd k hk p c h1
  | inr h2 => exact rcF_wd k Ds rho p m c h2

/-- Every leaf term of the next-level circuit has at most k literals. -/
theorem nx_wd (k t : Nat) (hk : 1 <= k) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    AllT (fun s => s.length <= k) (NX k t b f x) := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre (t + 2) b f)) (Found.Pnp365.get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hG := allT_mono _ (fun s : Term => s.length <= k) (fun s hs => hs.2.2) _
    (layerA k (t + 1) (l + d) b f x.1.1 hvl hl hS (x.1.2, x.2) hreg').2
  have hr : forall c, c ∈ RCr k (lvD (pre (t + 2) b f)) x -> c.length <= k := by
    intro c hc
    obtain ⟨c0, hc0, e⟩ := mem_map_inv (renT (posL (freesK 0 x.1.1))) _ c hc
    rw [e, len_ren]
    exact rc_wd k hk _ _ _ _ c0 hc0
  show AllT (fun s => s.length <= k)
    (selC (kd (t + 1) b) (RCr k (lvD (pre (t + 2) b f)) x) t
      (Found.Pnp466.GR k (t + 1) b f x.1.1 (x.1.2, x.2)))
  cases kd (t + 1) b with
  | false => exact allT_addC _ _ (fun c hc => by rw [len_negT]; exact hr c hc) _ hG
  | true => exact allT_addD _ _ (fun _ _ _ _ => hk) (t + 1) _ hG

end Found.Pnp498

#print axioms Found.Pnp498.litC_wd
#print axioms Found.Pnp498.rcF_wd
#print axioms Found.Pnp498.rc_wd
#print axioms Found.Pnp498.nx_wd

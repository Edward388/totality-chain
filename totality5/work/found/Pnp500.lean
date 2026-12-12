/-
  T330 piece 500. found/Pnp500 -- the next-level circuit keeps the invariant (route W, algorithmic
  side: Impagliazzo, Matthews and Paturi 2012, Section 3; Lemma 3.4 iterated with the region
  constraints inside the circuits).

  For a choice x of a star set at a level of depth t + 2, the next-level circuit NX x has consistent
  leaf terms of at most k literals on the stars of x (nx_ok, the Ok of Pnp469), and at most
  |lvD f| * (|p| + |Ds| 2^k + 2) leaves, where Ds are the leaf DNFs of the level and p the path of x
  (nx_lv).
    * mul_mono, le_mul_succ, nx_ok, nx_lv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp499
import found.Pnp496
import found.Pnp469
import found.Pnp366
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp387
import found.Pnp389
import found.Pnp391
import found.Pnp393
import found.Pnp439
import found.Pnp446
import found.Pnp461
import found.Pnp468
import found.Pnp471
import found.Pnp472
import found.Pnp475
import found.Pnp491
import found.Pnp494
import found.Pnp497
import found.Pnp498

namespace Found.Pnp500

open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp389 (renT)
open Found.Pnp391 (InS)
open Found.Pnp393 (freesK posL)
open Found.Pnp439 (p2)
open Found.Pnp446 (regs)
open Found.Pnp461 (kd pre)
open Found.Pnp468 (lv_GR)
open Found.Pnp469 (Ok Choice)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp)
open Found.Pnp475 (len_map')
open Found.Pnp491 (RCr selC NX lay_GR)
open Found.Pnp494 (nx_inS)
open Found.Pnp496 (lv_addC lv_addD)
open Found.Pnp497 (rc_len)
open Found.Pnp498 (nx_wd)
open Found.Pnp499 (nx_cst)

theorem mul_mono (a b : Nat) (h : a <= b) : forall c : Nat, a * c <= b * c
  | 0 => Nat.le_refl 0
  | c + 1 => Nat.add_le_add (mul_mono a b h c) h

theorem mul_mono_r (a : Nat) : forall b c : Nat, b <= c -> a * b <= a * c
  | b, c, h => by
    rw [Nat.mul_comm a b, Nat.mul_comm a c]
    exact mul_mono b c h a

theorem le_mul_succ (n c : Nat) : n <= n * (c + 1) := by
  show n <= n * c + n
  exact Nat.le_add_left n _

/-- The next-level circuit satisfies the leaf-term invariant on the stars. -/
theorem nx_ok (k t : Nat) (hk : 1 <= k) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    AllT (Ok (stars x.1.1) k) (NX k t b f x) := fun D hD s hs =>
  ⟨nx_cst k t b f l d hl hS u hu x hx D hD s hs, nx_inS k t b f l d hl hS u hu x hx D hD s hs,
    nx_wd k t hk b f l d hl hS u hu x hx D hD s hs⟩

/-- The next-level circuit has at most |lvD f| (|p| + |Ds| 2^k + 2) leaves. -/
theorem nx_lv (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    (lvD (NX k t b f x)).length <=
      (lvD f).length * ((x.1.2.length + ((lvD (pre (t + 2) b f)).length * p2 k + 1)) + 1) := by
  obtain ⟨bs, _, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre (t + 2) b f)) (Found.Pnp365.get x.1.1) := by rw [ex]; exact hreg
  have hG := lay_GR k t b f l d hl hS u hu x hx
  have hGl := lv_GR k (t + 1) b f hl x.1.1 (x.1.2, x.2) hreg'
  have hC : (RCr k (lvD (pre (t + 2) b f)) x).length <=
      x.1.2.length + ((lvD (pre (t + 2) b f)).length * p2 k + 1) := by
    show ((Found.Pnp488.rcAll k (lvD (pre (t + 2) b f)) (Found.Pnp365.get x.1.1) x.1.2 x.2).map
      (renT (posL (freesK 0 x.1.1)))).length <= _
    rw [len_map']
    exact rc_len k _ _ _ _
  show (lvD (selC (kd (t + 1) b) (RCr k (lvD (pre (t + 2) b f)) x) t
      (Found.Pnp466.GR k (t + 1) b f x.1.1 (x.1.2, x.2)))).length <= _
  cases e : kd (t + 1) b with
  | false =>
    show (lvD (Found.Pnp487.addC _ _)).length <= _
    rw [lv_addC _ (t + 1) b _ hG]
    exact Nat.le_trans hGl (le_mul_succ _ _)
  | true =>
    show (lvD (Found.Pnp490.addD _ (t + 1) _)).length <= _
    refine Nat.le_trans (lv_addD _ t b _ hG e) ?_
    refine Nat.le_trans (mul_mono _ _ hGl _) ?_
    exact mul_mono_r _ _ _ (Nat.succ_le_succ hC)

end Found.Pnp500

#print axioms Found.Pnp500.mul_mono
#print axioms Found.Pnp500.mul_mono_r
#print axioms Found.Pnp500.le_mul_succ
#print axioms Found.Pnp500.nx_ok
#print axioms Found.Pnp500.nx_lv

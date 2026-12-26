/-
  T330 piece 2704. found/Pnp2704 -- W53s attack (epsilon): restriction to a prefix.
  Fix the inputs m, ..., m + d - 1 to 1 (ext m x). Each form then gains the constant tail sum tl a m d (lsum_ext),
  so the gate g restricted to the first m inputs is rg m d g = (g.1, v |-> g.2 (v + tl g.1 m d)): it is again a
  period-6 gate (per_rg) and it is on at x exactly when g is on at ext m x (cnt_rg). AND of the extended input is
  AND of the prefix (and_ext). So a gate list that separates AND on m + d inputs gives one with the same number of
  gates that separates AND on m inputs (restr_sep), and a lower bound on the gates for m inputs holds for every
  larger input length (restr_mono). This is the self-reduction step of attack (epsilon) in PNP_67 (s7d).
    * ext, tl, rg, lsum_low, lsum_ext, cnt_rg, per_rg, and_low, and_ext, restr_sep, restr_mono.
  CIC dependence: none.
-/
import found.Pnp2701
import found.Pnp2694
namespace Found.Pnp2704
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)

/-- Inputs past m set to 1. -/
def ext (m : Nat) (x : Nat -> Bool) (i : Nat) : Bool := cond (Nat.blt i m) (x i) true

/-- The tail sum of a over m, ..., m + d - 1. -/
def tl (a : Nat -> Nat) (m : Nat) : Nat -> Nat
  | 0 => 0
  | d + 1 => tl a m d + a (m + d)

/-- The restricted gate. -/
def rg (m d : Nat) (g : Gate) : Gate := (g.1, fun v => g.2 (v + tl g.1 m d))

theorem ext_lt (m : Nat) (x : Nat -> Bool) (i : Nat) (h : i < m) : ext m x i = x i := by
  have hb : Nat.blt i m = true := Nat.ble_eq_true_of_le h
  exact (congrArg (fun b => cond b (x i) true) hb).trans rfl

theorem ext_hi (m : Nat) (x : Nat -> Bool) (d : Nat) : ext m x (m + d) = true := by
  show cond (Nat.blt (m + d) m) _ true = true
  have hb : Nat.blt (m + d) m = false := by
    cases eb : Nat.blt (m + d) m with
    | false => rfl
    | true =>
      exact absurd (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right m d)) (Nat.le_of_ble_eq_true eb))
        (Nat.not_succ_le_self m)
  rw [hb]
  rfl

theorem lsum_low (a : Nat -> Nat) (m : Nat) (x : Nat -> Bool) : forall n, n ≤ m -> lsum a (ext m x) n = lsum a x n
  | 0, _ => rfl
  | n + 1, h => by
    show lsum a (ext m x) n + cond (ext m x n) (a n) 0 = lsum a x n + cond (x n) (a n) 0
    rw [lsum_low a m x n (Nat.le_of_succ_le h), ext_lt m x n h]

theorem lsum_ext (a : Nat -> Nat) (m : Nat) (x : Nat -> Bool) : forall d, lsum a (ext m x) (m + d) = lsum a x m + tl a m d
  | 0 => lsum_low a m x m (Nat.le_refl m)
  | d + 1 => by
    show lsum a (ext m x) (m + d) + cond (ext m x (m + d)) (a (m + d)) 0 = lsum a x m + (tl a m d + a (m + d))
    rw [lsum_ext a m x d, ext_hi m x d, Nat.add_assoc]
    rfl

theorem cnt_rg (m d : Nat) (x : Nat -> Bool) : forall gs : List Gate,
    cnt (m + d) (ext m x) gs = cnt m x (gs.map (rg m d))
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (lsum g.1 (ext m x) (m + d))) 1 0 + cnt (m + d) (ext m x) gs =
      cond (g.2 (lsum g.1 x m + tl g.1 m d)) 1 0 + cnt m x (gs.map (rg m d))
    rw [lsum_ext, cnt_rg m d x gs]

theorem per_rg (m d : Nat) (gs : List Gate) (hp : Per gs) : Per (gs.map (rg m d)) := by
  intro g' hg' v
  have key : forall l : List Gate, Per l -> forall g', List.Mem g' (l.map (rg m d)) -> forall v, g'.2 (v + 6) = g'.2 v := by
    intro l
    induction l with
    | nil => intro _ g' h; exact nomatch h
    | cons g l ih =>
      intro hl g' h v
      cases h with
      | head =>
        show g.2 (v + 6 + tl g.1 m d) = g.2 (v + tl g.1 m d)
        rw [Nat.add_right_comm]
        exact hl g (.head _) _
      | tail _ h' => exact ih (fun g'' hg'' => hl g'' (.tail _ hg'')) g' h' v
  exact key gs hp g' hg' v

theorem and_low (m : Nat) (x : Nat -> Bool) : forall n, n ≤ m -> LibAccDagAnd.andB (ext m x) n = LibAccDagAnd.andB x n
  | 0, _ => rfl
  | n + 1, h => by
    show (LibAccDagAnd.andB (ext m x) n && ext m x n) = (LibAccDagAnd.andB x n && x n)
    rw [and_low m x n (Nat.le_of_succ_le h), ext_lt m x n h]

theorem and_ext (m : Nat) (x : Nat -> Bool) : forall d, LibAccDagAnd.andB (ext m x) (m + d) = LibAccDagAnd.andB x m
  | 0 => and_low m x m (Nat.le_refl m)
  | d + 1 => by
    show (LibAccDagAnd.andB (ext m x) (m + d) && ext m x (m + d)) = LibAccDagAnd.andB x m
    rw [and_ext m x d, ext_hi m x d, Bool.and_true]

/-- **Restriction keeps separation and the number of gates.** -/
theorem restr_sep (m d : Nat) (gs : List Gate) (hS : Sep (m + d) gs) : Sep m (gs.map (rg m d)) := by
  intro x y hx hy he
  apply hS (ext m x) (ext m y) (by rw [and_ext]; exact hx) (by rw [and_ext]; exact hy)
  rw [cnt_rg, cnt_rg]
  exact he

/-- **A gate lower bound for m inputs holds for every larger input length.** -/
theorem restr_mono (m B : Nat) (hB : forall gs : List Gate, Per gs -> Sep m gs -> B < gs.length) (d : Nat)
    (gs : List Gate) (hp : Per gs) (hS : Sep (m + d) gs) : B < gs.length := by
  have h := hB (gs.map (rg m d)) (per_rg m d gs hp) (restr_sep m d gs hS)
  rw [Found.Pnp2694.len_map'] at h
  exact h

end Found.Pnp2704

#print axioms Found.Pnp2704.ext_lt
#print axioms Found.Pnp2704.ext_hi
#print axioms Found.Pnp2704.lsum_low
#print axioms Found.Pnp2704.lsum_ext
#print axioms Found.Pnp2704.cnt_rg
#print axioms Found.Pnp2704.per_rg
#print axioms Found.Pnp2704.and_low
#print axioms Found.Pnp2704.and_ext
#print axioms Found.Pnp2704.restr_sep
#print axioms Found.Pnp2704.restr_mono

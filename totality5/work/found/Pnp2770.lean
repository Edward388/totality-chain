/-
  T330 piece 2770. found/Pnp2770 -- W53s attack (b2), step b2-1: fixing inputs to one.
  Fix the inputs m, ..., m + j - 1 to one (ext m x). A period-6 gate (a, h) on m + j inputs then acts on the first m
  inputs as the gate (a, v |-> h (v + tl a m j)), where tl a m j is the weight of the fixed inputs (ls_ext, rG_val).
  The shifted gate is again period 6 and the restricted list has the same length; the gate count of the restricted
  list at x equals the count of the original list at ext m x (cnt_rG), and the all-ones input restricts to the
  all-ones input. So a count-keeping input with a zero for the restricted list lifts (cntW_mono): if every period-6
  list of at most B gates on m inputs has such an input, so does every such list on m + j inputs. The least gate
  count that separates AND (the W53cnt threshold) is therefore nondecreasing in the number of inputs.
    * lsum_congr, blt_ge, ext, ext_lt, ext_ge, tl, ls_ext, rG, per_rG, rG_val, cnt_rG, cnt_congr, len_map', per_map,
      CntW, cntW_mono.
  CIC dependence: none.
-/
import found.Pnp2701
namespace Found.Pnp2770
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per)

theorem lsum_congr (a : Nat -> Nat) (x y : Nat -> Bool) : forall m, (forall i, i < m -> x i = y i) -> lsum a x m = lsum a y m
  | 0, _ => rfl
  | m + 1, h => by
    show lsum a x m + cond (x m) (a m) 0 = lsum a y m + cond (y m) (a m) 0
    rw [lsum_congr a x y m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem blt_ge (m j : Nat) : Nat.blt (m + j) m = false := by
  cases h : Nat.blt (m + j) m with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true h) (fun hl => Nat.lt_irrefl m
      (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right m j)) hl))

/-- Inputs at m and above fixed to one. -/
def ext (m : Nat) (x : Nat -> Bool) (i : Nat) : Bool := cond (Nat.blt i m) (x i) true

theorem ext_lt (m : Nat) (x : Nat -> Bool) (i : Nat) (hi : i < m) : ext m x i = x i := by
  have hb : Nat.blt i m = true := Nat.ble_eq_true_of_le hi
  show cond (Nat.blt i m) (x i) true = x i
  rw [hb]
  rfl

theorem ext_ge (m j : Nat) (x : Nat -> Bool) : ext m x (m + j) = true := by
  show cond (Nat.blt (m + j) m) (x (m + j)) true = true
  rw [blt_ge]
  rfl

/-- The weight of the fixed inputs. -/
def tl (a : Nat -> Nat) (m : Nat) : Nat -> Nat
  | 0 => 0
  | j + 1 => tl a m j + a (m + j)

theorem ls_ext (a : Nat -> Nat) (m : Nat) (x : Nat -> Bool) : forall j, lsum a (ext m x) (m + j) = lsum a x m + tl a m j
  | 0 => lsum_congr a _ _ m (fun i hi => ext_lt m x i hi)
  | j + 1 => by
    show lsum a (ext m x) (m + j) + cond (ext m x (m + j)) (a (m + j)) 0 = lsum a x m + (tl a m j + a (m + j))
    rw [ls_ext a m x j, ext_ge, Nat.add_assoc]
    rfl

/-- The restricted gate. -/
def rG (m j : Nat) (g : Gate) : Gate := (g.1, fun v => g.2 (v + tl g.1 m j))

theorem per_rG (m j : Nat) (g : Gate) (hg : forall v, g.2 (v + 6) = g.2 v) : forall v, (rG m j g).2 (v + 6) = (rG m j g).2 v := by
  intro v
  show g.2 (v + 6 + tl g.1 m j) = g.2 (v + tl g.1 m j)
  rw [Nat.add_right_comm, hg]

theorem rG_val (m j : Nat) (g : Gate) (x : Nat -> Bool) : gval m (rG m j g) x = gval (m + j) g (ext m x) := by
  show g.2 (lsum g.1 x m + tl g.1 m j) = g.2 (lsum g.1 (ext m x) (m + j))
  rw [ls_ext]

theorem cnt_rG (m j : Nat) (x : Nat -> Bool) : forall gs : List Gate, cnt m x (gs.map (rG m j)) = cnt (m + j) (ext m x) gs
  | [] => rfl
  | g :: gs => by
    show cond (gval m (rG m j g) x) 1 0 + cnt m x (gs.map (rG m j)) = cond (gval (m + j) g (ext m x)) 1 0 + cnt (m + j) (ext m x) gs
    rw [rG_val, cnt_rG m j x gs]

theorem cnt_congr (n : Nat) (x y : Nat -> Bool) (h : forall i, x i = y i) : forall gs : List Gate, cnt n x gs = cnt n y gs
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (lsum g.1 x n)) 1 0 + cnt n x gs = cond (g.2 (lsum g.1 y n)) 1 0 + cnt n y gs
    rw [lsum_congr g.1 x y n (fun i _ => h i), cnt_congr n x y h gs]

theorem len_map' {A B : Type} (f : A -> B) : forall l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_map' f l)

theorem per_map (m j : Nat) : forall gs : List Gate, Per gs -> Per (gs.map (rG m j))
  | [], _ => fun _ h => nomatch h
  | g :: gs, hp => fun g' hg' => by
    cases hg' with
    | head => exact per_rG m j g (hp g (.head _))
    | tail _ h => exact per_map m j gs (fun g'' h'' => hp g'' (.tail _ h'')) g' h

/-- Every period-6 list of at most B gates on n inputs has a count-keeping input with a zero. -/
def CntW (n B : Nat) : Prop :=
  forall gs : List Gate, Per gs -> gs.length ≤ B ->
    Exists fun x : Nat -> Bool => Exists fun i => i < n /\ x i = false /\
      md 2 (cnt n x gs) = md 2 (cnt n (fun _ => true) gs) /\ md 3 (cnt n x gs) = md 3 (cnt n (fun _ => true) gs)

/-- **More inputs never make it harder.** -/
theorem cntW_mono (m j B : Nat) (h : CntW m B) : CntW (m + j) B := by
  intro gs hp hl
  have hl' : (gs.map (rG m j)).length ≤ B := by rw [len_map']; exact hl
  obtain ⟨x, i, hi, h0, h2, h3⟩ := h (gs.map (rG m j)) (per_map m j gs hp) hl'
  have hone : cnt m (fun _ => true) (gs.map (rG m j)) = cnt (m + j) (fun _ => true) gs := by
    rw [cnt_rG]
    exact cnt_congr _ _ _ (fun k => by
      show cond (Nat.blt k m) true true = true
      cases Nat.blt k m <;> rfl) gs
  refine ⟨ext m x, i, Nat.lt_of_lt_of_le hi (Nat.le_add_right m j), by rw [ext_lt m x i hi]; exact h0, ?_, ?_⟩
  · rw [<- cnt_rG, <- hone]; exact h2
  · rw [<- cnt_rG, <- hone]; exact h3

end Found.Pnp2770

#print axioms Found.Pnp2770.lsum_congr
#print axioms Found.Pnp2770.blt_ge
#print axioms Found.Pnp2770.ext_lt
#print axioms Found.Pnp2770.ext_ge
#print axioms Found.Pnp2770.ls_ext
#print axioms Found.Pnp2770.per_rG
#print axioms Found.Pnp2770.rG_val
#print axioms Found.Pnp2770.cnt_rG
#print axioms Found.Pnp2770.cnt_congr
#print axioms Found.Pnp2770.len_map'
#print axioms Found.Pnp2770.per_map
#print axioms Found.Pnp2770.cntW_mono

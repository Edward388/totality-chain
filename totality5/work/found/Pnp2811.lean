/-
  T330 piece 2811. found/Pnp2811 -- W53s attack (d), step d-5: setting the last inputs to 1 keeps the circuit shape.
  Put ext m x = x on the first m inputs and 1 after. The linear sum on ext m x over m + d inputs is the sum of x over m
  inputs plus a constant tail tl (lsum_ext). AND over m + d inputs of ext m x is AND of x over m inputs (andB_ext).
  So a depth-2 MOD_6 circuit (Top6, Pnp2612) for AND on m + d inputs gives one for AND on m inputs with the same
  number of gates: each gate absorbs its constant tail into its period-6 function (top6_restrict). Restrictions to 1
  are the first move of the random-restriction attack on W53s.
    * ext, tl, lsum_ext0, lsum_ext, andB_ext0, andB_ext, gR, cnt_gR, top6_restrict.
  CIC dependence: none.
-/
import found.Pnp2810
namespace Found.Pnp2811
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2589 (cnt)

def ext (m : Nat) (x : Nat -> Bool) (i : Nat) : Bool := cond (Nat.ble (i + 1) m) (x i) true

def tl (a : Nat -> Nat) (m : Nat) : Nat -> Nat
  | 0 => 0
  | j + 1 => tl a m j + cond (Nat.ble (j + 1) m) 0 (a j)

theorem ble_f (m d : Nat) : Nat.ble (m + d + 1) m = false := by
  cases e : Nat.ble (m + d + 1) m with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right m d)) (Nat.le_of_ble_eq_true e)) (Nat.lt_irrefl m)

theorem lsum_ext0 (a : Nat -> Nat) (m : Nat) (x : Nat -> Bool) : forall j, j ≤ m -> lsum a (ext m x) j = lsum a x j /\ tl a m j = 0
  | 0, _ => ⟨rfl, rfl⟩
  | j + 1, h => by
    have ih := lsum_ext0 a m x j (Nat.le_of_succ_le h)
    have hb : Nat.ble (j + 1) m = true := Nat.ble_eq_true_of_le h
    refine ⟨?_, ?_⟩
    · show lsum a (ext m x) j + cond (cond (Nat.ble (j + 1) m) (x j) true) (a j) 0 = lsum a x j + cond (x j) (a j) 0
      rw [ih.1, hb]
      rfl
    · show tl a m j + cond (Nat.ble (j + 1) m) 0 (a j) = 0
      rw [ih.2, hb]
      rfl

theorem lsum_ext (a : Nat -> Nat) (m : Nat) (x : Nat -> Bool) : forall d, lsum a (ext m x) (m + d) = lsum a x m + tl a m (m + d)
  | 0 => by
    have h := lsum_ext0 a m x m (Nat.le_refl m)
    show lsum a (ext m x) m = lsum a x m + tl a m m
    rw [h.1, h.2]
    rfl
  | d + 1 => by
    show lsum a (ext m x) (m + d) + cond (cond (Nat.ble (m + d + 1) m) (x (m + d)) true) (a (m + d)) 0 =
      lsum a x m + (tl a m (m + d) + cond (Nat.ble (m + d + 1) m) 0 (a (m + d)))
    rw [lsum_ext a m x d, ble_f m d, Nat.add_assoc]
    rfl

theorem andB_ext0 (m : Nat) (x : Nat -> Bool) : forall j, j ≤ m -> LibAccDagAnd.andB (ext m x) j = LibAccDagAnd.andB x j
  | 0, _ => rfl
  | j + 1, h => by
    show (LibAccDagAnd.andB (ext m x) j && cond (Nat.ble (j + 1) m) (x j) true) = (LibAccDagAnd.andB x j && x j)
    rw [andB_ext0 m x j (Nat.le_of_succ_le h), Nat.ble_eq_true_of_le h]
    rfl

theorem andB_ext (m : Nat) (x : Nat -> Bool) : forall d, LibAccDagAnd.andB (ext m x) (m + d) = LibAccDagAnd.andB x m
  | 0 => andB_ext0 m x m (Nat.le_refl m)
  | d + 1 => by
    show (LibAccDagAnd.andB (ext m x) (m + d) && cond (Nat.ble (m + d + 1) m) (x (m + d)) true) = LibAccDagAnd.andB x m
    rw [andB_ext m x d, ble_f m d]
    show (LibAccDagAnd.andB x m && true) = LibAccDagAnd.andB x m
    cases LibAccDagAnd.andB x m <;> rfl

/-- A gate with its constant tail absorbed. -/
def gR (m n : Nat) (g : Gate) : Gate := (g.1, fun v => g.2 (v + tl g.1 m n))

theorem cnt_gR (m d : Nat) (x : Nat -> Bool) : forall gs : List Gate, cnt m x (gs.map (gR m (m + d))) = cnt (m + d) (ext m x) gs
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (lsum g.1 x m + tl g.1 m (m + d))) 1 0 + cnt m x (gs.map (gR m (m + d))) =
      cond (g.2 (lsum g.1 (ext m x) (m + d))) 1 0 + cnt (m + d) (ext m x) gs
    rw [lsum_ext g.1 m x d, cnt_gR m d x gs]

theorem len_map {A B : Type} {F : A -> B} : forall l : List A, (l.map F).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map l)

/-- **Setting the last d inputs to 1 keeps a depth-2 MOD_6 circuit for AND, with the same gate count.** -/
theorem top6_restrict (m d c : Nat) (gs : List Gate) (h : Found.Pnp2612.Top6 (m + d) c gs) :
    Found.Pnp2612.Top6 m c (gs.map (gR m (m + d))) /\ (gs.map (gR m (m + d))).length = gs.length := by
  refine ⟨⟨fun g' hg' v => ?_, fun x => ?_⟩, len_map gs⟩
  · obtain ⟨g, hg, e⟩ := Found.Pnp2643.mem_map_inv (gR m (m + d)) g' gs hg'
    rw [<- e]
    show g.2 (v + 6 + tl g.1 m (m + d)) = g.2 (v + tl g.1 m (m + d))
    rw [Nat.add_right_comm]
    exact h.1 g hg _
  · rw [cnt_gR m d x gs, h.2 (ext m x), andB_ext m x d]

end Found.Pnp2811

#print axioms Found.Pnp2811.ble_f
#print axioms Found.Pnp2811.lsum_ext0
#print axioms Found.Pnp2811.lsum_ext
#print axioms Found.Pnp2811.andB_ext0
#print axioms Found.Pnp2811.andB_ext
#print axioms Found.Pnp2811.cnt_gR
#print axioms Found.Pnp2811.len_map
#print axioms Found.Pnp2811.top6_restrict

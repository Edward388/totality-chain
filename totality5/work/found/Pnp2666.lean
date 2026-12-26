/-
  T330 piece 2666. found/Pnp2666 -- W53s attack (s2), step s2b: on a mod-3 cell the gates are period-2 gates.
  For a period-6 gate F and a residue b mod 3, the gate G_b v = F (ev b) if v is even, F (od b) if v is odd, has
  period 2 (red_per), and G_b v = F v whenever v = b mod 3 (red_val). On a mod-3 cell (every gate's linear form has a
  fixed residue rb g) the count of true gates of the circuit equals the count for the reduced gates redG (cnt_red), so
  the circuit agrees there with one whose gates all have period 2: the kind bounded exponentially by Pnp2659.w53r_and
  on sub-cubes. What remains (s2c) is a large sub-cube inside one cell, or a cell version of w53r_and.
    * red, red_per, red_val, redG, cnt_red.
  CIC dependence: none.
-/
import found.Pnp2665
namespace Found.Pnp2666
set_option autoImplicit false
open LibMod (md dv)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2664 (ev od md_of6)

/-- The period-2 gate that agrees with F on the residue class b mod 3. -/
def red (F : Nat -> Bool) (b : Nat) (v : Nat) : Bool := cond (Nat.beq (md 2 v) 0) (F (ev b)) (F (od b))

theorem red_per (F : Nat -> Bool) (b : Nat) (v : Nat) : red F b (v + 2) = red F b v := by
  show cond (Nat.beq (md 2 (v + 2 * 1)) 0) (F (ev b)) (F (od b)) = cond (Nat.beq (md 2 v) 0) (F (ev b)) (F (od b))
  rw [LibMod.md_add_mul (Nat.succ_pos 1)]

theorem red_val (F : Nat -> Bool) (hp : forall v, F (v + 6) = F v) (v : Nat) : red F (md 3 v) v = F v := by
  have p2 : 0 < 2 := Nat.succ_pos 1
  show cond (Nat.beq (md 2 v) 0) (F (ev (md 3 v))) (F (od (md 3 v))) = F v
  rw [Found.Pnp2661.per_md 6 F hp v, md_of6 2 p2 3 rfl v, md_of6 3 (Nat.succ_pos 2) 2 rfl v]
  rcases Found.Pnp2659.lt6 _ (LibMod.md_lt (Nat.succ_pos 5) v) with r | r | r | r | r | r <;> rw [r] <;> rfl

/-- The reduced gate list for the residues rb. -/
def redG (rb : Gate -> Nat) : List Gate -> List Gate
  | [] => []
  | g :: gs => (g.1, red g.2 (rb g)) :: redG rb gs

theorem redG_per (rb : Gate -> Nat) : forall gs : List Gate, forall g, List.Mem g (redG rb gs) -> forall v, g.2 (v + 2) = g.2 v
  | [], _, h => nomatch h
  | g :: _, _, .head _ => fun v => red_per g.2 (rb g) v
  | _ :: gs, g', .tail _ h => redG_per rb gs g' h

theorem len_redG (rb : Gate -> Nat) : forall gs : List Gate, (redG rb gs).length = gs.length
  | [] => rfl
  | _ :: gs => congrArg (fun q => q + 1) (len_redG rb gs)

/-- **On a mod-3 cell the circuit has the count of its period-2 reduction.** -/
theorem cnt_red (n : Nat) (x : Nat -> Bool) (rb : Gate -> Nat) : forall gs : List Gate,
    (forall g, List.Mem g gs -> (forall v, g.2 (v + 6) = g.2 v) /\ md 3 (lsum g.1 x n) = rb g) ->
    Found.Pnp2589.cnt n x (redG rb gs) = Found.Pnp2589.cnt n x gs
  | [], _ => rfl
  | g :: gs, h => by
    have hg := h g (.head _)
    show cond (red g.2 (rb g) (lsum g.1 x n)) 1 0 + Found.Pnp2589.cnt n x (redG rb gs) =
      cond (g.2 (lsum g.1 x n)) 1 0 + Found.Pnp2589.cnt n x gs
    rw [<- hg.2, red_val g.2 hg.1, cnt_red n x rb gs (fun g' hg' => h g' (.tail _ hg'))]

end Found.Pnp2666

#print axioms Found.Pnp2666.red_per
#print axioms Found.Pnp2666.red_val
#print axioms Found.Pnp2666.redG_per
#print axioms Found.Pnp2666.len_redG
#print axioms Found.Pnp2666.cnt_red

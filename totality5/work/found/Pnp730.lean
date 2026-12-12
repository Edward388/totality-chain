/-
  T330 piece 730. found/Pnp730 -- the input layer with the home at cell h (route (a)-3, step (a3-2):
  the first layer for the circuit run of Pnp709 and Pnp712).

  shF h g puts h constant blank cells (no head, all tracks false) in front of the cell formulas g.
  If g evaluates to the layout of a configuration with home 0, shF h g evaluates to the layout of
  the configuration moved to home h (Pnp712.shT) with the head at h (shF_val). The input layer
  formulas of Pnp727 read only circuit inputs (reads_inF), and so do the moved ones (reads_shF), as
  the circuit construction of Pnp715 requires.
    * shF; shF_val, reads_rvF, reads_inF, reads_shF, inS_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp727
import found.Pnp715

namespace Found.Pnp730

open Found.Pnp7 (nthd)
open Found.Pnp314 (FmV evV)
open Found.Pnp43 (TMk Tape cellK)
open Found.Pnp44 (TCk lay)
open Found.Pnp682 (ReadsLt)
open Found.Pnp712 (shT)
open Found.Pnp725 (rvF)
open Found.Pnp727 (inF inF_val lay0 cellK_ext)

/-- h blank cells in front of the cell formulas g. -/
def shF (M : TMk) (q : List Bool) : Nat -> (Nat -> Nat -> FmV (Sum Nat Nat)) -> Nat -> Nat -> FmV (Sum Nat Nat)
  | 0, g => g
  | h + 1, g => fun j b => match j with
    | 0 => .cst (cellK M false q (fun _ => false) b)
    | j + 1 => shF M q h g j b

theorem shF_val (M : TMk) (q : List Bool) (t : Tape) (a : Sum Nat Nat -> Bool) (g : Nat -> Nat -> FmV (Sum Nat Nat))
    (hg : forall j b, evV a (g j b) = lay M (TCk.mk t 0 q) j b) :
    forall h j b, evV a (shF M q h g j b) = lay M (TCk.mk (shT h t) h q) j b
  | 0, j, b => hg j b
  | h + 1, 0, b => by
    show cellK M false q (fun _ => false) b = cellK M (Nat.beq 0 (h + 1)) q (fun i => shT (h + 1) t 0 i) b
    exact cellK_ext M false q _ _ (fun _ => rfl) b
  | h + 1, j + 1, b => by
    show evV a (shF M q h g j b) = cellK M (Nat.beq (j + 1) (h + 1)) q (fun i => shT (h + 1) t (j + 1) i) b
    rw [shF_val M q t a g hg h j b]
    rfl

theorem reads_rvF (n d : Nat) : ReadsLt 0 (rvF n d) := by
  show ReadsLt 0 (match Nat.blt d n with
    | true => .var (.inl (Found.Pnp725.subR n d))
    | false => .cst false)
  cases Nat.blt d n with
  | true => exact True.intro
  | false => exact True.intro

theorem reads_inF (M : TMk) (R : Nat) (q : List Bool) (n : Nat) : forall j b, ReadsLt 0 (inF M R q n j b)
  | 0, _ => True.intro
  | d + 1, b => by
    show ReadsLt 0 (match Nat.beq b (Found.Pnp727.specB M R) with
      | true => rvF n d
      | false => .cst (lay0 M R q (Found.Pnp727.zl n) (d + 1) b))
    cases Nat.beq b (Found.Pnp727.specB M R) with
    | true => exact reads_rvF n d
    | false => exact True.intro

theorem reads_shF (M : TMk) (q : List Bool) (g : Nat -> Nat -> FmV (Sum Nat Nat)) (hg : forall j b, ReadsLt 0 (g j b)) :
    forall h j b, ReadsLt 0 (shF M q h g j b)
  | 0, j, b => hg j b
  | _ + 1, 0, _ => True.intro
  | h + 1, j + 1, b => reads_shF M q g hg h j b

/-- The moved input layer evaluates to the start layout with home h. -/
theorem inS_val (M : TMk) (R : Nat) (q : List Bool) (l : List Bool) (a : Sum Nat Nat -> Bool)
    (hx : forall i, a (.inl i) = nthd l i) (h j b : Nat) :
    evV a (shF M q h (inF M R q l.length) j b) =
      lay M (TCk.mk (shT h (Found.Pnp58.startT R (Found.Pnp59.inpR l))) h q) j b :=
  shF_val M q _ a _ (fun j b => inF_val M R q l a hx j b) h j b

end Found.Pnp730

#print axioms Found.Pnp730.shF_val
#print axioms Found.Pnp730.reads_rvF
#print axioms Found.Pnp730.reads_inF
#print axioms Found.Pnp730.reads_shF
#print axioms Found.Pnp730.inS_val

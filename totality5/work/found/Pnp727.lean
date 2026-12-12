/-
  T330 piece 727. found/Pnp727 -- the input layer formulas of a register program's start tape
  (route (a)-3, step (a3-2): the first layer of the circuit for inputs of length n).

  For inputs of length n, inF n j b is the input variable of bit d of the reversed input when
  j = d + 1 and b is the layout bit of the value track of register 13 (bit m + (13 + R + 1) + 2), and
  otherwise the constant that the layout of the all-false input of length n has there. On every
  input l of length n, with the circuit inputs a (inl i) = bit i of l, inF n j b evaluates to bit b
  of cell j of the layout of the start configuration (inF_val; head at cell 0 in state q).
    * zl, specB, lay0, inF; zl_len, pick_ext, cellK_ext, inF_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp725

namespace Found.Pnp727

open Found.Pnp7 (nthd)
open Found.Pnp314 (FmV evV)
open Found.Pnp43 (TMk pick pick_hi cellK)
open Found.Pnp44 (TCk lay)
open Found.Pnp58 (startT stB)
open Found.Pnp59 (inpR)
open Found.Pnp722 (start_val start_same)
open Found.Pnp725 (rvF rvF_val cellK_ne)

/-- The all-false input of length n. -/
def zl : Nat -> List Bool
  | 0 => []
  | n + 1 => false :: zl n

theorem zl_len : forall n, (zl n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zl_len n)

/-- The layout bit of the value track of register 13. -/
def specB (M : TMk) (R : Nat) : Nat := M.m + (13 + R + 1) + 2

/-- The layout of the start configuration (home 0, state q). -/
def lay0 (M : TMk) (R : Nat) (q : List Bool) (l : List Bool) : Nat -> Nat -> Bool :=
  lay M (TCk.mk (startT R (inpR l)) 0 q)

def inF (M : TMk) (R : Nat) (q : List Bool) (n : Nat) : Nat -> Nat -> FmV (Sum Nat Nat)
  | 0, b => .cst (lay0 M R q (zl n) 0 b)
  | d + 1, b => match Nat.beq b (specB M R) with
    | true => rvF n d
    | false => .cst (lay0 M R q (zl n) (d + 1) b)

theorem pick_ext : forall (m b : Nat) (f g g' : Nat -> Bool), (forall i, g i = g' i) -> pick m b f g = pick m b f g'
  | 0, b, _, _, _, hg => hg b
  | _ + 1, 0, _, _, _, _ => rfl
  | m + 1, b + 1, f, g, g', hg => pick_ext m b (fun j => f (j + 1)) g g' hg

theorem cellK_ext (M : TMk) (h : Bool) (q : List Bool) (s s' : Nat -> Bool) (hs : forall i, s i = s' i) (b : Nat) :
    cellK M h q s b = cellK M h q s' b := by
  cases b with
  | zero => exact hs 0
  | succ b =>
    cases b with
    | zero => rfl
    | succ b => exact pick_ext M.m b _ _ _ (fun i => hs (i + 1))

theorem inF_val (M : TMk) (R : Nat) (q : List Bool) (l : List Bool) (a : Sum Nat Nat -> Bool)
    (hx : forall i, a (.inl i) = nthd l i) (j b : Nat) :
    evV a (inF M R q l.length j b) = lay0 M R q l j b := by
  have hz : l.length = (zl l.length).length := (zl_len l.length).symm
  cases j with
  | zero =>
    show lay0 M R q (zl l.length) 0 b = lay0 M R q l 0 b
    refine cellK_ext M _ q _ _ (fun i => ?_) b
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => rfl
  | succ d =>
    show evV a (match Nat.beq b (specB M R) with
      | true => rvF l.length d
      | false => .cst (lay0 M R q (zl l.length) (d + 1) b)) = _
    cases e : Nat.beq b (specB M R) with
    | true =>
      have eb : b = specB M R := Nat.eq_of_beq_eq_true e
      rw [rvF_val l a hx d, eb]
      show nthd (Found.Pnp52.rv l) d = pick M.m (M.m + (13 + R + 1)) _ (fun i => stB R (inpR l) (d + 1) (i + 1))
      rw [pick_hi]
      exact (start_val R l d).symm
    | false =>
      show lay0 M R q (zl l.length) (d + 1) b = lay0 M R q l (d + 1) b
      refine cellK_ne M _ q _ _ (13 + R + 1) (fun i hi => ?_) b (fun eb => ?_)
      · exact start_same R (zl l.length) l hz.symm (d + 1) i hi
      · have q2 : Nat.beq b (specB M R) = true := by rw [eb]; exact Found.Pnp10.beq_refl _
        rw [e] at q2
        exact Bool.noConfusion q2

end Found.Pnp727

#print axioms Found.Pnp727.zl_len
#print axioms Found.Pnp727.pick_ext
#print axioms Found.Pnp727.cellK_ext
#print axioms Found.Pnp727.inF_val

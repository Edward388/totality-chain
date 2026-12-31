/-
  ym/ModeList — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b3): the loss of a product over a list of modes.
    Md        a mode: its configurations, weights, kernel, and a bound R of its loss
    los_list  **the loss of the product kernel over a list of modes is at most the product of the bounds R**
    pe_su     Π (1 + x_i) · (1 − Σ x_i) ≤ 1 for x_i ≥ 0
    pe_two    **if 2 Σ x_i ≤ 1 the product Π (1 + x_i) is at most 2**, whatever the number of the modes
    los_two   so a product of modes with excesses x_i, 2 Σ x_i ≤ 1, has loss at most 2
  With WedFin.los_it (the excess is squared at every doubling of the time) the excesses of the modes of high frequency are small.  That the
  kernel of a box is close to such a product is not proved here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.WedFin

namespace ModeList

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open CellLoss CubeMono PushProd ModeProd

/-- a mode: a finite weighted set with a kernel, and a bound of its loss -/
structure Md where
  A : Type
  w : A → Q
  l : List A
  V : A → A → Q
  w0 : ∀ z, ratO.le ratR.zero (w z)
  R : Q

/-- configurations of a list of modes, their weights, their list and the product kernel -/
def Ty : List Md → Type
  | [] => Unit
  | m :: t => m.A × Ty t
def Wt : (t : List Md) → Ty t → Q
  | [] => fun _ => ratR.one
  | m :: t => ww ratR m.w (Wt t)
def Lf : (t : List Md) → List (Ty t)
  | [] => [()]
  | m :: t => px (Lf t) m.l
def Kr : (t : List Md) → Ty t → Ty t → Q
  | [] => fun _ _ => ratR.one
  | m :: t => rr ratR m.V (Kr t)

theorem wt0 : ∀ (t : List Md) (z : Ty t), ratO.le ratR.zero (Wt t z)
  | [], _ => LimLe.one_pos.1
  | m :: t, z => ratO.mul_nonneg _ _ (m.w0 z.1) (wt0 t z.2)

/-- the product of the bounds, and: every mode has its bound at n + 1 steps -/
def Pr : List Md → Q
  | [] => ratR.one
  | m :: t => ratR.mul m.R (Pr t)
def Al (n : Nat) : List Md → Prop
  | [] => True
  | m :: t => Los m.w m.l m.V n m.R ∧ Al n t

theorem I_un (f : Unit → Q) : I ratR (fun _ : Unit => ratR.one) [()] f = f () := by
  show ratR.add (ratR.mul ratR.one (f ())) ratR.zero = f ()
  generalize f () = a
  lib_ring

theorem pow_un : ∀ (n : Nat) (p q : Unit), pow ratR (fun _ : Unit => ratR.one) (fun _ _ : Unit => ratR.one) [()] n p q = ratR.one
  | 0, _, _ => rfl
  | n + 1, p, q => by
    show I ratR (fun _ : Unit => ratR.one) [()] (fun z => ratR.mul ratR.one (pow ratR (fun _ : Unit => ratR.one) (fun _ _ : Unit => ratR.one) [()] n z q)) = ratR.one
    rw [I_un, pow_un n () q]
    exact ratR.one_mul _

theorem los_un (n : Nat) : Los (fun _ : Unit => ratR.one) [()] (fun _ _ : Unit => ratR.one) n ratR.one := by
  refine ⟨LimLe.one_pos.1, R2aAbs.leq ratR ratO _ _ ?_⟩
  unfold ModeProd.T ModeProd.S
  rw [I_un, I_un, I_un, pow_un]
  lib_ring

/-- **the loss of a product over a list of modes** -/
theorem los_list (n : Nat) : ∀ t : List Md, Al n t → Los (Wt t) (Lf t) (Kr t) n (Pr t)
  | [], _ => los_un n
  | m :: t, h => los_rr m.w m.l m.V (Wt t) (Lf t) (Kr t) m.w0 n m.R (Pr t) h.1 (los_list n t h.2)

/-! ## the product of the factors 1 + x -/

def su : List Q → Q
  | [] => ratR.zero
  | x :: t => ratR.add x (su t)
def pe : List Q → Q
  | [] => ratR.one
  | x :: t => ratR.mul (ratR.add ratR.one x) (pe t)
def Nn : List Q → Prop
  | [] => True
  | x :: t => ratO.le ratR.zero x ∧ Nn t

theorem su_nn : ∀ t, Nn t → ratO.le ratR.zero (su t)
  | [], _ => ratO.le_refl _
  | _ :: t, h => nn_add ratR ratO _ _ h.1 (su_nn t h.2)

theorem pe_nn : ∀ t, Nn t → ratO.le ratR.zero (pe t)
  | [], _ => LimLe.one_pos.1
  | _ :: t, h => ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ LimLe.one_pos.1 h.1) (pe_nn t h.2)

/-- **Π (1 + x) (1 − Σ x) ≤ 1** -/
theorem pe_su : ∀ t, Nn t → ratO.le (ratR.mul (pe t) (ratR.add ratR.one (ratR.neg (su t)))) ratR.one
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul ratR.one (ratR.add ratR.one (ratR.neg ratR.zero)) = ratR.one
    lib_ring)
  | x :: t, h => by
    have i := to_sub ratR ratO _ _ (pe_su t h.2)
    have a := ratO.mul_nonneg _ _ (pe_nn t h.2) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h.1 h.1) (ratO.mul_nonneg _ _ h.1 (su_nn t h.2)))
    show ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one x) (pe t)) (ratR.add ratR.one (ratR.neg (ratR.add x (su t))))) ratR.one
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ i a) ?_
    generalize pe t = p
    generalize su t = s
    lib_ring

/-- **a sum at most one half gives a product at most 2** -/
theorem pe_two (t : List Q) (h : Nn t) (hs : ratO.le (ratR.add (su t) (su t)) ratR.one) : ratO.le (pe t) (ratR.add ratR.one ratR.one) := by
  have i := to_sub ratR ratO _ _ (pe_su t h)
  have a := ratO.mul_nonneg _ _ (pe_nn t h) (to_sub ratR ratO _ _ hs)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ i i) a) ?_
  generalize pe t = p
  generalize su t = s
  lib_ring

/-- the modes with the excesses x: the bound of the i-th mode is 1 + x_i -/
def Ex : List Md → List Q → Prop
  | [], [] => True
  | m :: t, x :: s => m.R = ratR.add ratR.one x ∧ Ex t s
  | _ :: _, [] => False
  | [], _ :: _ => False

theorem pr_pe : ∀ (t : List Md) (s : List Q), Ex t s → Pr t = pe s
  | [], [], _ => rfl
  | m :: t, x :: s, h => by
    show ratR.mul m.R (Pr t) = ratR.mul (ratR.add ratR.one x) (pe s)
    rw [h.1, pr_pe t s h.2]

/-- **a product of modes with small total excess has loss at most 2** -/
theorem los_two (n : Nat) (t : List Md) (s : List Q) (e : Ex t s) (h : Al n t) (s0 : Nn s) (hs : ratO.le (ratR.add (su s) (su s)) ratR.one) :
    Los (Wt t) (Lf t) (Kr t) n (ratR.add ratR.one ratR.one) := by
  have k := los_list n t h
  rw [pr_pe t s e] at k
  have g := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (pe_two s s0 hs)) (S_nn (Wt t) (Lf t) (Kr t) (wt0 t) n)
  refine ⟨nn_add ratR ratO _ _ LimLe.one_pos.1 LimLe.one_pos.1, ratO.le_trans _ _ _ k.2 (of_cert ratR ratO _ _ _ g ?_)⟩
  generalize S (Wt t) (Lf t) (Kr t) n = z
  generalize pe s = p
  lib_ring

end ModeList
#print axioms ModeList.wt0
#print axioms ModeList.I_un
#print axioms ModeList.pow_un
#print axioms ModeList.los_un
#print axioms ModeList.los_list
#print axioms ModeList.su_nn
#print axioms ModeList.pe_nn
#print axioms ModeList.pe_su
#print axioms ModeList.pe_two
#print axioms ModeList.pr_pe
#print axioms ModeList.los_two

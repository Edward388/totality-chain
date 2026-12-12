/-
  T333 piece Mot93. found/Mot93 -- degree bounds for one-variable polynomials: DegLe l d says every
  coefficient beyond d is 0. Sums and scalings keep the bound; for products the bounds add and the
  coefficient at d1 + d2 is the product of the coefficients at d1 and d2 (deg_mul, top_mul).
    * DegLe; deg_add, deg_scal, deg_cons, deg_mul, top_mul.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot92

namespace Found.Mot93

open DetChain (CRing add_zero' mul_zero zero_mul')
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal mul_zero_l)

section
variable {R : Type} (K : CRing R)

/-- Every coefficient beyond d is 0. -/
def DegLe (l : List R) (d : Nat) : Prop := forall j, d < j -> coef K l j = K.zero

theorem deg_add (a b : List R) (d : Nat) (ha : DegLe K a d) (hb : DegLe K b d) : DegLe K (addR K a b) d := fun j hj => by
  rw [coef_add, ha j hj, hb j hj, K.zero_add]

theorem deg_scal (c : R) (a : List R) (d : Nat) (ha : DegLe K a d) : DegLe K (scal K c a) d := fun j hj => by
  rw [coef_scal, ha j hj, mul_zero]

theorem deg_cons (a : List R) (d : Nat) (ha : DegLe K a d) : DegLe K (K.zero :: a) (d + 1) := fun j hj => by
  cases j with
  | zero => rfl
  | succ j' => exact ha j' (Nat.lt_of_succ_lt_succ hj)

/-- Bounds add under products, and the top coefficients multiply. -/
theorem deg_mul (b : List R) (d2 : Nat) (hb : DegLe K b d2) : forall (a : List R) (d1 : Nat), DegLe K a d1 ->
    DegLe K (mulR K a b) (d1 + d2) /\ coef K (mulR K a b) (d1 + d2) = K.mul (coef K a d1) (coef K b d2)
  | [], _, _ => ⟨fun _ _ => rfl, (zero_mul' K _).symm⟩
  | x :: a, 0, ha => by
    have hz : Ext K a [] := fun j => ha (j + 1) (Nat.succ_pos j)
    have hm := mul_zero_l K b a hz
    refine ⟨fun j hj => ?_, ?_⟩
    · show coef K (addR K (scal K x b) (K.zero :: mulR K a b)) j = K.zero
      rw [coef_add, coef_scal, hb j (by rw [Nat.zero_add] at hj; exact hj), mul_zero, K.zero_add]
      cases j with
      | zero => rfl
      | succ j' => exact hm j'
    · show coef K (addR K (scal K x b) (K.zero :: mulR K a b)) (0 + d2) = K.mul x (coef K b d2)
      rw [Nat.zero_add, coef_add, coef_scal]
      cases d2 with
      | zero => exact add_zero' K _
      | succ e =>
        show K.add (K.mul x (coef K b (e + 1))) (coef K (mulR K a b) e) = _
        rw [hm e]
        exact add_zero' K _
  | x :: a, e + 1, ha => by
    have ha' : DegLe K a e := fun j hj => ha (j + 1) (Nat.succ_lt_succ hj)
    have ⟨ih1, ih2⟩ := deg_mul b d2 hb a e ha'
    refine ⟨fun j hj => ?_, ?_⟩
    · show coef K (addR K (scal K x b) (K.zero :: mulR K a b)) j = K.zero
      rw [coef_add, coef_scal, hb j (Nat.lt_of_le_of_lt (Nat.le_add_left d2 (e + 1)) hj), mul_zero, K.zero_add]
      cases j with
      | zero => rfl
      | succ j' => exact ih1 j' (Nat.lt_of_succ_lt_succ (by rw [<- Nat.succ_add]; exact hj))
    · show coef K (addR K (scal K x b) (K.zero :: mulR K a b)) (e + 1 + d2) = K.mul (coef K a e) (coef K b d2)
      rw [coef_add, coef_scal, hb (e + 1 + d2) (Nat.lt_of_lt_of_le (Nat.lt_succ_self d2)
        (by rw [Nat.add_comm (e + 1) d2]; exact Nat.succ_le_succ (Nat.le_add_right d2 e))), mul_zero, K.zero_add,
        Nat.succ_add]
      exact ih2

theorem top_mul (a b : List R) (d1 d2 : Nat) (ha : DegLe K a d1) (hb : DegLe K b d2) :
    coef K (mulR K a b) (d1 + d2) = K.mul (coef K a d1) (coef K b d2) := (deg_mul K b d2 hb a d1 ha).2

end

end Found.Mot93

#print axioms Found.Mot93.deg_add
#print axioms Found.Mot93.deg_scal
#print axioms Found.Mot93.deg_cons
#print axioms Found.Mot93.deg_mul
#print axioms Found.Mot93.top_mul

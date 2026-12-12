/-
  ym/VBox1 — T45, G56e-4b5f (a)(I): one-variable box check with Nat-pair coefficients (p, q) ↦ p − q,
  the univariate case of PolyBox.box3_nn:
      check1 l d n a = true  ⇒  0 ≤ d^n · evB X W a n     (X = A + l·W, A, B ≥ 0, A + B = d·W).
  Used for the exact Bernstein certificates of the inner condition R_L(Z) ≥ 0 (L ≤ 13).  Lean 4 core only, no axioms.
-/
import ym.PolyBox

namespace VBox1

open DetChain PolyBox LibRing

variable {R : Type} (K : CRing R)

def check1 (l d n : Nat) (a : List (Nat × Nat)) : Bool :=
  Nat.beq a.length (n + 1) && allT nn0 (cellT add0 smul0 l d n a)

theorem box1_nn (O : YMChain.ORing K) (h1 : O.le K.zero K.one) (X W A B : R) (l d n : Nat)
    (hX : X = K.add A (K.mul (SU2Char.cN K l) W)) (hAB : K.add A B = K.mul (SU2Char.cN K d) W)
    (hA : O.le K.zero A) (hB : O.le K.zero B)
    (a : List (Nat × Nat)) (hc : check1 l d n a = true) :
    O.le K.zero (K.mul (pw K (SU2Char.cN K d) n) (evB K (ev0 K) X W a n)) := by
  have hl : a.length = n + 1 := Nat.eq_of_beq_eq_true (RingZ.and_l hc)
  rw [cell_eq K add0 smul0 (ev0 K) (hadd0 K) (hsm0 K) X W A B l d n hX hAB a hl]
  exact ev_nn K (ev0 K) O h1 nn0 (hnn0 K O h1) A B hA hB _ n (RingZ.and_r hc)

end VBox1

#print axioms VBox1.box1_nn

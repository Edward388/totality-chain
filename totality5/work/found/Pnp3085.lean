/-
  T330 piece 3085. found/Pnp3085 -- H67 route (i), MagU piece MU3c-19b: the length of a point code.
  The code of a number i has length 6i + 2 (vcN_len), and the code of a pair (n, q) of type CT T has length
  2(6n + 2) + 2 + |code of q| (ct_len). So under the loop bound BdS m PB with every point code of length at most P,
  the point code has length at most 12m + 6 + P (ct_le).
    * vcN_len, ct_len, ct_le.
  CIC dependence: none.
-/
import found.Pnp3084
namespace Found.Pnp3085
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Pnp3028 (CT)
open Found.Pnp3082 (BdS)

variable {T : Ty}

theorem ar1 (i : Nat) : 2 + 2 + 2 + (6 * i + 2) = 6 * (i + 1) + 2 := by lib_nat

/-- **the code of a number.** -/
theorem vcN_len : forall i : Nat, (cV (vcN i)).length = 6 * i + 2
  | 0 => rfl
  | i + 1 => by
    show (enc NIL (cV (vcN i))).length = _
    rw [enc_len, vcN_len i]
    exact ar1 i

/-- **the code of a point.** -/
theorem ct_len (n : Nat) (q : Ty.D T) :
    (cV (vc (CT T) ((n, q) : Ty.D (CT T)))).length = (6 * n + 2) + (6 * n + 2) + 2 + (cV (vc T q)).length := by
  show (enc (cV (vcN n)) (cV (vc T q))).length = _
  rw [enc_len, vcN_len]

theorem ar2 (n m q P : Nat) (hn : n <= m) (hq : q <= P) :
    (6 * n + 2) + (6 * n + 2) + 2 + q <= 12 * m + 6 + P := by
  have e : 12 * m + 6 + P = (6 * m + 2) + (6 * m + 2) + 2 + P := by lib_nat
  rw [e]
  have h6 : 6 * n + 2 <= 6 * m + 2 := Nat.add_le_add (Nat.mul_le_mul_left 6 hn) (Nat.le_refl 2)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h6 h6) (Nat.le_refl 2)) hq

/-- **a point code under the loop bound.** -/
theorem ct_le (m P : Nat) (PB : Ty.D T -> Prop) (hP : forall q, PB q -> (cV (vc T q)).length <= P)
    (n : Nat) (q : Ty.D T) (h : BdS m PB ((n, q) : Ty.D (CT T))) :
    (cV (vc (CT T) ((n, q) : Ty.D (CT T)))).length <= 12 * m + 6 + P := by
  rw [ct_len]
  exact ar2 n m _ P h.1 (hP q h.2)

end Found.Pnp3085

#print axioms Found.Pnp3085.ar1
#print axioms Found.Pnp3085.vcN_len
#print axioms Found.Pnp3085.ct_len
#print axioms Found.Pnp3085.ar2
#print axioms Found.Pnp3085.ct_le

/-
  T330 piece 3536. found/Pnp3536 -- chain 3, step c5d-13x: the length and default-layer hypotheses of the msOf bound.
  Every entry of a list code contributes at least 2 symbols (2|h| + 2 by Owf140.enc_len), so 2|l| + 2 <= |code l|
  (len_code) and 6|l| + 2 <= 3 |code l| (hlen_of). The default layer hdL [] = ([], 0, 0, 0) has a fixed code; its
  length is computed (hdg_val) and is 20 (hdg_le).
    * len_code, hlen_of, hdg_val, hdg_le.
  CIC dependence: none.
-/
import found.Pnp3516
import found.Owf140
import lib.Semi
namespace Found.Pnp3536
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3306 (glTy)
open Found.Pnp3516 (hdL)

theorem len_code (T : Ty) : forall l : List (Ty.D T), 2 * l.length + 2 <= (cV (vc (.list T) l)).length
  | [] => by
    show 2 * 0 + 2 <= (cV .nil).length
    rw [Found.Pnp2999.nil_len]
    exact Nat.le_refl _
  | a :: t => by
    show 2 * (t.length + 1) + 2 <= (Found.Pnp4.enc (cV (vc T a)) (cV (vc (.list T) t))).length
    rw [Found.Owf140.enc_len]
    have ih := len_code T t
    have e : 2 * (t.length + 1) + 2 = 2 + (2 * t.length + 2) := by lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.le_add_left 2 _) ih

theorem hlen_of (T : Ty) (l : List (Ty.D T)) : 6 * l.length + 2 <= 3 * (cV (vc (.list T) l)).length := by
  have a := Nat.mul_le_mul_left 3 (len_code T l)
  have e : 3 * (2 * l.length + 2) = 6 * l.length + 2 + 4 := by lib_nat
  rw [e] at a
  exact Nat.le_trans (Nat.le_add_right _ 4) a

theorem hdg_val : (cV (vc glTy (hdL []))).length = 20 := rfl

theorem hdg_le (V : Nat) (h : 20 <= V) : (cV (vc glTy (hdL []))).length <= V := by
  rw [hdg_val]; exact h

end Found.Pnp3536

#print axioms Found.Pnp3536.len_code
#print axioms Found.Pnp3536.hlen_of
#print axioms Found.Pnp3536.hdg_val
#print axioms Found.Pnp3536.hdg_le

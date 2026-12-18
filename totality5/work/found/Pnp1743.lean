/-
  T330 piece 1743. found/Pnp1743 -- the honest table value of a node reads like its true value (route
  (a)-2, PNP_MAP note 91 progress 392, completeness step H6z-3b-7): a value whose lists are gLL f n
  (Pnp743) has list r = f r for r < n (nthLL_gLL). So a value with lists gLL f nk reads like a value
  with lists gLL g k on the lists below k when k <= nk and every list f r reads like g r (val_rd_gLL).
  The honest table value of node u has the lists padV h (nodeV r u) (tvF_hon, Pnp1740) and the true
  value valT u (Pnp1255) the lists nodeV r u; padding does not change a read (nthC_padV, Pnp1701), so
  they read alike (val_rd_pad).

  val_rd_gLL, val_rd_pad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1742

namespace Found.Pnp1743

set_option autoImplicit false

open Found.Pnp731 (nthC)
open Found.Pnp743 (Val nthLL gLL)
open Found.Pnp1700 (padV)
open Found.Pnp1742 (ValRd)

theorem val_rd_gLL (k nk a b : Nat) (f g : Nat -> List (Option Bool)) (hk : k <= nk)
    (h : forall r i, r < k -> nthC (f r) i = nthC (g r) i) : ValRd k (a, gLL f nk) (b, gLL g k) := by
  intro r i hr
  show nthC (nthLL (gLL f nk) r) i = nthC (nthLL (gLL g k) r) i
  rw [Found.Pnp743.nthLL_gLL f nk r (Nat.lt_of_lt_of_le hr hk), Found.Pnp743.nthLL_gLL g k r hr]
  exact h r i hr

theorem val_rd_pad (k nk a b h : Nat) (g : Nat -> List (Option Bool)) (hk : k <= nk) :
    ValRd k (a, gLL (fun r => padV h (g r)) nk) (b, gLL g k) :=
  val_rd_gLL k nk a b _ g hk (fun r i _ => Found.Pnp1701.nthC_padV h (g r) i)

end Found.Pnp1743

#print axioms Found.Pnp1743.val_rd_gLL
#print axioms Found.Pnp1743.val_rd_pad

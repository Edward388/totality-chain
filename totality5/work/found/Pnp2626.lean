/-
  T330 piece 2626. found/Pnp2626 -- chain 3 plug-in of the depth-3 block-pair bound (window 4, AccPairMany3Lite).
  A depth-3 MOD_m circuit C3M (top T of a mod-m sum of middle gates hm g over mod-m sums of bottom gates) that computes
  the block inner product fkM B must, when m m^j < 2^B for j < D, satisfy k (k D) <= k D + sum_g (x_g + 1) R_g^2, where
  R_g is the number of blocks middle gate g reaches and x_g its number of crossing bottom gates (dep3_many of window
  4). If every middle gate reaches at most F blocks and has at most X crossing bottom gates, then
  k (k D) <= k D + q (X + 1) F^2 (many3D).
    * many3D.
  CIC dependence: none.
-/
import lib.acc.AccPairMany3Lite
import found.Pnp2615
namespace Found.Pnp2626
set_option autoImplicit false
open LibAccSymAndLite (gsum ind fkM gsum_const)
open LibAccPairMany3Lite (C3M nzM reachB dep3_many)

/-- **Depth-3 form: k (k D) <= k D + q (X + 1) F^2.** -/
theorem many3D (m B : Nat) (hpos : 0 < m) (n r q k D X F : Nat) (a hb cw hm : Nat -> Nat -> Nat) (T : Nat -> Bool)
    (hC : forall x, C3M m n r q a hb cw hm T x = fkM B x k) (hD : forall j, j < D -> m * Nat.pow m j < Nat.pow 2 B)
    (hX : forall g, g < q -> LibAccSymAndManyLite.jR (fun j => !nzM m (cw g j)) r ≤ X)
    (hF : forall g, g < q -> gsum (fun b => ind (reachB m B n r b a cw g)) k ≤ F) :
    k * (k * D) ≤ k * D + q * ((X + 1) * (F * F)) := by
  have h := dep3_many m B hpos n r q k D a hb cw hm T hC hD
  refine Nat.le_trans h (Nat.add_le_add_left ?_ (k * D))
  rw [<- gsum_const ((X + 1) * (F * F)) q]
  exact Found.Pnp2615.gsum_le _ _ q (fun g hg => Nat.mul_le_mul (Nat.add_le_add_right (hX g hg) 1)
    (Nat.mul_le_mul (hF g hg) (hF g hg)))

end Found.Pnp2626

#print axioms Found.Pnp2626.many3D

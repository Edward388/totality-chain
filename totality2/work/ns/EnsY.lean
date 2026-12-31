/-
  ns/EnsY.lean — T37 goal G795cnR3-S3d-12 (enstrophy from the s-weighted Wiener size): for every field u on the box,
      E(u) = sum_box |k|^2 |u_k|^2 <= Y(u)^2,     Y = sum_box s(k) |u_k|_1,  s(k) = |k1| + |k2| + |k3|
  since |k|^2 <= s(k)^2 (ns/SW1.sw_sq_ge) and |v|^2 <= |v|_1^2 termwise, and a sum of products is at most the product
  of the sums (ns/EnsXD.lsum_prod). With ns/MidRunY (Y stays bounded along the midpoint run of small data, uniformly
  in the box) this bounds the enstrophy of the run.
    term_y   |k|^2 |v|^2 <= (s(k) |v|_1)^2
    ens_y    the statement
  Lean 4 core plus ns/EnsXD, ns/SW1. Proofs by hand.
-/
import ns.EnsXD
import ns.SW1

namespace EnsY
open Open.RQ LibRat LibRing GalerkinQ FlatV VAbs

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|k|^2 |v|^2 <= (s(k) |v|_1)^2.** -/
theorem term_y (k : K3) (v : V) :
    ratPos.nn (A (M (M (SW1.sw k) (vabs v)) (M (SW1.sw k) (vabs v))) (N (M (k2 k) (vnorm2 v)))) :=
  CxBd.nn_eq _ (A (M (A (M (SW1.sw k) (SW1.sw k)) (N (k2 k))) (M (vabs v) (vabs v)))
      (M (k2 k) (A (M (vabs v) (vabs v)) (N (vnorm2 v)))))
    (by
      generalize SW1.sw k = s
      generalize vabs v = a
      generalize k2 k = q
      generalize vnorm2 v = n
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (SW1.sw_sq_ge k) (ratPos.nn_mul _ _ (vabs_nn v) (vabs_nn v)))
      (ratPos.nn_mul _ _ (CNEnergyBox.k2_nn k) (ResSq.vnorm_le v)))

/-- **E(u) <= Y(u)^2.** -/
theorem ens_y (R : Nat) (u : K3 → V) :
    ratPos.nn (A (M (lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R)) (lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R)))
      (N (enstrophy R u))) := by
  unfold enstrophy
  rw [qsum_lsum]
  exact EnsXD.lsum_prod (fun q => M (SW1.sw q) (vabs (u q))) (fun q => M (SW1.sw q) (vabs (u q)))
    (fun k => mulQ (k2 k) (vnorm2 (u k)))
    (fun q => ratPos.nn_mul _ _ (SW1.sw_nn q) (vabs_nn (u q))) (fun q => ratPos.nn_mul _ _ (SW1.sw_nn q) (vabs_nn (u q)))
    (fun q => term_y q (u q)) (box R)

end EnsY

#print axioms EnsY.term_y
#print axioms EnsY.ens_y

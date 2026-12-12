/-
  hodge/OpenCertG5.lean — T41 cycle 1874 (goal G771): the doubled family character G_5 = 2·F_5 ∪ {m/2} =
  [2, 58, 70, 86, 90, 114] at m = 140 (length 6, n = 4) is Hodge, not standard, and not reached by the inductive
  closure (Shioda standard + splitting with completion, fuel 6 as in OpenCerts), by rfl. It is the reducible
  unreached orbit of Unreached140: it splits as {70} ⊔ 2·F_5 into balanced parts, but neither part completes to a
  reached Hodge character. (G_3 = [42, 2, 58, 66] at m = 84 has length 4, the base case of the closure.)
  Lean 4 core plus hodge/OpenCerts.
-/
import hodge.OpenCerts

namespace OpenCertG5
open FermatGens Fermat25Std Fermat32Open OpenCerts

def U140 : List Nat := (List.range 140).filter (fun t => Nat.beq (Nat.gcd t 140) 1)
def g5 : List Nat := [2, 58, 70, 86, 90, 114]

theorem u140_len : U140.length = 48 := rfl
theorem g5_hodge : hodgeB 140 U140 g5 = true := rfl
set_option maxRecDepth 100000 in
theorem g5_not_std : isStd 140 g5 = false := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem g5_not_reached : reach 140 U140 6 g5 = false := rfl

end OpenCertG5

#print axioms OpenCertG5.u140_len
#print axioms OpenCertG5.g5_hodge
#print axioms OpenCertG5.g5_not_std
#print axioms OpenCertG5.g5_not_reached

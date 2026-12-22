/-
  lib/acc/AccFieldCost38.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F38: the final norm
  parameter nF of the layer recursion (AccFieldCost37) is the norm component of DNfun2 over the layers of the gate list,
  whatever the seed choice σ (DNfun2 only reads the layer count):
      nF Gl Bd D N = (DNfun2 (layT Gl σ) Bd D N).2                                              (nF_eq)
  so the level bound J = depth2 (nF …) is controlled by the norm bound Nn of mixed_bound (AccMixedClosedB), which the
  table size proof already bounds by A^Km; depth is monotone (depth_mono) to pass bounds through.
    nF_eq, depth_mono
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost37

namespace LibAccFieldCost38
open LibAccFieldCost37 LibAccFold2 LibAccTopMajC LibAccDepthBd LibAccDepth2 LibAccFoldI LibAccAmpDepth LibAccFieldCost23 LibAccGoodMajor

theorem nF_eq : ∀ (Gl : GL) (σ : List (List (List Nat))) (Bd : List (Nat × Nat)) (D N : Nat),
    nF Gl Bd D N = (DNfun2 (layT Gl σ) Bd D N).2
  | [], _, _, _, _ => rfl
  | (_, _, _, _) :: Gl, σ, Bd, _, _ => nF_eq Gl (tlS σ) (tlB Bd) _ _

/-- **depth is monotone.** -/
theorem depth_mono {a b : Nat} (h : a ≤ b) : depth a ≤ depth b :=
  depth_le_of a (depth b) (Nat.lt_of_le_of_lt h (depth_spec b))

end LibAccFieldCost38

#print axioms LibAccFieldCost38.nF_eq
#print axioms LibAccFieldCost38.depth_mono

/-
  hodge/G758Proof.lean — T41: proofs of the fixed open statements Open.Hodge.G758 and Open.Hodge.G510b
  (stmt/Hodge.lean), from the integer certificates hodge/StdSeeds72 and hodge/StdSeeds48.
    g758, g510b
  Lean 4 core plus stmt/Hodge, hodge/StdSeeds48, hodge/StdSeeds72.
-/
import stmt.Hodge
import hodge.StdSeeds48
import hodge.StdSeeds72

namespace G758Proof

/-- **Open.Hodge.G758**: the length-5 seed [2, 10, 50, 54, 64] at m = 72 is in AlgStd. -/
theorem g758 : Open.Hodge.G758 := StdSeeds72.mem

/-- **Open.Hodge.G510b**: both remaining length-5 seeds are in AlgStd. -/
theorem g510b : Open.Hodge.G510b := ⟨StdSeeds48.mem, StdSeeds72.mem⟩

end G758Proof

#print axioms G758Proof.g758
#print axioms G758Proof.g510b

/-
  lib/Quat11Brandt57.lean — T46 shared library (G2230, for agent1 T51/G4 (E1b-ii)): the first row of the Brandt
  matrices B(5), B(7) of the level-11 order, in one statement each (the format of lib/Quat11Brandt):
    p = 5: the left ideals of norm 5 are Λhᵢ + 5Λ (i = 0 … 5), p + 1 = 6 of them (pairwise different: IdealsP5.distinct5);
           h1, h2, h3, h5 principal, h0, h4 without element of norm 5   (B₁₁(5) = 4, B₁₂(5) = 2)
    p = 7: the left ideals of norm 7 are Λhᵢ + 7Λ (i = 0 … 7), pairwise different, p + 1 = 8 of them;
           h0, h1, h6, h7 principal, h2 … h5 without element of norm 7  (B₁₁(7) = 4, B₁₂(7) = 4)
  Assembled from lib/Quat11IdealsP5, lib/Quat11IdealsP7.  Lean 4 core only, no axioms.
-/
import lib.Quat11Brandt
import lib.Quat11IdealsP5
import lib.Quat11IdealsP7

namespace LibQuat11Brandt57
open DetChain LibCDQuat LibQuadT LibQuatIdeal LibQuat11Enum LibQuat11ModP LibQuat11Brandt LibQuat11Ideals2

/-- **Brandt row, p = 5.** -/
theorem row5 :
    (∀ x0, x0 ∈ boxP 4 → dPB 4 x0 = true → nzB x0 = true →
      ∃ g, g ∈ LibQuat11IdealsP5.gens ∧ ∀ w, (MemP 4 x0 w → MemP 4 g w) ∧ (MemP 4 g w → MemP 4 x0 w))
    ∧ LibQuat11IdealsP5.gens.length = 6
    ∧ Princ LibQuat11IdealsP5.h1 (sc 4) ∧ Princ LibQuat11IdealsP5.h2 (sc 4)
    ∧ Princ LibQuat11IdealsP5.h3 (sc 4) ∧ Princ LibQuat11IdealsP5.h5 (sc 4)
    ∧ NoNorm LibQuat11IdealsP5.h0 (sc 4) (Int.ofNat 5) ∧ NoNorm LibQuat11IdealsP5.h4 (sc 4) (Int.ofNat 5) :=
  ⟨fun _ hx hd hz => LibQuat11IdealsP5.classify5 hx hd hz, rfl,
   LibQuat11IdealsP5.prin1, LibQuat11IdealsP5.prin2, LibQuat11IdealsP5.prin3, LibQuat11IdealsP5.prin5,
   fun y z _ _ _ _ h => LibQuat11IdealsP5.nonp0 y z h, fun y z _ _ _ _ h => LibQuat11IdealsP5.nonp4 y z h⟩

/-- **Brandt row, p = 7.** -/
theorem row7 :
    (∀ x0, x0 ∈ boxP 6 → dPB 6 x0 = true → nzB x0 = true →
      ∃ g, g ∈ LibQuat11IdealsP7.gens ∧ ∀ w, (MemP 6 x0 w → MemP 6 g w) ∧ (MemP 6 g w → MemP 6 x0 w))
    ∧ LibQuat11IdealsP7.gens.length = 8
    ∧ (∀ a b, a ∈ LibQuat11IdealsP7.gens → b ∈ LibQuat11IdealsP7.gens → a ≠ b → ¬ MemP 6 a b)
    ∧ Princ LibQuat11IdealsP7.h0 (sc 6) ∧ Princ LibQuat11IdealsP7.h1 (sc 6)
    ∧ Princ LibQuat11IdealsP7.h6 (sc 6) ∧ Princ LibQuat11IdealsP7.h7 (sc 6)
    ∧ NoNorm LibQuat11IdealsP7.h2 (sc 6) (Int.ofNat 7) ∧ NoNorm LibQuat11IdealsP7.h3 (sc 6) (Int.ofNat 7)
    ∧ NoNorm LibQuat11IdealsP7.h4 (sc 6) (Int.ofNat 7) ∧ NoNorm LibQuat11IdealsP7.h5 (sc 6) (Int.ofNat 7) :=
  ⟨fun _ hx hd hz => LibQuat11IdealsP7.classify7 hx hd hz, rfl,
   fun _ _ ha hb hne => LibQuat11IdealsP7.distinct7 ha hb hne,
   LibQuat11IdealsP7.prin0, LibQuat11IdealsP7.prin1, LibQuat11IdealsP7.prin6, LibQuat11IdealsP7.prin7,
   fun y z _ _ _ _ h => LibQuat11IdealsP7.nonp2 y z h, fun y z _ _ _ _ h => LibQuat11IdealsP7.nonp3 y z h,
   fun y z _ _ _ _ h => LibQuat11IdealsP7.nonp4 y z h, fun y z _ _ _ _ h => LibQuat11IdealsP7.nonp5 y z h⟩

end LibQuat11Brandt57

#print axioms LibQuat11Brandt57.row5
#print axioms LibQuat11Brandt57.row7

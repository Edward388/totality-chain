/-
  lib/ORingTM.lean — T46 shared library, cycle 173: Taylor model brackets in the ORing + AbsLaws context (O.le form).

    bracket_O     Rep f (c :: p) r w, |s| ≤ w (Close) ⇒ O.le (c − (w·nb + r)) (f s) ∧ O.le (f s) (c + (w·nb + r))
  Lean 4 core only, no axioms.
-/
import lib.ORingAbs
import lib.TMBound

namespace LibORTM
open DetChain LibRing LibCS LibGron LibCauchy LibTM

variable {R : Type} (K : CRing R) (O : YMChain.ORing K) (A : YMChain.AbsLaws K O) (h10 : K.one ≠ K.zero)

theorem bracket_O {f : R → R} {c : R} {p : List R} {r w s : R} (hw : O.le K.zero w)
    (hf : Rep K (LibORB.posOf K O) f (c :: p) r w) (hs : Close K (LibORB.posOf K O) w s K.zero) :
    O.le (K.add c (K.neg (K.add (K.mul w (nb K (LibORB.posOf K O) (LibORAbs.absOf K O A h10) p w)) r))) (f s) ∧
    O.le (f s) (K.add c (K.add (K.mul w (nb K (LibORB.posOf K O) (LibORAbs.absOf K O A h10) p w)) r)) := by
  have h := LibTMB.rep_bracket K (LibORB.posOf K O) (LibORAbs.total_O K O) (LibORAbs.absOf K O A h10) hw hf hs
  exact ⟨LibORB.toO K O h.1, LibORB.toO K O h.2⟩

end LibORTM

#print axioms LibORTM.bracket_O

/-
  lib/ORingGeom.lean — T46 shared library, cycle 164: geometric series bounds written with the ORing order.

    gsum_le_O     O.le 0 r, O.le 0 (1 − r), 1 − r ≠ 0 ⇒ O.le (Σ_{i<n} rⁱ) (inv (1 − r))
    tail_le_O     if O.le 0 c then c times
  (Accumulated error of the agent3 InfVol4D.cauchy_of_rate kind directly in O.le.)
  Lean 4 core only, no axioms.
-/
import lib.ORingField
import lib.GeomBound

namespace LibORG
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R) (O : YMChain.ORing K) (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)

include hinv in
theorem gsum_le_O {r : R} (hr : O.le K.zero r) (h1 : O.le K.zero (sub K K.one r)) (h0 : sub K K.one r ≠ K.zero) (n : Nat) :
    O.le (LibGeomB.gsum K r n) (inv (sub K K.one r)) :=
  LibORB.toO K O (LibGeomB.gsum_le K (LibORB.posOf K O) (LibORF.ofORing K O inv hinv) hr h1 h0 n)

include hinv in
theorem tail_le_O {r c : R} (hc : O.le K.zero c) (hr : O.le K.zero r) (h1 : O.le K.zero (sub K K.one r))
    (h0 : sub K K.one r ≠ K.zero) (n : Nat) :
    O.le (K.mul c (LibGeomB.gsum K r n)) (K.mul c (inv (sub K K.one r))) :=
  LibORB.toO K O (LibGeomB.tail_le K (LibORB.posOf K O) (LibORF.ofORing K O inv hinv) hc hr h1 h0 n)

end LibORG

#print axioms LibORG.gsum_le_O
#print axioms LibORG.tail_le_O

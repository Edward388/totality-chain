/-
  bsd/Rank4Cert2.lean — T39 cycle 603 (goal G316b): rank ≥ 4 for n = 46274, 46754, from four points each whose 2-descent
  images with the torsion images span order 64 (block searches, tools/rank4scan.py). Both have s₂ = 4, so with Monsky's
  bound (cited) the rank is 4. Lean 4 core plus bsd/Rank4Cert (prods), rfl.
-/
import bsd.Rank4Cert

namespace Rank4Cert2
open CongruentPoints5 DescentCert Rank2Cert Rank3Cert Rank4Cert

def rows : List (Nat × List (Bool × Nat × Nat × Nat)) := [
   (46274, [(true, 46818, 1, 1539792), (false, 4802, 1, 3189312), (false, 28224, 1, 6160560), (false, 37026, 1, 5340720)]),
   (46754, [(true, 116162, 1, 36242544), (false, 28322, 1, 6260352), (false, 13968, 7, 270753384), (true, 36300625, 6, 218476037575)])]

theorem on_curve : rows.all (fun r => r.2.all (fun p => onC r.1 p.1 p.2.1 p.2.2.1 p.2.2.2)) = true := rfl
theorem nprods : rows.all (fun r => Nat.beq (prods (r.2.map (img r.1))).length 15) = true := rfl
theorem indep : rows.all (fun r => (prods (r.2.map (img r.1))).all (nontriv r.1)) = true := rfl

end Rank4Cert2

#print axioms Rank4Cert2.on_curve
#print axioms Rank4Cert2.nprods
#print axioms Rank4Cert2.indep

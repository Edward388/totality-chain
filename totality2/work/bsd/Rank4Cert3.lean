/-
  bsd/Rank4Cert3.lean — T39 cycle 657 (goal G369): rank ≥ 4 for n = 57715, from four points whose 2-descent
  images with the torsion images span order 64 (blocks 54001–58000, tools/rank4scan.py). s₂ = 4 (MonskyCheck289),
  so with Monsky's bound (cited) the rank is 4. Lean 4 core plus bsd/Rank4Cert (prods), rfl.
-/
import bsd.Rank4Cert

namespace Rank4Cert3
open CongruentPoints5 DescentCert Rank2Cert Rank3Cert Rank4Cert

def rows : List (Nat × List (Bool × Nat × Nat × Nat)) := [
   (57715, [(true, 91035, 1, 21241500), (false, 19600, 1, 7599900), (false, 56644, 1, 2633946), (true, 187765, 1, 77423100)])]

theorem on_curve : rows.all (fun r => r.2.all (fun p => onC r.1 p.1 p.2.1 p.2.2.1 p.2.2.2)) = true := rfl
theorem nprods : rows.all (fun r => Nat.beq (prods (r.2.map (img r.1))).length 15) = true := rfl
theorem indep : rows.all (fun r => (prods (r.2.map (img r.1))).all (nontriv r.1)) = true := rfl

end Rank4Cert3

#print axioms Rank4Cert3.on_curve
#print axioms Rank4Cert3.nprods
#print axioms Rank4Cert3.indep

/-
  bsd/Rank2Heeg36.lean — T39 goal G854c (route e): rank >= 2 for 5 congruent curves E_n (n from 198331 to 198481,
  root number +1, missing from earlier Rank2/3/4Cert files) from two points each whose 2-descent images are
  independent of each other and of the torsion images (as Rank2Cert). Points were found by PARI/GP ellrank (effort 2)
  on Kamiak, a2_r2e 31997784 (search only); every check below is by rfl in Lean 4 core. All tested integers are below
  2^256 (isqrtGo fuel).
-/
import bsd.Rank2Cert

namespace Rank2Heeg36
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (198331, (false, 193769387, 61, 9912466761372), (true, 2923841643125, 3821, 692708753182878900)),
   (198361, (false, 1533449836666944, 168925, 213366812422890480706296), (true, 807753241, 62, 7576184122635)),
   (198402, (false, 27524247304092080419409298, 17575647043, 287283738972500946843080099107297989600), (false, 318454818, 47, 5373396206640)),
   (198434, (true, 548208, 1, 378375192), (true, 3353883251417453736639556414, 106048592911, 144993320800783098736578824792094604912080)),
   (198481, (false, 328680234872195103, 4495348, 2291760730623519551881354449), (true, 163845545968, 279, 66025623889959812))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Heeg36

#print axioms Rank2Heeg36.on_curve
#print axioms Rank2Heeg36.indep
#print axioms Rank2Heeg36.count

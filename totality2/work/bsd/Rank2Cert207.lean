/-
  bsd/Rank2Cert207.lean — T39 cycle 569 (goal G283): rank ≥ 2 for 5 of the 11 congruent curves in 42001–42200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert207
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (42001, (true, 1853390753550625, 53784, 79618744713056429882575), (true, 99998585191329841, 335279, 31586839194108430491330000)),
   (42074, (true, 2693114666, 35, 139734202429536), (false, 1392088922, 631, 622875601789392)),
   (42090, (true, 78579454, 35, 525648810392), (true, 806725, 3, 639732925)),
   (42161, (true, 6028288, 9, 12196909088), (false, 21856023, 23, 20774032356)),
   (42195, (true, 1364305, 4, 1384769575), (true, 11260313638890625, 476956, 624702598793477349250625))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert207

#print axioms Rank2Cert207.on_curve
#print axioms Rank2Cert207.indep
#print axioms Rank2Cert207.count

/-
  bsd/Rank2Cert.lean — T39 cycle 263 (goal G13): rank ≥ 2 for all 8 rank-2 congruent curves in 801–1000, from two points
  whose 2-descent images are independent of each other and of the torsion images.

  Lean 4 core plus bsd/CongruentPoints5 (onC), bsd/DescentCert (isSqI), rfl. Each row (n, P₁, P₂), P = (±a/b², c/b³),
  found by bsd_rank2_points.py (a2_r2pts, NUMERIC_BSD_RANK2PTS.jsonl). Checked:
    on_curve   both points lie on y² = x³ − n²x
    indep      for each of δ(P₁), δ(P₂), δ(P₁)δ(P₂) and each torsion image (u, v): X·u or Y·v is not a square
               (X = ±a, Y = X − nb²; products coordinatewise) — the images span a group of order 16 in (Q*/Q*²)²,
               so E/2E has order ≥ 16 = 2^{r+2} and r ≥ 2 (DescentHomFull, TorsionShift, TorsionImage; tors = E[2] cited).
  n = 866: second point x = 2·2881²/73² from the C search bsd_r2search.c (a2_r2s866, u, v ≤ 10⁴).
-/
import bsd.CongruentPoints5
import bsd.DescentCert

namespace Rank2Cert
open CongruentPoints5 DescentCert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) :=
  [(866, (false, 578, 1, 15504), (true, 16600322, 73, 64969361856)),
   (889, (true, 436921, 17, 233597400), (true, 112903, 1, 37935408)),
   (890, (true, 1338649, 22, 1466438493), (true, 13690, 1, 1598400)),
   (905, (true, 32761, 6, 622459), (false, 906304, 53, 2261098056)),
   (915, (true, 3721, 2, 40931), (true, 960, 1, 9000)),
   (985, (false, 99225, 13, 42102900), (false, 166464, 13, 235416)),
   (987, (true, 271803, 13, 111881700), (true, 3388, 1, 188650)),
   (995, (true, 198025, 2, 88103325), (true, 2205, 1, 92400))]

theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl

def img (n : Nat) (p : Bool × Nat × Nat × Nat) : Int × Int :=
  let X : Int := if p.1 then p.2.1 else - (p.2.1 : Int)
  (X, X - (n : Int) * p.2.2.1 * p.2.2.1)

def nontriv (n : Nat) (xy : Int × Int) : Bool :=
  let m : Int := n
  [((1 : Int), (1 : Int)), (-1, -m), (m, 2), (-m, -2 * m)].all (fun (u, v) => !(isSqI (xy.1 * u)) || !(isSqI (xy.2 * v)))

def indepRow (r : Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) : Bool :=
  let a := img r.1 r.2.1; let b := img r.1 r.2.2
  nontriv r.1 a && nontriv r.1 b && nontriv r.1 (a.1 * b.1, a.2 * b.2)

theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 8 := rfl

end Rank2Cert

#print axioms Rank2Cert.on_curve
#print axioms Rank2Cert.indep
#print axioms Rank2Cert.count

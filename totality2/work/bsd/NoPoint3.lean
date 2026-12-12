/-
  bsd/NoPoint3.lean — T39 goal G906a4-3d2f-4: the descent closed up to its arithmetic inputs. For y² = x³ − n²x
  (n ≠ 0), if
    sel: the descent image of every reduced point is trivial or the image of (0,0), (n,0) or (−n,0), and
    box: no reduced point has measure μ = u² + d⁴ at most B, where (2c)²·2(N²+1)N² ≤ B, c = 8n⁴, N = |n|,
  then the curve has no reduced point with v ≠ 0 (HalfDesc2.no_point2 with the translation input of
  TorImage4.tr_of_sel).
    no_point3
  Lean 4 core plus bsd/HalfDesc2, bsd/TorImage4.
-/
import bsd.HalfDesc2
import bsd.TorImage4

namespace NoPoint3
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge HalfDesc TorImage4

/-- **No point outside the torsion, from the 2-Selmer dichotomy and a finite box.** -/
theorem no_point3 (n : Int) (hn0 : n ≠ 0) (c B : Nat) (hc : 8 * (n * n * (n * n)) = Int.ofNat c) (hc0 : 0 < c)
    (hn : Le intR intCone intR.one (intR.mul n n))
    (hKB : (c + c) * (c + c) * (2 * (n.natAbs * n.natAbs + 1) * (n.natAbs * n.natAbs)) ≤ B)
    (sel : ∀ P, NT n P → TrivImg n P ∨ Cls0 n P ∨ ClsT n P ∨ ClsT (-n) P)
    (box : ∀ Q, NT n Q → mu Q ≤ B → False) (P : Pt) : ¬ NT n P :=
  HalfDesc2.no_point2 n c B _ hc hc0 hn hKB (tr_of_sel n hn0 sel) box P

end NoPoint3

#print axioms NoPoint3.no_point3

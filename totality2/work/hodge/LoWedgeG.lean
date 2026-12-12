/-
  hodge/LoWedgeG.lean — HODGE goal HC-T1c-e4f (onto, lower case, the wedge with the chart point): for g = (b·u, b)
  and the lower-chart point p = (fn·conj(d), fd) the wedge g₀p₁ − g₁p₀ = b·(fd·u − fn·conj(d)) has
    |g₀p₁ − g₁p₀|² = |b|² · |X|²        (|X|² = xn u d fd fn, hodge/LoWedge)
  which turns the hypothesis of hodge/AngApprox into a bound on the defect X.
    wedge_eq    the statement
  Lean 4 core plus hodge/LoWedge. Proofs by hand.
-/
import hodge.LoWedge

namespace LoWedgeG
open Open.HodgeF LibRat Open.RQ P1OctBox LoWedge

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The wedge of (b u, b) with (fn conj d, fd).** -/
theorem wedge_eq (b u d : GQ) (fd fn : Q) :
    gnorm2 (gsub (gmul (gmul b u) (fd, ratR.zero)) (gmul b (M fn d.1, N (M fn d.2))))
      = M (gnorm2 b) (xn u d fd fn) := by
  show A (M (A (A (M (A (M b.1 u.1) (N (M b.2 u.2))) fd) (N (M (A (M b.1 u.2) (M b.2 u.1)) ratR.zero)))
              (N (A (M b.1 (M fn d.1)) (N (M b.2 (N (M fn d.2)))))))
            (A (A (M (A (M b.1 u.1) (N (M b.2 u.2))) fd) (N (M (A (M b.1 u.2) (M b.2 u.1)) ratR.zero)))
              (N (A (M b.1 (M fn d.1)) (N (M b.2 (N (M fn d.2))))))))
        (M (A (A (M (A (M b.1 u.1) (N (M b.2 u.2))) ratR.zero) (M (A (M b.1 u.2) (M b.2 u.1)) fd))
              (N (A (M b.1 (N (M fn d.2))) (M b.2 (M fn d.1)))))
            (A (A (M (A (M b.1 u.1) (N (M b.2 u.2))) ratR.zero) (M (A (M b.1 u.2) (M b.2 u.1)) fd))
              (N (A (M b.1 (N (M fn d.2))) (M b.2 (M fn d.1))))))
      = M (A (M b.1 b.1) (M b.2 b.2))
          (A (M (A (M fd u.1) (N (M fn d.1))) (A (M fd u.1) (N (M fn d.1))))
            (M (A (M fd u.2) (M fn d.2)) (A (M fd u.2) (M fn d.2))))
  generalize b.1 = b1
  generalize b.2 = b2
  generalize u.1 = u1
  generalize u.2 = u2
  generalize d.1 = d1
  generalize d.2 = d2
  lib_ring

end LoWedgeG

#print axioms LoWedgeG.wedge_eq

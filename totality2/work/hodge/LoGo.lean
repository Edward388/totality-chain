/-
  hodge/LoGo.lean — HODGE goal HC-T1c-e4f (the lower case, assembled): let z be close to g = (b·u, b) and
  E = e²|z|² > 0. Starting from a bracket iv for c (hodge/OctBisSq), pick the depth k first (hodge/LoPick, with the
  k-independent constant K = 32·wid(iv) + 32|u|²), then a direction d at that depth (hodge/LoDir6.lo_dir), bisect
  (hodge/LoFill), and bound the chart point from below (hodge/LoPNorm.p_norm); hodge/LoAngle.lo_angle gives
  AngleLeN z p e for the lower-chart point p = (fn·conj(d), fd) at the upper end of the bisected bracket.
  The depth is chosen before the direction, so no choice of a sequence of directions is needed.
    lo_go       the statement
  Lean 4 core plus hodge/LoFill, hodge/LoPNorm, hodge/LoAngle, hodge/LoPick, hodge/LoDir6. Proofs by hand.
-/
import hodge.LoFill
import hodge.LoPNorm
import hodge.LoAngle
import hodge.LoPick
import hodge.LoDir6

namespace LoGo
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle OctBis OctBisSq LoMod LoWedge AngleW AngleWedge AngApprox
  LoAngle LoPNorm

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **The lower case: some depth and direction give the angle bound.** -/
theorem lo_go (z0 z1 b u : GQ) (c e : Q) (iv : Q × Q) (hc : ratPos.nn c) (hc2 : ratPos.nn (A T2 (N (M c c))))
    (hiv : ratPos.nn iv.1) (hw0 : ratPos.nn (wid iv)) (eh0 : EndOk c iv.2)
    (h0 : tst2 c (A (M u.1 u.1) (M u.2 u.2)) iv.1 = false) (h1 : tst2 c (A (M u.1 u.1) (M u.2 u.2)) iv.2 = true)
    (hz : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hE : ratPos.nn (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
    (hE0 : M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) ≠ zeroQ) :
    ∃ (k : Nat) (d : GQ), AngleLeN [z0, z1]
      [(M (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2) d.1,
        N (M (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2) d.2)),
       (fd c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2, ratR.zero)] e := by
  obtain ⟨k, hP1, hk⟩ := LoPick.lo_pick (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
    (M (M T2 T2) (M (M T2 (M T2 T2)) (M (gnorm2 b)
      (A (M (M T2 (M T2 (M T2 (M T2 T2)))) (wid iv)) (M (M T2 (M T2 (M T2 (M T2 T2)))) (A (M u.1 u.1) (M u.2 u.2)))))))
    hE hE0
  obtain ⟨d, hd, hρ, hι⟩ := LoDir6.lo_dir u k
  refine ⟨k, d, ?_⟩
  have hX := LoFill.lo_fill u d c iv k hc hc2 hiv hw0 eh0 h0 h1 hd hρ hι
  have hp := p_norm c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2 d hc2
  refine lo_angle z0 z1 b u d (fd c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2)
    (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2) e (pw k)
    (A (M (M T2 (M T2 (M T2 (M T2 T2)))) (wid iv)) (M (M T2 (M T2 (M T2 (M T2 T2)))) (A (M u.1 u.1) (M u.2 u.2))))
    hz hP1 hX ?_
  have hPn : ratPos.nn (pw k) := by
    have e1 : pw k = A (A (pw k) (N ratR.one)) ratR.one := by
      generalize pw k = P
      lib_ring
    rw [e1]
    exact ratPos.nn_add _ _ hP1 P1OctBox.one_nn
  have hrest := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hPn hE) hp
  apply half_nn
  apply half_nn
  generalize A (M (M T2 (M T2 (M T2 (M T2 T2)))) (wid iv)) (M (M T2 (M T2 (M T2 (M T2 T2)))) (A (M u.1 u.1) (M u.2 u.2))) = K
    at hk ⊢
  generalize A (A ratR.zero (gnorm2 (M (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2) d.1,
      N (M (fn c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2) d.2))))
      (gnorm2 (fd c (bis (tst2 c (A (M u.1 u.1) (M u.2 u.2))) k iv).2, ratR.zero)) = W at hrest ⊢
  generalize pw k = P at hk hrest ⊢
  generalize A (A ratR.zero (gnorm2 z0)) (gnorm2 z1) = Z at hk hrest ⊢
  generalize gnorm2 b = B at hk ⊢
  have e2 : M T2 (M T2 (A (M P (M (M e e) (M Z W))) (N (M (M T2 (M T2 T2)) (M B K)))))
      = A (A (M P (M (M e e) Z)) (N (M (M T2 T2) (M (M T2 (M T2 T2)) (M B K)))))
        (M (M P (M (M e e) Z)) (A (M (M T2 T2) W) (N ratR.one))) := by lib_ring
  rw [e2]
  exact ratPos.nn_add _ _ hk hrest

end LoGo

#print axioms LoGo.lo_go

/-
  hodge/LoEnd.lean — HODGE goal HC-T1c-e5 (the starting bracket of the lower case): with c ≥ 1 and ic = 1/c, the
  upper end r = ic satisfies the end-point facts (hodge/LoMod.EndOk), and the test of hodge/OctBisSq is true there
  exactly when |u|² ≤ c² (fd(ic) = ic², fn(ic) = ic, so fn² − U·fd² = ic⁴(c² − U)).
    end_ok    EndOk c ic
    tst_end   U ≤ c² ⇒ tst2 c U ic = true
  Lean 4 core plus hodge/LoMod, hodge/BleOf. Proofs by hand.
-/
import hodge.LoMod
import hodge.BleOf

namespace LoEnd
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle OctBis OctBisSq LoMod LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The upper end 1/c of the starting bracket.** -/
theorem end_ok (c ic : Q) (hc1 : ratPos.nn (A c (N ratR.one))) (hi : ratPos.nn ic)
    (hci : M c ic = ratR.one) : EndOk c ic := by
  refine ⟨hi, ?_, ?_⟩
  · rw [hci]
    have e : ratR.zero = A ratR.one (N ratR.one) := by lib_ring
    rw [← e]
    exact ratPos.nn_zero
  · have e : A ratR.one (N ic) = A (M c ic) (N ic) := by rw [hci]
    have e2 : A (M c ic) (N ic) = M ic (A c (N ratR.one)) := by lib_ring
    rw [e, e2]
    exact ratPos.nn_mul _ _ hi hc1

/-- **The test is true at 1/c when |u|² ≤ c².** -/
theorem tst_end (c ic U : Q) (hi : ratPos.nn ic) (hci : M c ic = ratR.one)
    (hU : ratPos.nn (A (M c c) (N U))) : tst2 c U ic = true := by
  apply BleOf.ble_of_nn
  show ratPos.nn (A (M (M c (M ic ic)) (M c (M ic ic)))
    (N (M U (M (A (A (M ic ic) ratR.one) (N (M c ic))) (A (A (M ic ic) ratR.one) (N (M c ic)))))))
  have e : A (M (M c (M ic ic)) (M c (M ic ic)))
      (N (M U (M (A (A (M ic ic) ratR.one) (N (M c ic))) (A (A (M ic ic) ratR.one) (N (M c ic))))))
      = A (M (M (M ic ic) (M ic ic)) (A (M c c) (N U)))
        (M U (M (A (M c ic) (N ratR.one)) (A (M ic ic) (A (A (M ic ic) ratR.one) (N (M c ic)))))) := by
    lib_ring
  have h2 : M U (M (A (M c ic) (N ratR.one)) (A (M ic ic) (A (A (M ic ic) ratR.one) (N (M c ic)))))
      = ratR.zero := by
    rw [hci]
    lib_ring
  rw [e, h2]
  have h1 : ratPos.nn (M (M (M ic ic) (M ic ic)) (A (M c c) (N U))) :=
    ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hi hi) (ratPos.nn_mul _ _ hi hi)) hU
  have e3 : A (M (M (M ic ic) (M ic ic)) (A (M c c) (N U))) ratR.zero
      = M (M (M ic ic) (M ic ic)) (A (M c c) (N U)) := by lib_ring
  rw [e3]
  exact h1

end LoEnd

#print axioms LoEnd.end_ok
#print axioms LoEnd.tst_end

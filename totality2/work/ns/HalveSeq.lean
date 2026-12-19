/-
  ns/HalveSeq.lean — T37 goal G795cnB-S6c1 (a halving sequence decays geometrically and its sum is bounded): for a
  sequence z of nonnegative rationals and c >= 0 with
      2 c z_{j+1} <= c z_j            (every j; the form given by ns/PicardContr.pc_contr with c = nu)
  one has
      2^j c z_j <= c z_0              (halve_pow)
      c (z_0 + ... + z_j) + c z_j <= 2 c z_0    (halve_sum: the partial sums stay below 2 z_0).
    tw          2^j
    halve_pow, halve_sum   the statements
  Lean 4 core plus ns/ShiftSum (nn_eq). Proofs by hand.
-/
import ns.ShiftSum

namespace HalveSeq
open LibRat LibRing ShiftSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- 2^j. -/
def tw : Nat → Q
  | 0 => ratR.one
  | j + 1 => A (tw j) (tw j)

theorem tw_nn : ∀ j, ratPos.nn (tw j)
  | 0 => ex_one_nn
  | j + 1 => ratPos.nn_add _ _ (tw_nn j) (tw_nn j)

/-- The partial sum z_0 + ... + z_j. -/
def psum (z : Nat → Q) : Nat → Q
  | 0 => z 0
  | j + 1 => A (psum z j) (z (j + 1))

/-- **2^j c z_j <= c z_0.** -/
theorem halve_pow (c : Q) (z : Nat → Q) (h : ∀ j, ratPos.nn (A (M c (z j)) (N (M (A c c) (z (j + 1)))))) :
    ∀ j, ratPos.nn (A (M c (z 0)) (N (M (tw j) (M c (z j)))))
  | 0 => ShiftSum.nn_eq _ ratR.zero (by
      show A (M c (z 0)) (N (M ratR.one (M c (z 0)))) = ratR.zero
      generalize M c (z 0) = p
      lib_ring) ratPos.nn_zero
  | j + 1 => ShiftSum.nn_eq _ (A (A (M c (z 0)) (N (M (tw j) (M c (z j)))))
      (M (tw j) (A (M c (z j)) (N (M (A c c) (z (j + 1))))))) (by
        show A (M c (z 0)) (N (M (A (tw j) (tw j)) (M c (z (j + 1))))) = _
        generalize tw j = w
        generalize z 0 = a
        generalize z j = b
        generalize z (j + 1) = e
        lib_ring)
      (ratPos.nn_add _ _ (halve_pow c z h j) (ratPos.nn_mul _ _ (tw_nn j) (h j)))

/-- **c (z_0 + ... + z_j) + c z_j <= 2 c z_0.** -/
theorem halve_sum (c : Q) (z : Nat → Q) (h : ∀ j, ratPos.nn (A (M c (z j)) (N (M (A c c) (z (j + 1)))))) :
    ∀ j, ratPos.nn (A (M (A c c) (z 0)) (N (A (M c (psum z j)) (M c (z j)))))
  | 0 => ShiftSum.nn_eq _ ratR.zero (by
      show A (M (A c c) (z 0)) (N (A (M c (z 0)) (M c (z 0)))) = ratR.zero
      generalize z 0 = a
      lib_ring) ratPos.nn_zero
  | j + 1 => ShiftSum.nn_eq _ (A (A (M (A c c) (z 0)) (N (A (M c (psum z j)) (M c (z j)))))
      (A (M c (z j)) (N (M (A c c) (z (j + 1)))))) (by
        show A (M (A c c) (z 0)) (N (A (M c (A (psum z j) (z (j + 1)))) (M c (z (j + 1))))) = _
        generalize psum z j = s
        generalize z 0 = a
        generalize z j = b
        generalize z (j + 1) = e
        lib_ring)
      (ratPos.nn_add _ _ (halve_sum c z h j) (h j))

end HalveSeq

#print axioms HalveSeq.tw
#print axioms HalveSeq.tw_nn
#print axioms HalveSeq.psum
#print axioms HalveSeq.halve_pow
#print axioms HalveSeq.halve_sum

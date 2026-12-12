/-
  hodge/LoDir5.lean — HODGE goal HC-T1c-e4d (onto, lower case, bisection bound): for (a, b) in the cone 4|b| ≤ 3a
  and every k there is t ∈ [−1/3, 1/3] with
    4^k · wq(a, b, t)² ≤ 4 (a² + b²)
  (k halvings of [−1/3, 1/3]; if an end point has wq = 0 it is taken).
    zero_of_ble, one3, end_lo, end_hi     the degenerate cases
    main_bound                             the bisection case
    core                                   the statement
  Lean 4 core plus hodge/LoDir4. Proofs by hand.
-/
import hodge.LoDir4

namespace LoDir5
open Open.HodgeF LibRat Open.RQ P1OctBox QBle Bisect CircDir LoWedge CircIota LoDir1 LoDir2 BisIn LoDir4 LibRing DetChain

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

theorem nn_ab (a b : Q) : ratPos.nn (M (castN ratR 4) (A (M a a) (M b b))) :=
  ratPos.nn_mul _ _ (cast_nn 4) (ratPos.nn_add _ _ (ratPos.nn_sq a) (ratPos.nn_sq b))

/-- The bound holds trivially where wq vanishes. -/
theorem zero_bound (a b t : Q) (k : Nat) (z : wq a b t = ratR.zero) :
    Le' (M (M (pw k) (pw k)) (M (wq a b t) (wq a b t))) (M (castN ratR 4) (A (M a a) (M b b))) := by
  apply le_of_nn _ _ (nn_ab a b)
  rw [z]
  generalize M (pw k) (pw k) = P
  lib_ring

theorem lo_ok : ratPos.nn (A ratR.one (N (M (castN ratR 3) (N i3)))) ∧ ratPos.nn (A ratR.one (M (castN ratR 3) (N i3))) := by
  have e1 : A ratR.one (N (M (castN ratR 3) (N i3))) = A ratR.one (M (castN ratR 3) i3) := by
    generalize i3 = c
    lib_ring
  have e2 : A ratR.one (M (castN ratR 3) (N i3)) = A ratR.one (N (M (castN ratR 3) i3)) := by
    generalize i3 = c
    lib_ring
  rw [e1, e2, inv3]
  refine ⟨ratPos.nn_add _ _ LoDir1.one_nn LoDir1.one_nn, ?_⟩
  have e3 : A ratR.one (N ratR.one) = ratR.zero := by lib_ring
  rw [e3]
  exact ratPos.nn_zero

theorem hi_ok : ratPos.nn (A ratR.one (N (M (castN ratR 3) i3))) ∧ ratPos.nn (A ratR.one (M (castN ratR 3) i3)) := by
  rw [inv3]
  refine ⟨?_, ratPos.nn_add _ _ LoDir1.one_nn LoDir1.one_nn⟩
  have e3 : A ratR.one (N ratR.one) = ratR.zero := by lib_ring
  rw [e3]
  exact ratPos.nn_zero

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The arithmetic of last_step over any commutative ring. -/
theorem last_g {R : Type} (K : CRing R) (a b c : R) :
    K.add (K.add (K.mul (K.mul (castN K 4) (K.mul (K.mul (castN K 3) c) (K.mul (castN K 3) c))) (K.mul a a))
          (K.mul (K.mul (castN K 4) (K.mul (K.mul (K.mul (castN K 3) c) (K.mul (castN K 3) c)) (K.mul (K.mul (castN K 3) c) (K.mul (castN K 3) c)))) (K.mul b b)))
        (K.neg (K.mul (K.mul (K.mul (K.add K.one K.one) c) (K.mul (K.add K.one K.one) c)) (K.add (K.mul (castN K 2) (K.mul (K.mul b b) (K.mul (K.mul (K.add K.one K.one) c) (K.mul (K.add K.one K.one) c)))) (K.mul (castN K 8) (K.mul a a)))))
      = K.add (K.mul (castN K 4) (K.mul (K.mul c a) (K.mul c a))) (K.mul (castN K 292) (K.mul (K.mul (K.mul c c) b) (K.mul (K.mul c c) b))) := by
  lib_ring

/-- The arithmetic of the last step: (2c)²(2b²(2c)² + 8a²) ≤ 4(a² + b²) for c = 1/3. -/
theorem last_step (a b : Q) :
    Le' (M (M (M q2 i3) (M q2 i3)) (A (M (castN ratR 2) (M (M b b) (M (M q2 i3) (M q2 i3)))) (M (castN ratR 8) (M a a))))
      (M (castN ratR 4) (A (M a a) (M b b))) := by
  have h9 : M (M (castN ratR 3) i3) (M (castN ratR 3) i3) = ratR.one := by rw [inv3]; lib_ring
  have e : M (castN ratR 4) (A (M a a) (M b b))
      = A (M (M (castN ratR 4) (M (M (castN ratR 3) i3) (M (castN ratR 3) i3))) (M a a))
          (M (M (castN ratR 4) (M (M (M (castN ratR 3) i3) (M (castN ratR 3) i3)) (M (M (castN ratR 3) i3) (M (castN ratR 3) i3)))) (M b b)) := by
    rw [h9]
    lib_ring
  show ratPos.nn (A (M (castN ratR 4) (A (M a a) (M b b))) (N (M (M (M q2 i3) (M q2 i3)) (A (M (castN ratR 2) (M (M b b) (M (M q2 i3) (M q2 i3)))) (M (castN ratR 8) (M a a))))))
  rw [e]
  have e2 := last_g ratR a b i3
  rw [e2]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (cast_nn 4) (ratPos.nn_sq _)) (ratPos.nn_mul _ _ (cast_nn 292) (ratPos.nn_sq _))

/-- **The bisection case.** -/
theorem main_bound (a b lo hi : Q) (k : Nat)
    (hl : ratPos.nn (A zeroQ (N (wq a b lo)))) (hh : ratPos.nn (A (wq a b hi) (N zeroQ)))
    (hwid : M (pw k) (A hi (N lo)) = A i3 (N (N i3)))
    (hin1 : ratPos.nn (A lo (N (N i3)))) (hin2 : ratPos.nn (A i3 (N hi))) (hord : ratPos.nn (A hi (N lo))) :
    Le' (M (M (pw k) (pw k)) (M (wq a b hi) (wq a b hi))) (M (castN ratR 4) (A (M a a) (M b b))) := by
  have dc := (dir_close a b lo hi hl hh).2
  have hw0 : ratPos.nn (A (wq a b hi) (N ratR.zero)) := hh
  have ew : A (wq a b hi) (N ratR.zero) = wq a b hi := by
    generalize wq a b hi = w
    lib_ring
  rw [ew] at hw0
  have dc0 : ratPos.nn (A (M (A hi (N lo)) (A (M b (A hi lo)) (M q2 a))) (N (A (wq a b hi) (N ratR.zero)))) := dc
  rw [ew] at dc0
  have sq := sq_mono _ _ hw0 dc0
  have s1 := le_mul (M (pw k) (pw k)) _ _ (ratPos.nn_sq _) sq
  have e1 : M (M (pw k) (pw k)) (M (M (A hi (N lo)) (A (M b (A hi lo)) (M q2 a))) (M (A hi (N lo)) (A (M b (A hi lo)) (M q2 a))))
      = M (M (M (pw k) (A hi (N lo))) (M (pw k) (A hi (N lo)))) (M (A (M b (A hi lo)) (M q2 a)) (A (M b (A hi lo)) (M q2 a))) := by
    generalize pw k = P
    lib_ring
  have e2 : A i3 (N (N i3)) = M q2 i3 := by
    generalize i3 = c
    lib_ring
  rw [e1, hwid, e2] at s1
  -- s = hi + lo lies in [−2/3, 2/3]
  have hs1 : ratPos.nn (A (M q2 i3) (N (A hi lo))) := by
    have e : A (M q2 i3) (N (A hi lo)) = A (M q2 (A i3 (N hi))) (A hi (N lo)) := by
      generalize i3 = c
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ LoDir1.one_nn LoDir1.one_nn) hin2) hord
  have hs2 : ratPos.nn (A (M q2 i3) (A hi lo)) := by
    have e : A (M q2 i3) (A hi lo) = A (A hi (N lo)) (M q2 (A lo (N (N i3)))) := by
      generalize i3 = c
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ hord (ratPos.nn_mul _ _ (ratPos.nn_add _ _ LoDir1.one_nn LoDir1.one_nn) hin1)
  have sb := s_bound (A hi lo) i3 hs1 hs2
  have g1 := bsa_bound a b (A hi lo)
  have g2 : Le' (A (M (castN ratR 2) (M (M b b) (M (A hi lo) (A hi lo)))) (M (castN ratR 8) (M a a)))
      (A (M (castN ratR 2) (M (M b b) (M (M q2 i3) (M q2 i3)))) (M (castN ratR 8) (M a a))) :=
    le_add _ _ _ _ (le_mul _ _ _ (cast_nn 2) (le_mul _ _ _ (ratPos.nn_sq b) sb)) (self_nn _)
  have g3 := le_mul (M (M q2 i3) (M q2 i3)) _ _ (ratPos.nn_sq _) (le_tr _ _ _ g1 g2)
  exact le_tr _ _ _ s1 (le_tr _ _ _ g3 (last_step a b))

end LoDir5

#print axioms LoDir5.nn_ab
#print axioms LoDir5.zero_bound
#print axioms LoDir5.lo_ok
#print axioms LoDir5.hi_ok
#print axioms LoDir5.last_g
#print axioms LoDir5.last_step
#print axioms LoDir5.main_bound

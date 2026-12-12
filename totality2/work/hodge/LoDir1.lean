/-
  hodge/LoDir1.lean — HODGE goal HC-T1c-e4d (onto, lower case, direction): the sign of the real part on the
  bisection window. For a target (a, b) in the cone 4|b| ≤ 3a and a parameter t with |3t| ≤ 1, the real part of
  (a, b)·(1 − t², 2t) is nonnegative:
    base_id    216 (a(1 − t²) + 2bt) = (3a − 4b)(3 − 6t)(12 + 6t) + (3a + 4b)(3 + 6t)(12 − 6t)
    base_rho   3a ± 4b ≥ 0, 1 ± 3t ≥ 0  ⇒  a(1 − t²) + 2bt ≥ 0
  and the first octant 0 ≤ q ≤ p lands in that cone after the turn by (12 − 5i)/13 (12² + 5² = 13²):
    oct_cone   0 ≤ q ≤ p  ⇒  a = 12p + 5q, b = 5p − 12q satisfy 3a − 4b ≥ 0 and 3a + 4b ≥ 0
  The bracket end points t = ∓1/3 of hodge/CircDir have wedge of the right sign in the same cone (wq_lo, wq_hi).
  Lean 4 core plus hodge/CircDir. Proofs by hand.
-/
import hodge.CircDir

namespace LoDir1
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect QBle CircDir LibRing DetChain

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem one_nn : ratPos.nn ratR.one := ⟨1, rfl⟩

theorem cast_nn : ∀ n : Nat, ratPos.nn (castN ratR n)
  | 0 => ratPos.nn_zero
  | n + 1 => ratPos.nn_add _ _ one_nn (cast_nn n)

/-- 1/6. -/
def i6 : Q := normQ 1 6 (Nat.succ_le_succ (Nat.zero_le 5))

theorem inv6 : M (castN ratR 6) i6 = ratR.one := rfl

theorem i6_nn : ratPos.nn i6 := ⟨1, rfl⟩

theorem cancelK (c ic W : Q) (hc : M c ic = ratR.one) (hic : ratPos.nn ic) (h : ratPos.nn (M c W)) :
    ratPos.nn W := by
  have e : W = M ic (M c W) := by
    have e1 : M ic (M c W) = M (M c ic) W := by lib_ring
    rw [e1, hc]
    lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ hic h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The identity over any commutative ring (no evaluation of the constants). -/
theorem base_id_g {R : Type} (K : CRing R) (a b t : R) :
    K.mul (castN K 6) (K.mul (castN K 6) (K.mul (castN K 6) (K.add (K.mul a (K.add K.one (K.neg (K.mul t t)))) (K.mul b (K.mul (castN K 2) t)))))
      = K.add (K.mul (K.add (K.mul (castN K 3) a) (K.neg (K.mul (castN K 4) b)))
            (K.mul (K.add (K.mul (castN K 2) (K.add K.one (K.neg (K.mul (castN K 3) t)))) K.one)
               (K.add (K.mul (castN K 2) (K.add K.one (K.mul (castN K 3) t))) (castN K 10))))
          (K.mul (K.add (K.mul (castN K 3) a) (K.mul (castN K 4) b))
            (K.mul (K.add (K.mul (castN K 2) (K.add K.one (K.mul (castN K 3) t))) K.one)
               (K.add (K.mul (castN K 2) (K.add K.one (K.neg (K.mul (castN K 3) t)))) (castN K 10)))) := by
  lib_ring

theorem base_id (a b t : Q) :
    M (castN ratR 6) (M (castN ratR 6) (M (castN ratR 6) (A (M a (A ratR.one (N (M t t)))) (M b (M (castN ratR 2) t)))))
      = A (M (A (M (castN ratR 3) a) (N (M (castN ratR 4) b)))
            (M (A (M (castN ratR 2) (A ratR.one (N (M (castN ratR 3) t)))) ratR.one)
               (A (M (castN ratR 2) (A ratR.one (M (castN ratR 3) t))) (castN ratR 10))))
          (M (A (M (castN ratR 3) a) (M (castN ratR 4) b))
            (M (A (M (castN ratR 2) (A ratR.one (M (castN ratR 3) t))) ratR.one)
               (A (M (castN ratR 2) (A ratR.one (N (M (castN ratR 3) t)))) (castN ratR 10)))) :=
  base_id_g ratR a b t

/-- **The real part is nonnegative on the window.** -/
theorem base_rho (a b t : Q) (hX : ratPos.nn (A (M (castN ratR 3) a) (N (M (castN ratR 4) b))))
    (hY : ratPos.nn (A (M (castN ratR 3) a) (M (castN ratR 4) b)))
    (h1 : ratPos.nn (A ratR.one (N (M (castN ratR 3) t)))) (h2 : ratPos.nn (A ratR.one (M (castN ratR 3) t))) :
    ratPos.nn (A (M a (A ratR.one (N (M t t)))) (M b (M (castN ratR 2) t))) := by
  have p1 := ratPos.nn_add _ _ (ratPos.nn_mul _ _ (cast_nn 2) h1) one_nn
  have p2 := ratPos.nn_add _ _ (ratPos.nn_mul _ _ (cast_nn 2) h2) (cast_nn 10)
  have p3 := ratPos.nn_add _ _ (ratPos.nn_mul _ _ (cast_nn 2) h2) one_nn
  have p4 := ratPos.nn_add _ _ (ratPos.nn_mul _ _ (cast_nn 2) h1) (cast_nn 10)
  have h := ratPos.nn_add _ _ (ratPos.nn_mul _ _ hX (ratPos.nn_mul _ _ p1 p2))
    (ratPos.nn_mul _ _ hY (ratPos.nn_mul _ _ p3 p4))
  rw [← base_id a b t] at h
  exact cancelK _ _ _ inv6 i6_nn (cancelK _ _ _ inv6 i6_nn (cancelK _ _ _ inv6 i6_nn h))

theorem cone_x_id (p q : Q) :
    A (M (castN ratR 3) (A (M (castN ratR 12) p) (M (castN ratR 5) q)))
        (N (M (castN ratR 4) (A (M (castN ratR 5) p) (N (M (castN ratR 12) q)))))
      = A (M (castN ratR 16) (A p (N q))) (M (castN ratR 79) q) := by
  lib_ring

theorem cone_y_id (p q : Q) :
    A (M (castN ratR 3) (A (M (castN ratR 12) p) (M (castN ratR 5) q)))
        (M (castN ratR 4) (A (M (castN ratR 5) p) (N (M (castN ratR 12) q))))
      = A (M (castN ratR 56) (A p (N q))) (M (castN ratR 23) q) := by
  lib_ring

/-- **The first octant lies in the cone after the turn.** -/
theorem oct_cone (p q : Q) (hq : ratPos.nn q) (hpq : ratPos.nn (A p (N q))) :
    ratPos.nn (A (M (castN ratR 3) (A (M (castN ratR 12) p) (M (castN ratR 5) q)))
        (N (M (castN ratR 4) (A (M (castN ratR 5) p) (N (M (castN ratR 12) q))))))
    ∧ ratPos.nn (A (M (castN ratR 3) (A (M (castN ratR 12) p) (M (castN ratR 5) q)))
        (M (castN ratR 4) (A (M (castN ratR 5) p) (N (M (castN ratR 12) q))))) := by
  refine ⟨?_, ?_⟩
  · rw [cone_x_id]
    exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (cast_nn 16) hpq) (ratPos.nn_mul _ _ (cast_nn 79) hq)
  · rw [cone_y_id]
    exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (cast_nn 56) hpq) (ratPos.nn_mul _ _ (cast_nn 23) hq)

/-- 1/3. -/
def i3 : Q := normQ 1 3 (Nat.succ_le_succ (Nat.zero_le 2))

theorem inv3 : M (castN ratR 3) i3 = ratR.one := rfl

theorem i3_nn : ratPos.nn i3 := ⟨1, rfl⟩

/-- 1/9. -/
def i9 : Q := normQ 1 9 (Nat.succ_le_succ (Nat.zero_le 8))

theorem inv9 : M (castN ratR 9) i9 = ratR.one := rfl

theorem i9_nn : ratPos.nn i9 := ⟨1, rfl⟩

theorem wq_hi_id (a b : Q) :
    M (castN ratR 9) (wq a b i3)
      = A (M (M (castN ratR 6) a) (M (castN ratR 3) i3))
          (A (N (M (castN ratR 9) b)) (M b (M (M (castN ratR 3) i3) (M (castN ratR 3) i3)))) := by
  show M (castN ratR 9) (A (M a (M (A ratR.one ratR.one) i3)) (N (M b (A ratR.one (N (M i3 i3)))))) = _
  generalize i3 = s
  lib_ring

theorem wq_lo_id (a b : Q) :
    M (castN ratR 9) (N (wq a b (N i3)))
      = A (M (M (castN ratR 6) a) (M (castN ratR 3) i3))
          (A (M (castN ratR 9) b) (N (M b (M (M (castN ratR 3) i3) (M (castN ratR 3) i3))))) := by
  show M (castN ratR 9) (N (A (M a (M (A ratR.one ratR.one) (N i3))) (N (M b (A ratR.one (N (M (N i3) (N i3))))))))
    = _
  generalize i3 = s
  lib_ring

/-- **Upper bracket end: wq(1/3) ≥ 0.** -/
theorem wq_hi (a b : Q) (hX : ratPos.nn (A (M (castN ratR 3) a) (N (M (castN ratR 4) b)))) :
    ratPos.nn (wq a b i3) := by
  apply cancelK (castN ratR 9) i9 _ inv9 i9_nn
  rw [wq_hi_id, inv3]
  have e : A (M (M (castN ratR 6) a) ratR.one) (A (N (M (castN ratR 9) b)) (M b (M ratR.one ratR.one)))
      = M (castN ratR 2) (A (M (castN ratR 3) a) (N (M (castN ratR 4) b))) := by
    lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ (cast_nn 2) hX

/-- **Lower bracket end: wq(−1/3) ≤ 0.** -/
theorem wq_lo (a b : Q) (hY : ratPos.nn (A (M (castN ratR 3) a) (M (castN ratR 4) b))) :
    ratPos.nn (N (wq a b (N i3))) := by
  apply cancelK (castN ratR 9) i9 _ inv9 i9_nn
  rw [wq_lo_id, inv3]
  have e : A (M (M (castN ratR 6) a) ratR.one) (A (M (castN ratR 9) b) (N (M b (M ratR.one ratR.one))))
      = M (castN ratR 2) (A (M (castN ratR 3) a) (M (castN ratR 4) b)) := by
    lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ (cast_nn 2) hY

end LoDir1

#print axioms LoDir1.one_nn
#print axioms LoDir1.cast_nn
#print axioms LoDir1.inv6
#print axioms LoDir1.base_id_g
#print axioms LoDir1.base_id
#print axioms LoDir1.base_rho
#print axioms LoDir1.cone_x_id
#print axioms LoDir1.cone_y_id
#print axioms LoDir1.oct_cone
#print axioms LoDir1.inv3
#print axioms LoDir1.cancelK
#print axioms LoDir1.inv9
#print axioms LoDir1.wq_hi_id
#print axioms LoDir1.wq_lo_id
#print axioms LoDir1.wq_hi
#print axioms LoDir1.wq_lo

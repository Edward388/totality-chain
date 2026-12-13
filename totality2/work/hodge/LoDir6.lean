/-
  hodge/LoDir6.lean — HODGE goal HC-T1c-e4d (onto, lower case, the direction): every Gaussian rational u and every k
  admit a unit direction d with Re(u d) ≥ 0 and 4^k · Im(u d)² ≤ 4 |u|²:
    core        (a, b) in the cone 4|b| ≤ 3a ⇒ ∃ t ∈ [−1/3, 1/3], 4^k wq(a, b, t)² ≤ 4(a² + b²)
    oct_bound   the first octant: d = r̄·d(t) (hodge/LoDir2) with 169 (1 + t²)² Im(u d)² = wq² and (1 + t²)² ≥ 1
    lo_dir      every u, by the octant reduction (hodge/LoDir3)
  Lean 4 core plus hodge/LoDir3, hodge/LoDir5. Proofs by hand.
-/
import hodge.LoDir3
import hodge.LoDir5

namespace LoDir6
open Open.HodgeF LibRat Open.RQ P1OctBox QBle Bisect CircDir LoWedge CircIota LoDir1 LoDir2 LoDir3 BisIn LoDir4 LoDir5 LibRing DetChain

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

theorem nn_of_ble (x : Q) (h : bleQ zeroQ x = true) : ratPos.nn x := LoDir3.nn_of x h

theorem nn_neg_of_ble (x : Q) (h : bleQ zeroQ x = false) : ratPos.nn (N x) := LoDir3.nn_neg_of x h

/-- **The cone case.** -/
theorem core (a b : Q) (k : Nat) (hX : ratPos.nn (A (M (castN ratR 3) a) (N (M (castN ratR 4) b))))
    (hY : ratPos.nn (A (M (castN ratR 3) a) (M (castN ratR 4) b))) :
    ∃ t : Q, ratPos.nn (A ratR.one (N (M (castN ratR 3) t))) ∧ ratPos.nn (A ratR.one (M (castN ratR 3) t)) ∧
      Le' (M (M (pw k) (pw k)) (M (wq a b t) (wq a b t))) (M (castN ratR 4) (A (M a a) (M b b))) := by
  have whi := wq_hi a b hX
  have wlo := wq_lo a b hY
  cases h0 : tstD a b (N i3) with
  | true =>
    have z : wq a b (N i3) = ratR.zero := rat_antisymm _ (nn_of_ble _ h0) wlo
    exact ⟨N i3, lo_ok.1, lo_ok.2, zero_bound a b _ k z⟩
  | false =>
    cases h1 : tstD a b i3 with
    | false =>
      have z : wq a b i3 = ratR.zero := rat_antisymm _ whi (nn_neg_of_ble _ h1)
      exact ⟨i3, hi_ok.1, hi_ok.2, zero_bound a b _ k z⟩
    | true =>
      have br := dir_bracket a b k (N i3, i3) h0 h1
      have hw : ratPos.nn (wid (N i3, i3)) := by
        show ratPos.nn (A i3 (N (N i3)))
        have e : A i3 (N (N i3)) = M q2 i3 := by
          generalize i3 = c
          lib_ring
        rw [e]
        exact ratPos.nn_mul _ _ (ratPos.nn_add _ _ LoDir1.one_nn LoDir1.one_nn) i3_nn
      have bin := bis_in (tstD a b) k (N i3, i3) hw
      have bord := bis_ord (tstD a b) k (N i3, i3) hw
      revert br bin bord
      generalize bis (tstD a b) k (N i3, i3) = B
      intro br bin bord
      obtain ⟨lo, hi⟩ := B
      have hin1 : ratPos.nn (A lo (N (N i3))) := bin.1
      have hin2 : ratPos.nn (A i3 (N hi)) := bin.2
      have hord : ratPos.nn (A hi (N lo)) := bord
      have hwid : M (pw k) (A hi (N lo)) = A i3 (N (N i3)) := br.2.2
      refine ⟨hi, ?_, ?_, main_bound a b lo hi k br.1 br.2.1 hwid hin1 hin2 hord⟩
      · have e : A ratR.one (N (M (castN ratR 3) hi)) = M (castN ratR 3) (A i3 (N hi)) := by
          calc A ratR.one (N (M (castN ratR 3) hi)) = A (M (castN ratR 3) i3) (N (M (castN ratR 3) hi)) := by rw [inv3]
            _ = M (castN ratR 3) (A i3 (N hi)) := by generalize i3 = c; lib_ring
        rw [e]
        exact ratPos.nn_mul _ _ (cast_nn 3) hin2
      · have e : A ratR.one (M (castN ratR 3) hi) = M (castN ratR 3) (A (A hi (N lo)) (A lo (N (N i3)))) := by
          calc A ratR.one (M (castN ratR 3) hi) = A (M (castN ratR 3) i3) (M (castN ratR 3) hi) := by rw [inv3]
            _ = M (castN ratR 3) (A (A hi (N lo)) (A lo (N (N i3)))) := by generalize i3 = c; lib_ring
        rw [e]
        exact ratPos.nn_mul _ _ (cast_nn 3) (ratPos.nn_add _ _ hord hin1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The cancellation identity of oct_bound over any commutative ring. -/
theorem oct_g {R : Type} (K : CRing R) (P I w D : R) :
    K.mul (castN K 13) (K.mul (castN K 13) (K.add (K.mul (castN K 4) D) (K.neg (K.mul (K.mul P P) (K.mul I I)))))
      = K.add (K.add (K.mul (castN K 4) (K.mul (castN K 169) D)) (K.neg (K.mul (K.mul P P) (K.mul (K.mul (K.mul (castN K 13) w) I) (K.mul (K.mul (castN K 13) w) I))))) (K.mul (castN K 13) (K.mul (castN K 13) (K.add (K.mul (K.mul (K.mul P P) (K.mul I I)) (K.mul w w)) (K.neg (K.mul (K.mul (K.mul P P) (K.mul I I)) K.one))))) := by
  lib_ring

/-- **The first octant.** -/
theorem oct_bound (p q : Q) (k : Nat) (hq : ratPos.nn q) (hpq : ratPos.nn (A p (N q))) :
    ∃ d : GQ, nd d = ratR.one ∧ ratPos.nn (rho (p, q) d) ∧
      Le' (M (M (pw k) (pw k)) (M (iota (p, q) d) (iota (p, q) d))) (M (castN ratR 4) (nd (p, q))) := by
  have hc := oct_cone p q hq hpq
  obtain ⟨t, h1, h2, hb⟩ := core _ _ k hc.1 hc.2
  have od := oct_dir p q t hq hpq h1 h2
  refine ⟨gm rb (dir t), od.1, od.2.1, ?_⟩
  have ei := od.2.2
  rw [ab_norm] at hb
  revert ei hb
  generalize iota (p, q) (gm rb (dir t)) = I
  generalize wq (A (M (castN ratR 12) p) (M (castN ratR 5) q)) (A (M (castN ratR 5) p) (N (M (castN ratR 12) q))) t = W
  intro hb ei
  rw [← ei] at hb
  have hwt := le_mul (M (M (pw k) (pw k)) (M I I)) _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)) (one_le_wt2 t)
  have h := ratPos.nn_add _ _ hb (ratPos.nn_mul _ _ (cast_nn 13) (ratPos.nn_mul _ _ (cast_nn 13) hwt))
  rw [← oct_g ratR (pw k) I (wt t) (nd (p, q))] at h
  exact cancelK _ _ _ inv13 i13_nn (cancelK _ _ _ inv13 i13_nn h)

/-- **The direction for every u.** -/
theorem lo_dir (u : GQ) (k : Nat) :
    ∃ d : GQ, nd d = ratR.one ∧ ratPos.nn (rho u d) ∧
      Le' (M (M (pw k) (pw k)) (M (iota u d) (iota u d))) (M (castN ratR 4) (nd u)) := by
  obtain ⟨p, q, hq, hpq, hn, hg⟩ := oct_reduce u
  obtain ⟨d, h1, h2, h3⟩ := oct_bound p q k hq hpq
  obtain ⟨d0, n0, r0, i0⟩ := hg d
  refine ⟨d0, n0.trans h1, ?_, ?_⟩
  · rw [r0]
    exact h2
  · rw [i0, hn]
    exact h3

end LoDir6

#print axioms LoDir6.core
#print axioms LoDir6.oct_g
#print axioms LoDir6.oct_bound
#print axioms LoDir6.lo_dir

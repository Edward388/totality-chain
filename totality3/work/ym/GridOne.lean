/-
  ym/GridOne — T45, CL1-b3 (Band0, region of BandP, step 47m-15bi): one value for the sum of a weight over all grids, for every start and every step.
  w has a bounded slope and is 0 outside [−R, R].  Then the sum over a grid which covers [−R, R], times its step, is one number up to a small error.
    land    a grid which passes y has a point in [y − d, y]
    tz dz   the terms before −R and after R do not count
    all     **|p η Σ_{i < n} w(x + i p η) − η Σ_{i < p N} w(−R + i η)| ≤ (N p η) L (p η + p η)** for every start x ≤ −R and every n with x + n p η ≥ R
  With N p η of the size 2 R the error is 4 R L p η, small with η.  So the sums of one variable with different pivots and different shifts, after the variable is
  scaled, have ratios as near to 1 as wanted, and no constant is lost for each link.  The Gaussian weight and the lattice are not treated here.
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RiemGrid

namespace GridOne

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum (sN sN_ad)
open RadMom (ab)
open RiemGrid (Li pt bk Rs c0 cmp)

/-- a point of the grid before y -/
theorem land (x y d : Q) (d0 : ratO.le ratR.zero d) (hx : ratO.le x y) : ∀ n, ratO.le y (ratR.add x (ratR.mul (cN ratR n) d)) →
    ∃ k, k ≤ n ∧ ratO.le (ratR.add x (ratR.mul (cN ratR k) d)) y ∧ ratO.le y (ratR.add (ratR.add x (ratR.mul (cN ratR k) d)) d)
  | 0, h => ⟨0, Nat.le_refl 0, ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by
      show ratR.add x (ratR.mul ratR.zero d) = x
      lib_ring)) hx, ratO.le_trans _ _ _ h (of_cert ratR ratO _ _ _ d0 (by
      generalize ratR.add x (ratR.mul (cN ratR 0) d) = z
      lib_ring))⟩
  | n + 1, h => by
    cases ratO.le_total y (ratR.add x (ratR.mul (cN ratR n) d)) with
    | inl a =>
      obtain ⟨k, k1, k2, k3⟩ := land x y d d0 hx n a
      exact ⟨k, Nat.le_succ_of_le k1, k2, k3⟩
    | inr a =>
      refine ⟨n, Nat.le_succ n, a, ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ ?_)⟩
      show ratR.add x (ratR.mul (ratR.add ratR.one (cN ratR n)) d) = _
      generalize cN ratR n = c
      lib_ring

theorem s0 (f : Nat → Q) : ∀ n, (∀ i, i < n → f i = ratR.zero) → sN ratR f n = ratR.zero
  | 0, _ => rfl
  | n + 1, h => by
    show ratR.add (sN ratR f n) (f n) = ratR.zero
    rw [s0 f n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    lib_ring

section
variable (w : Q → Q) (L R : Q) (hw : Li w L) (z1 : ∀ x, ratO.le R x → w x = ratR.zero) (z2 : ∀ x, ratO.le x (ratR.neg R) → w x = ratR.zero) (η : Q) (h0 : ratO.le ratR.zero η)

include h0 in
theorem pt_mo (x : Q) (p i j : Nat) (h : i ≤ j) : ratO.le (pt η x p i) (pt η x p j) := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (PickTw.cN_mo i j h)) (ratO.mul_nonneg _ _ (c0 p) h0)) ?_
  unfold pt
  generalize ratR.mul (cN ratR p) η = d
  generalize cN ratR i = a
  generalize cN ratR j = b
  lib_ring

include h0 z1 in
/-- after R -/
theorem tz (x : Q) (p n m : Nat) (h : ratO.le R (pt η x p n)) : Rs w η x p (n + m) = Rs w η x p n := by
  have e : sN ratR (fun i => w (pt η x p (n + i))) m = ratR.zero := s0 _ m (fun i _ => z1 _ (ratO.le_trans _ _ _ h (pt_mo η h0 x p n (n + i) (Nat.le_add_right n i))))
  unfold Rs
  rw [sN_ad, e]
  generalize sN ratR (fun i => w (pt η x p i)) n = s
  generalize ratR.mul (cN ratR p) η = d
  lib_ring

include h0 z1 in
/-- two numbers of terms -/
theorem tw (x : Q) (p n m : Nat) (h : ratO.le R (pt η x p n)) (h' : ratO.le R (pt η x p m)) : Rs w η x p n = Rs w η x p m := by
  cases Nat.le_total n m with
  | inl a =>
    obtain ⟨i, hi⟩ := BoxModes.exi n m a
    rw [← hi]
    exact (tz w R z1 η h0 x p n i h).symm
  | inr a =>
    obtain ⟨i, hi⟩ := BoxModes.exi m n a
    rw [← hi]
    exact tz w R z1 η h0 x p m i h'

theorem pt_ad (x : Q) (p k i : Nat) : pt η x p (k + i) = pt η (pt η x p k) p i := by
  unfold pt
  rw [SU2Char.cN_add]
  generalize ratR.mul (cN ratR p) η = d
  generalize cN ratR i = a
  generalize cN ratR k = b
  lib_ring

include h0 z2 in
/-- before −R -/
theorem dz (x : Q) (p k m : Nat) (h : ratO.le (pt η x p k) (ratR.neg R)) : Rs w η x p (k + m) = Rs w η (pt η x p k) p m := by
  have e : sN ratR (fun i => w (pt η x p i)) k = ratR.zero := s0 _ k (fun i hi => z2 _ (ratO.le_trans _ _ _ (pt_mo η h0 x p i k (Nat.le_of_lt hi)) h))
  have e' : sN ratR (fun i => w (pt η x p (k + i))) m = sN ratR (fun i => w (pt η (pt η x p k) p i)) m := GridCon.sN_cg _ _ (fun i => congrArg w (pt_ad η x p k i)) m
  unfold Rs
  rw [sN_ad, e, e']
  generalize sN ratR (fun i => w (pt η (pt η x p k) p i)) m = s
  generalize ratR.mul (cN ratR p) η = d
  lib_ring

include hw z1 z2 h0 in
/-- **one value for all grids** -/
theorem all (R0 : ratO.le ratR.zero R) (x : Q) (p n N : Nat) (hx : ratO.le x (ratR.neg R)) (hn : ratO.le R (pt η x p n))
    (hN : ratO.le (ratR.add (ratR.add R R) (ratR.mul (cN ratR p) η)) (ratR.mul (cN ratR N) (ratR.mul (cN ratR p) η))) :
    ab ratR ratO (ratR.add (Rs w η x p n) (ratR.neg (Rs w η (ratR.neg R) 1 (p * N))))
      (ratR.mul (ratR.mul (cN ratR N) (ratR.mul (cN ratR p) η)) (ratR.mul L (ratR.add (ratR.mul (cN ratR p) η) (ratR.mul (cN ratR p) η)))) := by
  have d0 : ratO.le ratR.zero (ratR.mul (cN ratR p) η) := ratO.mul_nonneg _ _ (c0 p) h0
  have ho : ratO.le (ratR.neg R) R := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ R0 R0) (by lib_ring)
  obtain ⟨k, k1, k2, k3⟩ := land x (ratR.neg R) _ d0 hx n (ratO.le_trans _ _ _ ho hn)
  obtain ⟨m, hm⟩ := BoxModes.exi k n k1
  rw [← hm] at hn
  rw [← hm, dz w R z2 η h0 x p k m k2]
  rw [pt_ad] at hn
  have k2' : ratO.le (pt η x p k) (ratR.neg R) := k2
  have k3' : ratO.le (ratR.neg R) (ratR.add (pt η x p k) (ratR.mul (cN ratR p) η)) := k3
  generalize pt η x p k = x' at hn k2' k3' ⊢
  have c : ratO.le R (pt η x' p N) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hN) (to_sub ratR ratO _ _ k3')) ?_
    unfold pt
    generalize ratR.mul (cN ratR p) η = d
    generalize ratR.mul (cN ratR N) d = t
    lib_ring
  rw [tw w R z1 η h0 x' p m N hn c]
  have hs : ab ratR ratO (ratR.add x' (ratR.neg (ratR.neg R))) (ratR.mul (cN ratR p) η) := by
    generalize ratR.mul (cN ratR p) η = d at d0 k3' ⊢
    refine ⟨?_, ?_⟩
    · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k2') d0) ?_
      lib_ring
    · refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ k3') ?_
      lib_ring
  have t := cmp w L hw η h0 x' (ratR.neg R) _ hs p 1 N
  have b : bk η p 1 = ratR.mul (cN ratR p) η := by
    unfold bk
    rw [SU2CharExp.cN_one]
    generalize cN ratR p = a
    lib_ring
  rw [b, Nat.one_mul] at t
  exact t
end

end GridOne
#print axioms GridOne.land
#print axioms GridOne.s0
#print axioms GridOne.pt_mo
#print axioms GridOne.tz
#print axioms GridOne.tw
#print axioms GridOne.pt_ad
#print axioms GridOne.dz
#print axioms GridOne.all

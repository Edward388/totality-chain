/-
  bsd/JacPair.lean — T39 goal BB-1f-2a (the inner sum of Jacobsthal's second moment): for p = 2m + 3 prime and
  A, B in F_p,
      sum_n (((n + A)(n + B))/p) = -1 + p [A = B]                                                     (pair2)
  from lib/QuadSum: (n + A)(n + B) = n^2 + (A + B) n + A B has reduced discriminant ((A + B) h)^2 - A B = ((A - B) h)^2
  (h = 1/2), which vanishes exactly when A = B (quad_sum_deg) and is nonzero otherwise (quad_sum).
    half_ne, disc_eq, pair2
  Lean 4 core plus lib/QuadSum. Proofs by hand.
-/
import lib.QuadSum

namespace JacPair
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibQuadSum

theorem half_ne (m : Nat) (h : ZN (k m))
    (hh : (znR (k m)).mul ((znR (k m)).add (znR (k m)).one (znR (k m)).one) h = (znR (k m)).one) :
    h ≠ (znR (k m)).zero := by
  intro e
  rw [e] at hh
  have : (znR (k m)).one = (znR (k m)).zero := by rw [← hh]; lib_ring
  exact LibLeg.neg_one_ne m (by rw [this]; lib_ring)

theorem disc_eq (m : Nat) (A B h : ZN (k m))
    (hh : (znR (k m)).mul ((znR (k m)).add (znR (k m)).one (znR (k m)).one) h = (znR (k m)).one) :
    sub (znR (k m)) ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).add A B) h) ((znR (k m)).mul ((znR (k m)).add A B) h))
        ((znR (k m)).mul A B)
      = (znR (k m)).mul ((znR (k m)).mul (sub (znR (k m)) A B) h) ((znR (k m)).mul (sub (znR (k m)) A B) h) := by
  have e : sub (znR (k m)) ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).add A B) h)
        ((znR (k m)).mul ((znR (k m)).add A B) h)) ((znR (k m)).mul A B)
      = (znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul (sub (znR (k m)) A B) h) ((znR (k m)).mul (sub (znR (k m)) A B) h))
          ((znR (k m)).mul ((znR (k m)).mul A B) (sub (znR (k m))
            ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).add (znR (k m)).one (znR (k m)).one) h)
              ((znR (k m)).mul ((znR (k m)).add (znR (k m)).one (znR (k m)).one) h)) (znR (k m)).one)) := by
    unfold sub
    lib_ring
  rw [hh] at e
  rw [e]
  unfold sub
  lib_ring

/-- **The inner sum: sum_n (((n + A)(n + B))/p) = -1 + p [A = B].** -/
theorem pair2 (m : Nat) (hp : Prime1 (k m)) (A B : ZN (k m)) :
    sum ZK (fun n => leg m ((znR (k m)).mul ((znR (k m)).add n A) ((znR (k m)).add n B))) (allZN m)
      = ZK.add (-1) (ZK.mul (Int.ofNat (k m + 1)) (indK ZK (decide (A = B)))) := by
  obtain ⟨h, hh⟩ := zp_inv (k m) hp ((znR (k m)).add (znR (k m)).one (znR (k m)).one) (two_ne m)
  rw [sum_ext ZK _ _ (fun n => congrArg (leg m)
    (show (znR (k m)).mul ((znR (k m)).add n A) ((znR (k m)).add n B)
      = (znR (k m)).add ((znR (k m)).add ((znR (k m)).mul n n) ((znR (k m)).mul ((znR (k m)).add A B) n))
          ((znR (k m)).mul A B) by lib_ring))]
  by_cases hAB : A = B
  · rw [decide_eq_true hAB]
    have hΔ : sub (znR (k m)) ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).add A B) h)
        ((znR (k m)).mul ((znR (k m)).add A B) h)) ((znR (k m)).mul A B) = (znR (k m)).zero := by
      rw [disc_eq m A B h hh, hAB]
      unfold sub
      lib_ring
    rw [quad_sum_deg m hp _ _ h hh hΔ]
    show Int.ofNat (k m) = -1 + (Int.ofNat (k m) + 1) * 1
    generalize Int.ofNat (k m) = z
    lib_int
  · rw [decide_eq_false hAB]
    have hΔ : sub (znR (k m)) ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).add A B) h)
        ((znR (k m)).mul ((znR (k m)).add A B) h)) ((znR (k m)).mul A B) ≠ (znR (k m)).zero := by
      rw [disc_eq m A B h hh]
      intro e
      have hs : sub (znR (k m)) A B ≠ (znR (k m)).zero := by
        intro es
        apply hAB
        have t : A = (znR (k m)).add (sub (znR (k m)) A B) B := by unfold sub; lib_ring
        rw [t, es]
        lib_ring
      cases zp_noZD (k m) hp _ _ e with
      | inl e1 | inr e1 =>
        cases zp_noZD (k m) hp _ _ e1 with
        | inl e2 => exact hs e2
        | inr e2 => exact half_ne m h hh e2
    rw [quad_sum m hp _ _ h hh hΔ]
    show (-1 : Int) = -1 + Int.ofNat (k m + 1) * 0
    generalize Int.ofNat (k m + 1) = z
    lib_int

end JacPair

#print axioms JacPair.half_ne
#print axioms JacPair.disc_eq
#print axioms JacPair.pair2

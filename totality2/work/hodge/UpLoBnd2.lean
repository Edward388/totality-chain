/-
  hodge/UpLoBnd2.lean — HODGE goal HC-T1c-f2c (xv) (upper/lower pairs, bounds from the wedge, part 2): from
  mu = 1 - m <= 3f and |2 s2 (m a - c)|, |2 s2 (m b - d)| <= 9f (hodge/UpLoBnd) the four quantities of
  hodge/UpLoClose are at most D = 300 f:
    |a - c|, |b - d|, r = 1 - (|a| + |b|), mu.
  Two cases (no decidable equality, rat_total): 2m >= 1, where 16 s2 >= 8 m^2 >= 2 lets one divide by 2 s2
  (hodge/UpLoAbs.bnd_div8), a - c = (m a - c) + mu a and m r <= |m a - c| + |m b - d|; or 2m <= 1, where
  3f >= mu >= 1/2 makes D >= 50 larger than every quantity.
    one_bnd      |x| + |y| <= 1 gives Bnd 1 x
    bnd_all      the statement
  Lean 4 core plus hodge/UpLoBnd. Proofs by hand.
-/
import hodge.UpLoBnd

namespace UpLoBnd2
open Open.HodgeF LibRat Open.RQ LibRing PpLip LoClamp UpLoAbs UpLoW QAbs UpLoBnd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "k2" => A ratR.one ratR.one
local notation "k3" => A (A ratR.one ratR.one) ratR.one
local notation "E8" => A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))
local notation "K100" => M (A (A k2 k3) (A k2 k3)) (A (A k2 k3) (A k2 k3))

theorem k3_nn : ratPos.nn k3 := ratPos.nn_add _ _ two_nn ex_one_nn

theorem k5_nn : ratPos.nn (A k2 k3) := ratPos.nn_add _ _ two_nn k3_nn

theorem k9_nn : ratPos.nn (A (A k3 k3) k3) := ratPos.nn_add _ _ (ratPos.nn_add _ _ k3_nn k3_nn) k3_nn

theorem k100_nn : ratPos.nn K100 :=
  ratPos.nn_mul _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ two_nn k3_nn) (ratPos.nn_add _ _ two_nn k3_nn))
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ two_nn k3_nn) (ratPos.nn_add _ _ two_nn k3_nn))

/-- **|x| + |y| <= 1 gives -1 <= x <= 1.** -/
theorem one_bnd (x y : Q) (h : ratPos.nn (A ratR.one (N (A (absQ x) (absQ y))))) : Bnd ratR.one x :=
  ⟨nn_eq (by lib_ring : A ratR.one (N x) = A (A (A ratR.one (N (A (absQ x) (absQ y)))) (A (absQ x) (N x))) (absQ y))
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ h (abs_ge x).1) (abs_nn y)),
   nn_eq (by lib_ring : A ratR.one x = A (A (A ratR.one (N (A (absQ x) (absQ y)))) (A (absQ x) x)) (absQ y))
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ h (abs_ge x).2) (abs_nn y))⟩

/-- A bound D' <= D = 300 f, given D - D' as a nonnegative combination. -/
theorem to_D (D' x f : Q) (h : Bnd D' x) (hD : ratPos.nn (A (M (M k3 K100) f) (N D'))) : Bnd (M (M k3 K100) f) x :=
  bnd_mono _ _ _ h hD

/-- |c| <= |m a| + |m a - c|. -/
theorem tri_c (m a c : Q) : ratPos.nn (A (A (absQ (M m a)) (absQ (A (M m a) (N c)))) (N (absQ c))) := by
  have b := bnd_add _ _ _ _ (bnd_abs (M m a)) (bnd_neg _ _ _ rfl (bnd_abs (A (M m a) (N c))))
  have e : A (M m a) (N (A (M m a) (N c))) = c := by lib_ring
  rw [e] at b
  exact abs_of_bnd _ _ b

/-- **All four quantities are at most 300 f.** -/
theorem bnd_all (a b c d m f : Q) (hf : ratPos.nn f) (hq : ratPos.nn (A ratR.one (N (A (absQ a) (absQ b)))))
    (hm : m = A (absQ c) (absQ d)) (hm1 : ratPos.nn (A ratR.one (N m)))
    (hmu : Bnd (M k3 f) (A ratR.one (N m)))
    (hu : Bnd (M (A (A k3 k3) k3) f) (M (A (s2 c d) (s2 c d)) (A (M m a) (N c))))
    (hv : Bnd (M (A (A k3 k3) k3) f) (M (A (s2 c d) (s2 c d)) (A (M m b) (N d)))) :
    Bnd (M (M k3 K100) f) (A a (N c)) ∧ Bnd (M (M k3 K100) f) (A b (N d)) ∧
      Bnd (M (M k3 K100) f) (A ratR.one (N (A (absQ a) (absQ b)))) ∧ Bnd (M (M k3 K100) f) (A ratR.one (N m)) := by
  have hm0 : ratPos.nn m := by rw [hm]; exact ratPos.nn_add _ _ (abs_nn c) (abs_nn d)
  have ha1 := one_bnd a b hq
  have hb1 := one_bnd b a (nn_eq (by lib_ring : A ratR.one (N (A (absQ b) (absQ a))) = A ratR.one (N (A (absQ a) (absQ b)))) hq)
  have hcd : ratPos.nn (A ratR.one (N (A (absQ c) (absQ d)))) := by rw [← hm]; exact hm1
  have hc1 := one_bnd c d hcd
  have hd1 := one_bnd d c (nn_eq (by lib_ring : A ratR.one (N (A (absQ d) (absQ c))) = A ratR.one (N (A (absQ c) (absQ d)))) hcd)
  have h3f : ratPos.nn (M k3 f) := ratPos.nn_mul _ _ k3_nn hf
  have hD : ratPos.nn (M (M k3 K100) f) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ k3_nn k100_nn) hf
  have hr0 := hq
  cases rat_total (A (A m m) (N ratR.one)) with
  | inl h2m =>
    -- 2m >= 1: divide by 2 s2
    have hs : ratPos.nn (A (M E8 (A (s2 c d) (s2 c d))) (N ratR.one)) := by
      have ec : M c c = M (absQ c) (absQ c) := (abs_sq c).symm
      have ed : M d d = M (absQ d) (absQ d) := (abs_sq d).symm
      have e : A (M E8 (A (s2 c d) (s2 c d))) (N ratR.one)
          = A (M E8 (M (A (absQ c) (N (absQ d))) (A (absQ c) (N (absQ d)))))
            (A (M k2 (M (A (A m m) (N ratR.one)) (A (A m m) ratR.one))) ratR.one) := by
        unfold s2
        rw [ec, ed, hm]
        lib_ring
      rw [e]
      have h8 : ratPos.nn E8 := ratPos.nn_add _ _ (ratPos.nn_add _ _ two_nn two_nn) (ratPos.nn_add _ _ two_nn two_nn)
      exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ h8 (ratPos.nn_sq _))
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ two_nn (ratPos.nn_mul _ _ h2m
          (ratPos.nn_add _ _ (ratPos.nn_add _ _ hm0 hm0) ex_one_nn))) ex_one_nn)
    have hu8 := bnd_div8 _ _ _ hs hu
    have hv8 := bnd_div8 _ _ _ hs hv
    -- a - c = (m a - c) + mu a
    have hac := bnd_add _ _ _ _ hu8 (bnd_mul _ _ _ _ hmu ha1)
    have hbd := bnd_add _ _ _ _ hv8 (bnd_mul _ _ _ _ hmu hb1)
    have eac : A (A (M m a) (N c)) (M (A ratR.one (N m)) a) = A a (N c) := by lib_ring
    have ebd : A (A (M m b) (N d)) (M (A ratR.one (N m)) b) = A b (N d) := by lib_ring
    rw [eac] at hac
    rw [ebd] at hbd
    have hgap1 : ratPos.nn (A (M (M k3 K100) f) (N (A (M E8 (M (A (A k3 k3) k3) f)) (M (M k3 f) ratR.one)))) :=
      nn_eq (by lib_ring : A (M (M k3 K100) f) (N (A (M E8 (M (A (A k3 k3) k3) f)) (M (M k3 f) ratR.one)))
        = M (M (A (A k3 k3) k3) (M (A k2 k3) (A k2 k3))) f)
        (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ k9_nn (ratPos.nn_mul _ _ k5_nn k5_nn)) hf)
    -- r <= 2 (|u| + |v|) <= 288 f
    have hU := abs_of_bnd _ _ hu8
    have hV := abs_of_bnd _ _ hv8
    have tc := tri_c m a c
    have td := tri_c m b d
    rw [LoPoint.abs_mul m a hm0] at tc
    rw [LoPoint.abs_mul m b hm0] at td
    have hrup : ratPos.nn (A (M (M k3 K100) f) (N (A ratR.one (N (A (absQ a) (absQ b)))))) := by
      generalize absQ (A (M m a) (N c)) = pu at hU tc
      generalize absQ (A (M m b) (N d)) = pv at hV td
      generalize hr : A ratR.one (N (A (absQ a) (absQ b))) = r at hr0 ⊢
      have e : A (M (M k3 K100) f) (N r)
          = A (A (A (A (A (M r (A (A m m) (N ratR.one))) (M k2 (A (A (M m (absQ a)) pu) (N (absQ c)))))
              (M k2 (A (A (M m (absQ b)) pv) (N (absQ d)))))
              (M k2 (A (M E8 (M (A (A k3 k3) k3) f)) (N pu))))
              (M k2 (A (M E8 (M (A (A k3 k3) k3) f)) (N pv))))
            (M (M k2 (M (A k3 k3) f)) ratR.one) := by
        rw [← hr, hm]
        lib_ring
      rw [e]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
        (ratPos.nn_mul _ _ hr0 h2m) (ratPos.nn_mul _ _ two_nn tc)) (ratPos.nn_mul _ _ two_nn td))
        (ratPos.nn_mul _ _ two_nn hU)) (ratPos.nn_mul _ _ two_nn hV))
        (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ two_nn (ratPos.nn_mul _ _ (ratPos.nn_add _ _ k3_nn k3_nn) hf)) ex_one_nn)
    refine ⟨to_D _ _ f hac hgap1, to_D _ _ f hbd hgap1, ⟨hrup, ratPos.nn_add _ _ hD hr0⟩, ?_⟩
    exact to_D _ _ f hmu (nn_eq (by lib_ring : A (M (M k3 K100) f) (N (M k3 f))
        = M (M k3 (M (A (A k3 k3) k3) (A (A (A k2 k3) (A k2 k3)) ratR.one))) f)
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ k3_nn (ratPos.nn_mul _ _ k9_nn
        (ratPos.nn_add _ _ (ratPos.nn_add _ _ k5_nn k5_nn) ex_one_nn))) hf))
  | inr h2m =>
    -- 2m <= 1: then 1/2 <= mu <= 3f and D = 300 f >= 50
    have hbig : ∀ (X : Q), ratPos.nn (A (A k2 k2) (N X)) → ratPos.nn (A (M (M k3 K100) f) (N X)) := by
      intro X hX
      have e : A (M (M k3 K100) f) (N X)
          = A (A (A (M K100 (A (M k3 f) (N (A ratR.one (N m)))))
              (M (M (A k2 k3) (A (A k2 k3) (A k2 k3))) (N (A (A m m) (N ratR.one)))))
            (A (A k2 k2) (N X))) (A (M (A k2 k3) (A (A k3 k3) k3)) ratR.one) := by lib_ring
      rw [e]
      exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ k100_nn hmu.1)
        (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ k5_nn (ratPos.nn_add _ _ k5_nn k5_nn)) h2m)) hX)
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ k5_nn k9_nn) ex_one_nn)
    have bnd2 : ∀ x y : Q, Bnd ratR.one x → Bnd ratR.one y → Bnd (M (M k3 K100) f) (A x (N y)) := by
      intro x y hx hy
      exact ⟨hbig _ (nn_eq (by lib_ring : A (A k2 k2) (N (A x (N y))) = A (A (A ratR.one (N x)) (A ratR.one y)) k2)
          (ratPos.nn_add _ _ (ratPos.nn_add _ _ hx.1 hy.2) two_nn)),
        nn_eq (by lib_ring : A (M (M k3 K100) f) (A x (N y)) = A (M (M k3 K100) f) (N (A y (N x))))
          (hbig _ (nn_eq (by lib_ring : A (A k2 k2) (N (A y (N x))) = A (A (A ratR.one (N y)) (A ratR.one x)) k2)
            (ratPos.nn_add _ _ (ratPos.nn_add _ _ hy.1 hx.2) two_nn)))⟩
    have small : ∀ x : Q, ratPos.nn x → ratPos.nn (A ratR.one (N x)) → Bnd (M (M k3 K100) f) x := by
      intro x h0 h1
      exact ⟨hbig _ (nn_eq (by lib_ring : A (A k2 k2) (N x) = A (A ratR.one (N x)) k3) (ratPos.nn_add _ _ h1 k3_nn)),
        ratPos.nn_add _ _ hD h0⟩
    have ha_le : ratPos.nn (A ratR.one (N (A ratR.one (N (A (absQ a) (absQ b)))))) :=
      nn_eq (by lib_ring : A ratR.one (N (A ratR.one (N (A (absQ a) (absQ b))))) = A (absQ a) (absQ b))
        (ratPos.nn_add _ _ (abs_nn a) (abs_nn b))
    have hm_le : ratPos.nn (A ratR.one (N (A ratR.one (N m)))) := nn_eq (by lib_ring : A ratR.one (N (A ratR.one (N m))) = m) hm0
    exact ⟨bnd2 a c ha1 hc1, bnd2 b d hb1 hd1, small _ hr0 ha_le, small _ hm1 hm_le⟩

end UpLoBnd2

#print axioms UpLoBnd2.k3_nn
#print axioms UpLoBnd2.k5_nn
#print axioms UpLoBnd2.k9_nn
#print axioms UpLoBnd2.k100_nn
#print axioms UpLoBnd2.one_bnd
#print axioms UpLoBnd2.to_D
#print axioms UpLoBnd2.tri_c
#print axioms UpLoBnd2.bnd_all

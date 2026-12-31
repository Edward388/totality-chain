/-
  bsd/ApMod8.lean — BSD goal BB-1i-3 (the trace of y^2 = x^3 - x modulo 8): for a prime p = 2m + 3 with p = 1 mod 4
  (m + 1 = 2j),
      a_p(E32) = p + 1 + 8 q   for some integer q                                           (ap_mod8)
  i.e. 8 divides #E32(F_p) = p + 1 - a_p. With f(x) = x^3 - x and h(x) = [f(x) is a non-residue],
  leg f(x) = 1 - 2 h(x) - [f(x) = 0] (leg_pt), f vanishes exactly at 0, 1, -1 (z_pt), h is invariant under x -> -x
  ((-1/p) = 1) and x -> 1/x (f(1/x) = -f(x)/x^4, f_iv), and h vanishes where x^2 = 1 (f = 0) and where x^2 = -1
  (then -f(x) = 2x = (1 + x)^2 is a square, f_sqm). bsd/KleinCount.four_sum gives sum h = 4 G, so
  sum_x leg f(x) = p - 3 - 8 G and a_p = -sum_x leg f(x) (bsd/ApHasse32.ap_leg). With bsd/JacTwoSq.two_sq_ap
  (a_p^2 + b^2 = 4p) this fixes a_p = 2a with a + b = 1 mod 4.
    leg_m1, fcm_eq, leg_pt, z_pt, sum_one, f_iv, h_neg, h_inv, h_zero, h_sq, leg_total, ap_mod8
  Lean 4 core plus bsd/KleinCount, bsd/ApHasse32, bsd/CMLegSum, lib/Wilson, lib/Jacobsthal. Proofs by hand.
-/
import bsd.KleinCount
import bsd.ApHasse32
import lib.Wilson
import lib.Jacobsthal

namespace ApMod8
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibSqrt LibBoolNat LibLeg PairSum KleinCount CMLegSum

/-- (-1/p) = 1 for p = 1 mod 4. -/
theorem leg_m1 (m : Nat) (j : Nat) (hm : m + 1 = 2 * j) :
    leg m ((znR (k m)).neg (znR (k m)).one) = 1 :=
  leg_one m (neg_one_ne_zero m) (by rw [hm]; exact LibWilson.pw_neg_one_even (znR (k m)) j)

theorem fcm_eq (m : Nat) (x : ZN (k m)) : fcm m x = (znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul x x) x) ((znR (k m)).neg x) := by
  unfold fcm
  show (znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).mul (znR (k m)).one x) x) x) ((znR (k m)).neg x) = _
  lib_ring

/-- The non-residue indicator. -/
def hN (m : Nat) (x : ZN (k m)) : Int := if leg m (fcm m x) = -1 then 1 else 0

/-- The zero indicator. -/
def zI (m : Nat) (x : ZN (k m)) : Int := if fcm m x = (znR (k m)).zero then 1 else 0

/-- **leg a = 1 - 2 [leg a = -1] - [a = 0].** -/
theorem leg_pt (m : Nat) (a : ZN (k m)) :
    leg m a = 1 - 2 * (if leg m a = -1 then (1 : Int) else 0) - (if a = (znR (k m)).zero then (1 : Int) else 0) := by
  by_cases h0 : a = (znR (k m)).zero
  · have l0 : leg m a = 0 := by unfold leg; exact ite_t h0 _ _
    rw [l0, ite_t h0 (1 : Int) 0, ite_f (fun e : (0 : Int) = -1 => Int.noConfusion e)]
    rfl
  · by_cases h1 : pw (znR (k m)) a (m + 1) = (znR (k m)).one
    · have l1 : leg m a = 1 := leg_one m h0 h1
      rw [l1, ite_f h0 (1 : Int) 0, ite_f (fun e : (1 : Int) = -1 => Int.noConfusion e)]
      rfl
    · have l2 : leg m a = -1 := by unfold leg; rw [ite_f h0, ite_f h1]
      rw [l2, ite_f h0 (1 : Int) 0, ite_t (rfl : (-1 : Int) = -1)]
      rfl

theorem ind_t {α : Type} [DecidableEq α] {x c : α} (h : x = c) : indK ZK (decide (x = c)) = 1 := by
  rw [decide_eq_true h]; rfl

theorem ind_f {α : Type} [DecidableEq α] {x c : α} (h : ¬ x = c) : indK ZK (decide (x = c)) = 0 := by
  rw [decide_eq_false h]; rfl

/-- **f vanishes exactly at 0, 1, -1.** -/
theorem z_pt (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) :
    zI m x = ZK.add (ZK.add (indK ZK (decide (x = (znR (k m)).zero))) (indK ZK (decide (x = (znR (k m)).one))))
      (indK ZK (decide (x = (znR (k m)).neg (znR (k m)).one))) := by
  have fac : fcm m x = (znR (k m)).mul x ((znR (k m)).mul ((znR (k m)).add x ((znR (k m)).neg (znR (k m)).one)) ((znR (k m)).add x (znR (k m)).one)) := by
    rw [fcm_eq]; lib_ring
  have d01 : ¬ ((znR (k m)).zero = (znR (k m)).one) := fun e => one_ne m e.symm
  have d0m : ¬ ((znR (k m)).zero = (znR (k m)).neg (znR (k m)).one) := fun e => neg_one_ne_zero m e.symm
  have d1m : ¬ ((znR (k m)).one = (znR (k m)).neg (znR (k m)).one) := fun e => neg_one_ne m e.symm
  unfold zI
  by_cases h0 : x = (znR (k m)).zero
  · have fz : fcm m x = (znR (k m)).zero := by rw [fac, h0]; lib_ring
    rw [ite_t fz, ind_t h0, ind_f (by rw [h0]; exact d01), ind_f (by rw [h0]; exact d0m)]
    rfl
  · by_cases h1 : x = (znR (k m)).one
    · have fz : fcm m x = (znR (k m)).zero := by rw [fac, h1]; lib_ring
      rw [ite_t fz, ind_f h0, ind_t h1, ind_f (by rw [h1]; exact d1m)]
      rfl
    · by_cases h2 : x = (znR (k m)).neg (znR (k m)).one
      · have fz : fcm m x = (znR (k m)).zero := by rw [fac, h2]; lib_ring
        rw [ite_t fz, ind_f h0, ind_f h1, ind_t h2]
        rfl
      · have fn : ¬ fcm m x = (znR (k m)).zero := by
          intro e
          rw [fac] at e
          cases zp_noZD (k m) hp _ _ e with
          | inl h => exact h0 h
          | inr h =>
            cases zp_noZD (k m) hp _ _ h with
            | inl h' => exact h1 (by
                have : x = (znR (k m)).add ((znR (k m)).add x ((znR (k m)).neg (znR (k m)).one)) (znR (k m)).one := by lib_ring
                rw [this, h']; lib_ring)
            | inr h' => exact h2 (by
                have : x = (znR (k m)).add ((znR (k m)).add x (znR (k m)).one) ((znR (k m)).neg (znR (k m)).one) := by lib_ring
                rw [this, h']; lib_ring)
        rw [ite_f fn, ind_f h0, ind_f h1, ind_f h2]
        rfl

theorem sum_one_l {A : Type} : ∀ l : List A, sum ZK (fun _ => (1 : Int)) l = Int.ofNat l.length
  | [] => rfl
  | _ :: l => by
    show ZK.add 1 (sum ZK (fun _ => (1 : Int)) l) = Int.ofNat (l.length + 1)
    rw [sum_one_l l]
    show (1 : Int) + Int.ofNat l.length = Int.ofNat l.length + 1
    lib_int

/-- **f(1/x) = -f(x) (1/x)^4.** -/
theorem f_iv (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) :
    fcm m (iv m x) = (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul (fcm m x)
      ((znR (k m)).mul ((znR (k m)).mul (iv m x) (iv m x)) ((znR (k m)).mul (iv m x) (iv m x)))) := by
  have hi := iv_mul m hp x hx
  rw [fcm_eq, fcm_eq]
  generalize iv m x = y at hi ⊢
  have e : (znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul y y) y) ((znR (k m)).neg y)
      = (znR (k m)).add ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul ((znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul x x) x) ((znR (k m)).neg x))
          ((znR (k m)).mul ((znR (k m)).mul y y) ((znR (k m)).mul y y))))
        ((znR (k m)).mul ((znR (k m)).add ((znR (k m)).mul x y) ((znR (k m)).neg (znR (k m)).one))
          ((znR (k m)).add ((znR (k m)).mul y ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul x y) ((znR (k m)).mul x y)) ((znR (k m)).mul x y)) (znR (k m)).one))
            ((znR (k m)).neg ((znR (k m)).mul ((znR (k m)).mul y y) y)))) := by lib_ring
  rw [e, hi]
  lib_ring

theorem h_neg (m : Nat) (hp : Prime1 (k m)) (j : Nat) (hm : m + 1 = 2 * j) (x : ZN (k m)) :
    hN m ((znR (k m)).neg x) = hN m x := by
  have e : leg m (fcm m ((znR (k m)).neg x)) = leg m (fcm m x) := by
    rw [fcm_neg, leg_mul m hp, leg_m1 m j hm]
    show 1 * leg m (fcm m x) = leg m (fcm m x)
    generalize leg m (fcm m x) = l
    lib_int
  unfold hN
  rw [e]

theorem h_inv (m : Nat) (hp : Prime1 (k m)) (j : Nat) (hm : m + 1 = 2 * j) (x : ZN (k m)) :
    hN m (iv m x) = hN m x := by
  by_cases hx : x = (znR (k m)).zero
  · rw [hx, iv_zero]
  · have hy := iv_ne m hp x hx
    have hyy : (znR (k m)).mul (iv m x) (iv m x) ≠ (znR (k m)).zero := fun e => by
      cases zp_noZD (k m) hp _ _ e with
      | inl h => exact hy h
      | inr h => exact hy h
    have e : leg m (fcm m (iv m x)) = leg m (fcm m x) := by
      rw [f_iv m hp x hx, leg_mul m hp, leg_mul m hp, leg_m1 m j hm, leg_sq m hp _ hyy]
      show 1 * (leg m (fcm m x) * 1) = leg m (fcm m x)
      generalize leg m (fcm m x) = l
      lib_int
    unfold hN
    rw [e]

theorem h_zero (m : Nat) : hN m (znR (k m)).zero = 0 := by
  have fz : fcm m (znR (k m)).zero = (znR (k m)).zero := by rw [fcm_eq]; lib_ring
  unfold hN
  rw [fz, leg_zero m]
  exact ite_f (fun e : (0 : Int) = -1 => Int.noConfusion e) _ _

theorem h_sq (m : Nat) (hp : Prime1 (k m)) (j : Nat) (hm : m + 1 = 2 * j) (x : ZN (k m))
    (hx : (znR (k m)).mul x x = (znR (k m)).one ∨ (znR (k m)).mul x x = (znR (k m)).neg (znR (k m)).one) : hN m x = 0 := by
  unfold hN
  cases hx with
  | inl h1 =>
    have fz : fcm m x = (znR (k m)).zero := by
      have e : fcm m x = (znR (k m)).mul x ((znR (k m)).add ((znR (k m)).mul x x) ((znR (k m)).neg (znR (k m)).one)) := by rw [fcm_eq]; lib_ring
      rw [e, h1]; lib_ring
    rw [fz, leg_zero m]
    exact ite_f (fun e : (0 : Int) = -1 => Int.noConfusion e) _ _
  | inr h2 =>
    have fe : fcm m x = (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul ((znR (k m)).add (znR (k m)).one x) ((znR (k m)).add (znR (k m)).one x)) := by
      have e : fcm m x = (znR (k m)).add ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul ((znR (k m)).add (znR (k m)).one x) ((znR (k m)).add (znR (k m)).one x)))
          ((znR (k m)).mul ((znR (k m)).add ((znR (k m)).mul x x) (znR (k m)).one) ((znR (k m)).add x (znR (k m)).one)) := by rw [fcm_eq]; lib_ring
      rw [e, h2]; lib_ring
    have hb : (znR (k m)).add (znR (k m)).one x ≠ (znR (k m)).zero := fun e => by
      have hx1 : x = (znR (k m)).neg (znR (k m)).one := by
        have : x = (znR (k m)).add ((znR (k m)).add (znR (k m)).one x) ((znR (k m)).neg (znR (k m)).one) := by lib_ring
        rw [this, e]; lib_ring
      rw [hx1] at h2
      exact neg_one_ne m (by rw [← h2]; lib_ring)
    rw [fe, leg_mul m hp, leg_m1 m j hm, leg_sq m hp _ hb]
    exact ite_f (fun e : (1 : Int) * 1 = -1 => Int.noConfusion e) _ _

/-- **sum_x leg f(x) = p - 2 sum h - 3.** -/
theorem leg_total (m : Nat) (hp : Prime1 (k m)) :
    sum ZK (fun x => leg m (fcm m x)) (allZN m)
      = ZK.add (ZK.add (Int.ofNat (k m + 1)) (ZK.mul (-2) (sum ZK (hN m) (allZN m)))) (-3) := by
  have pt : ∀ x, leg m (fcm m x) = ZK.add (ZK.add (ZK.add (ZK.add 1 (ZK.mul (-2) (hN m x)))
      (ZK.mul (-1) (indK ZK (decide (x = (znR (k m)).zero))))) (ZK.mul (-1) (indK ZK (decide (x = (znR (k m)).one)))))
      (ZK.mul (-1) (indK ZK (decide (x = (znR (k m)).neg (znR (k m)).one)))) := by
    intro x
    have l := leg_pt m (fcm m x)
    have z := z_pt m hp x
    unfold zI at z
    rw [l, z]
    unfold hN
    generalize (if leg m (fcm m x) = -1 then (1 : Int) else 0) = t
    generalize indK ZK (decide (x = (znR (k m)).zero)) = a
    generalize indK ZK (decide (x = (znR (k m)).one)) = b
    generalize indK ZK (decide (x = (znR (k m)).neg (znR (k m)).one)) = c
    show 1 - 2 * t - (a + b + c) = 1 + -2 * t + -1 * a + -1 * b + -1 * c
    lib_int
  have i0 := onehot_allZN m ZK (znR (k m)).zero
  have i1 := onehot_allZN m ZK (znR (k m)).one
  have i2 := onehot_allZN m ZK ((znR (k m)).neg (znR (k m)).one)
  unfold OneHotK at i0 i1 i2
  rw [sum_ext ZK _ _ pt (allZN m), sum_add ZK _ _ (allZN m), sum_add ZK _ _ (allZN m), sum_add ZK _ _ (allZN m),
    sum_add ZK _ _ (allZN m), (mul_sum ZK (-2) (hN m) (allZN m)).symm,
    (mul_sum ZK (-1) (fun x => indK ZK (decide (x = (znR (k m)).zero))) (allZN m)).symm,
    (mul_sum ZK (-1) (fun x => indK ZK (decide (x = (znR (k m)).one))) (allZN m)).symm,
    (mul_sum ZK (-1) (fun x => indK ZK (decide (x = (znR (k m)).neg (znR (k m)).one))) (allZN m)).symm,
    i0, i1, i2, sum_one_l (allZN m), LibJac.len_allZN m]
  generalize sum ZK (hN m) (allZN m) = s
  generalize Int.ofNat (k m + 1) = P
  show P + -2 * s + -1 * 1 + -1 * 1 + -1 * 1 = P + -2 * s + -3
  lib_int

/-- **a_p(E32) = p + 1 mod 8 for p = 1 mod 4.** -/
theorem ap_mod8 (m : Nat) (hp : Prime1 (k m)) (j : Nat) (hm : m + 1 = 2 * j) :
    ∃ q : Int, Open.BSDF.ap BB1Stmt.e32 (k m + 1) = Int.ofNat (k m + 1) + 1 + 8 * q := by
  have F := four_sum m hp (hN m) (h_neg m hp j hm) (h_inv m hp j hm) (h_zero m) (h_sq m hp j hm)
  refine ⟨sum ZK (fun x => ZK.mul (ZK.mul (hN m x) (ltI x ((znR (k m)).neg x))) (ltI x (tau2 m x))) (allZN m) - Int.ofNat j, ?_⟩
  rw [ApHasse32.ap_leg m hp, leg_total m hp, F]
  generalize sum ZK (fun x => ZK.mul (ZK.mul (hN m x) (ltI x ((znR (k m)).neg x))) (ltI x (tau2 m x))) (allZN m) = G
  show -(Int.ofNat (2 * (m + 1) + 1) + -2 * ((G + G) + (G + G)) + -3) = Int.ofNat (2 * (m + 1) + 1) + 1 + 8 * (G - Int.ofNat j)
  rw [hm]
  show -(2 * (2 * Int.ofNat j) + 1 + -2 * ((G + G) + (G + G)) + -3) = 2 * (2 * Int.ofNat j) + 1 + 1 + 8 * (G - Int.ofNat j)
  generalize Int.ofNat j = J
  lib_int

end ApMod8

#print axioms ApMod8.leg_m1
#print axioms ApMod8.fcm_eq
#print axioms ApMod8.hN
#print axioms ApMod8.zI
#print axioms ApMod8.leg_pt
#print axioms ApMod8.ind_t
#print axioms ApMod8.ind_f
#print axioms ApMod8.z_pt
#print axioms ApMod8.sum_one_l
#print axioms ApMod8.f_iv
#print axioms ApMod8.h_neg
#print axioms ApMod8.h_inv
#print axioms ApMod8.h_zero
#print axioms ApMod8.h_sq
#print axioms ApMod8.leg_total
#print axioms ApMod8.ap_mod8

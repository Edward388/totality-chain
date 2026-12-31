/-
  lib/LegendreHalf.lean — T46 shared library (agent2 G529c, G1432): B_{1,chi} ≠ 0 for the Legendre symbol mod p ≡ 3 (mod 4).

  p = 2m + 3 prime (LibLeg, F_p = znR (k m)), chi a = leg m (mk a) : Int (Legendre symbol of a mod p).
    chi_refl     a + b = p ⇒ chi a = −chi b   when m is even (p ≡ 3 mod 4, so leg(−1) = −1)
    chi_two      chi (b + b) = chi 2 · chi b
    chi_pm       1 ≤ b < p ⇒ chi b = ±1
    leg_half_ne  p = 4t + 3 prime ⇒ S = Σ_{a=1}^{p−1} a·(a/p) ≠ 0   (LibOddCharHalf.quad_ne; S = p·B_{1,chi})
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Legendre
import lib.OddCharHalf

namespace LibLegendreHalf
open DetChain LibRing LibMod LibZp LibEulerCrit LibLeg LibOddCharHalf

variable (m : Nat)

/-- The Legendre symbol of a natural number a modulo p = 2m + 3. -/
def chi (a : Nat) : Int := leg m (mk (k m) a)

theorem mk_add (a b : Nat) : (znR (k m)).add (mk (k m) a) (mk (k m) b) = mk (k m) (a + b) :=
  ext (k m) (by
    show md (k m + 1) (md (k m + 1) a + md (k m + 1) b) = md (k m + 1) (a + b)
    rw [md_add_l (pos (k m)), md_add_r (pos (k m))])

theorem mk_mul (a b : Nat) : (znR (k m)).mul (mk (k m) a) (mk (k m) b) = mk (k m) (a * b) :=
  ext (k m) (by
    show md (k m + 1) (md (k m + 1) a * md (k m + 1) b) = md (k m + 1) (a * b)
    rw [md_mul_l (pos (k m)), md_mul_r (pos (k m))])

theorem mk_p : mk (k m) (k m + 1) = (znR (k m)).zero :=
  ext (k m) (by
    show md (k m + 1) (k m + 1) = md (k m + 1) 0
    have h := md_add_mul (pos (k m)) 0 1
    rw [show 0 + (k m + 1) * 1 = k m + 1 by lib_nat] at h
    exact h)

theorem mk_ne_zero {b : Nat} (h1 : 0 < b) (h2 : b < k m + 1) : mk (k m) b ≠ (znR (k m)).zero := by
  intro e
  have hv : md (k m + 1) b = md (k m + 1) 0 := congrArg Subtype.val e
  rw [md_of_lt (pos (k m)) h2, md_of_lt (pos (k m)) (pos (k m))] at hv
  rw [hv] at h1
  exact Nat.lt_irrefl 0 h1

theorem leg_pm (a : ZN (k m)) (h0 : a ≠ (znR (k m)).zero) : leg m a = 1 ∨ leg m a = -1 := by
  unfold leg
  rw [ite_f h0]
  by_cases h1 : pw (znR (k m)) a (m + 1) = (znR (k m)).one
  · rw [ite_t h1]; exact Or.inl rfl
  · rw [ite_f h1]; exact Or.inr rfl

theorem pm_ne {x : Int} (h : x = 1 ∨ x = -1) : x ≠ 0 := by
  intro e
  cases h with
  | inl h1 => rw [h1] at e; exact absurd e (by decide)
  | inr h1 => rw [h1] at e; exact absurd e (by decide)

theorem pw_neg_one {R : Type} (K : CRing R) : ∀ t, pw K (K.neg K.one) (t + t + 1) = K.neg K.one
  | 0 => by show K.mul K.one (K.neg K.one) = K.neg K.one; lib_ring
  | t + 1 => by
    have e : t + 1 + (t + 1) + 1 = t + t + 1 + 1 + 1 := by lib_nat
    rw [e]
    show K.mul (K.mul (pw K (K.neg K.one) (t + t + 1)) (K.neg K.one)) (K.neg K.one) = K.neg K.one
    rw [pw_neg_one K t]; lib_ring

theorem neg_one_ne_zero : (znR (k m)).neg (znR (k m)).one ≠ (znR (k m)).zero := by
  intro e
  have hv : md (k m + 1) (k m * md (k m + 1) 1) = md (k m + 1) 0 := congrArg Subtype.val e
  rw [md_mul_r (pos (k m)), show k m * 1 = k m by lib_nat, md_of_lt (pos (k m)) (Nat.lt_succ_self _),
    md_of_lt (pos (k m)) (pos (k m))] at hv
  have h3 : 2 * m + 1 + 1 = 0 := (show 2 * (m + 1) = 2 * m + 1 + 1 by lib_nat).symm.trans hv
  exact Nat.noConfusion h3

theorem leg_neg_one (t : Nat) : leg (t + t) ((znR (k (t + t))).neg (znR (k (t + t))).one) = -1 :=
  leg_neg (t + t) (neg_one_ne_zero (t + t)) (pw_neg_one (znR (k (t + t))) t)

variable (hp : Prime1 (k m))
include hp

theorem chi_two (b : Nat) : chi m (b + b) = chi m 2 * chi m b := by
  unfold chi
  rw [← leg_mul m hp, mk_mul, show 2 * b = b + b by lib_nat]

omit hp in
theorem chi_pm {b : Nat} (h1 : 0 < b) (h2 : b < k m + 1) : chi m b = 1 ∨ chi m b = -1 :=
  leg_pm m _ (mk_ne_zero m h1 h2)

omit hp in
theorem chi_refl_aux (t : Nat) (hp : Prime1 (k (t + t))) {a b : Nat} (h : a + b = k (t + t) + 1) :
    chi (t + t) a = -(chi (t + t) b) := by
  have e : mk (k (t + t)) a = (znR (k (t + t))).neg (mk (k (t + t)) b) :=
    neg_unique (znR (k (t + t))) _ _ (by rw [mk_add, h, mk_p])
  have e2 : (znR (k (t + t))).neg (mk (k (t + t)) b)
      = (znR (k (t + t))).mul ((znR (k (t + t))).neg (znR (k (t + t))).one) (mk (k (t + t)) b) := by lib_ring
  unfold chi
  rw [e, e2, leg_mul (t + t) hp, leg_neg_one t]
  generalize leg (t + t) (mk (k (t + t)) b) = y
  lib_int

omit hp in
/-- **B_{1,chi} ≠ 0 for p ≡ 3 (mod 4).** For p = 4t + 3 prime, Σ_{a=1}^{p−1} a·(a/p) ≠ 0. -/
theorem leg_half_ne (t : Nat) (hp : Prime1 (k (t + t))) : S LibInt.intR (chi (t + t)) (t + t + 1) ≠ 0 := by
  apply quad_ne (chi (t + t)) (chi (t + t) 2) t
  · intro a b h
    exact chi_refl_aux t hp (h.trans (show t + t + 1 + (t + t + 1) + 1 = 2 * (t + t + 1) + 1 by lib_nat))
  · intro b; exact chi_two (t + t) hp b
  · exact pm_ne (chi_pm (t + t) (Nat.zero_lt_succ 1) (two_lt (t + t)))
  · intro j hj
    have h1 : j + 1 ≤ t + t + 1 := Nat.succ_le_of_lt hj
    exact chi_pm (t + t) (Nat.zero_lt_succ j) (small (t + t) (le_two (t + t) (j + 1) h1))

end LibLegendreHalf

#print axioms LibLegendreHalf.chi_two
#print axioms LibLegendreHalf.chi_pm
#print axioms LibLegendreHalf.chi_refl_aux
#print axioms LibLegendreHalf.leg_half_ne

#print axioms LibLegendreHalf.mk_add
#print axioms LibLegendreHalf.mk_mul
#print axioms LibLegendreHalf.mk_p
#print axioms LibLegendreHalf.mk_ne_zero
#print axioms LibLegendreHalf.leg_pm
#print axioms LibLegendreHalf.pm_ne
#print axioms LibLegendreHalf.pw_neg_one
#print axioms LibLegendreHalf.neg_one_ne_zero
#print axioms LibLegendreHalf.leg_neg_one

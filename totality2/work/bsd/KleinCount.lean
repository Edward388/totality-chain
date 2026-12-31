/-
  bsd/KleinCount.lean — BSD goal BB-1i-2 (counting in orbits of x -> -x, x -> 1/x on Z/p): for the odd prime
  p = 2m + 3 and an integer function h on Z/p with h(-x) = h(x), h(1/x) = h(x), h(0) = 0 and h(x) = 0 whenever
  x^2 = 1 or x^2 = -1,
      sum_x h x = 4 sum_x g x                                                              (four_sum)
  for an explicit g. The inverse is iv x = x^(p-2) (Fermat, iv 0 = 0); the small representative of +-y is
  rep y (the one with the smaller representative in 0 .. p - 1); tau2 sends a small x to rep(1/x) and a large x to
  -rep(1/(-x)). tau2 is an involution (tau_tau) whose fixed points have x^2 = +-1 or x = 0 (tau_fix), so
  bsd/PairSum.pair_sum applied to x -> -x and then to tau2 gives the factor 4.
    one_ne, neg_ne    1 != 0, x = -x only for x = 0
    iv, iv_mul, iv_zero, iv_ne, inv_uniq, iv_iv, iv_neg     the inverse
    small, rep, small_or, rep_*                             the small representatives
    tau2, tau_tau, tau_fix, tau_small, tau_large           the involution
    four_sum                                                the count
  Lean 4 core plus bsd/PairSum, lib/Legendre, lib/Fermat, lib/ZpField. Proofs by hand.
-/
import bsd.PairSum
import lib.Legendre
import lib.Fermat
import lib.ZpField

namespace KleinCount
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibSqrt LibBoolNat LibLeg PairSum

theorem one_ne (m : Nat) : (znR (k m)).one ≠ (znR (k m)).zero := fun e =>
  neg_one_ne m (by rw [e]; show (znR (k m)).neg (znR (k m)).zero = (znR (k m)).zero; lib_ring)

/-- x = -x only for x = 0. -/
theorem neg_ne (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) (hx : x = (znR (k m)).neg x) : x = (znR (k m)).zero := by
  have e : (znR (k m)).mul x ((znR (k m)).add (znR (k m)).one (znR (k m)).one) = (znR (k m)).zero := by
    have : (znR (k m)).mul x ((znR (k m)).add (znR (k m)).one (znR (k m)).one)
        = (znR (k m)).add x x := by lib_ring
    rw [this]; conv => lhs; rhs; rw [hx]
    lib_ring
  cases zp_noZD (k m) hp _ _ e with
  | inl h => exact h
  | inr h =>
    have e2 : (znR (k m)).neg (znR (k m)).one = (znR (k m)).add ((znR (k m)).neg (znR (k m)).one)
        ((znR (k m)).add (znR (k m)).one (znR (k m)).one) := by rw [h]; lib_ring
    exact absurd (by rw [e2]; lib_ring) (neg_one_ne m)

/-- The inverse x^(p-2). -/
def iv (m : Nat) (x : ZN (k m)) : ZN (k m) := pw (znR (k m)) x (2 * m + 1)

theorem iv_mul (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) :
    (znR (k m)).mul x (iv m x) = (znR (k m)).one := by
  have f := LibFermat.fermat_unit (k m) hp x hx
  have e : pw (znR (k m)) x (k m) = (znR (k m)).mul (pw (znR (k m)) x (2 * m + 1)) x := rfl
  rw [e] at f
  unfold iv
  rw [(znR (k m)).mul_comm]
  exact f

theorem iv_zero (m : Nat) : iv m (znR (k m)).zero = (znR (k m)).zero := by
  show (znR (k m)).mul (pw (znR (k m)) (znR (k m)).zero (2 * m)) (znR (k m)).zero = (znR (k m)).zero
  lib_ring

theorem iv_ne (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) : iv m x ≠ (znR (k m)).zero :=
  fun e => one_ne m (by rw [← iv_mul m hp x hx, e]; lib_ring)

/-- Inverses are unique. -/
theorem inv_uniq (m : Nat) {a b c : ZN (k m)} (hb : (znR (k m)).mul a b = (znR (k m)).one)
    (hc : (znR (k m)).mul a c = (znR (k m)).one) : b = c := by
  have : b = (znR (k m)).mul b ((znR (k m)).mul a c) := by rw [hc]; lib_ring
  rw [this, ← (znR (k m)).mul_assoc, (znR (k m)).mul_comm b a, hb]
  lib_ring

theorem iv_iv (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) : iv m (iv m x) = x := by
  by_cases hx : x = (znR (k m)).zero
  · rw [hx, iv_zero, iv_zero]
  · have h1 := iv_mul m hp (iv m x) (iv_ne m hp x hx)
    have h2 : (znR (k m)).mul (iv m x) x = (znR (k m)).one := by rw [(znR (k m)).mul_comm]; exact iv_mul m hp x hx
    exact inv_uniq m h1 h2

theorem iv_neg (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) : iv m ((znR (k m)).neg x) = (znR (k m)).neg (iv m x) := by
  by_cases hx : x = (znR (k m)).zero
  · rw [hx, show (znR (k m)).neg (znR (k m)).zero = (znR (k m)).zero by lib_ring, iv_zero]
    lib_ring
  · have hn : (znR (k m)).neg x ≠ (znR (k m)).zero := fun e => hx (by
      have : x = (znR (k m)).neg ((znR (k m)).neg x) := by lib_ring
      rw [this, e]; lib_ring)
    have h1 := iv_mul m hp ((znR (k m)).neg x) hn
    have h2 : (znR (k m)).mul ((znR (k m)).neg x) ((znR (k m)).neg (iv m x)) = (znR (k m)).one := by
      rw [← iv_mul m hp x hx]; lib_ring
    exact inv_uniq m h1 h2

/-- x is small: its representative is below that of -x. -/
def small (m : Nat) (x : ZN (k m)) : Bool := Nat.blt x.val ((znR (k m)).neg x).val

/-- The small one of y and -y. -/
def rep (m : Nat) (y : ZN (k m)) : ZN (k m) := cond (small m y) y ((znR (k m)).neg y)

theorem neg_neg (m : Nat) (y : ZN (k m)) : (znR (k m)).neg ((znR (k m)).neg y) = y := by lib_ring

/-- For y != 0 exactly one of y, -y is small. -/
theorem small_or (m : Nat) (hp : Prime1 (k m)) (y : ZN (k m)) (hy : y ≠ (znR (k m)).zero) :
    small m ((znR (k m)).neg y) = !(small m y) := by
  unfold small
  rw [neg_neg]
  cases e1 : Nat.blt y.val ((znR (k m)).neg y).val with
  | true =>
    cases e2 : Nat.blt ((znR (k m)).neg y).val y.val with
    | true => exact absurd (Nat.lt_trans (blt_lt e1) (blt_lt e2)) (Nat.lt_irrefl _)
    | false => rfl
  | false =>
    cases e2 : Nat.blt ((znR (k m)).neg y).val y.val with
    | true => rfl
    | false => exact absurd (neg_ne m hp y (LibMod.ext (k m) (blt_ff e1 e2))) hy

theorem small_zero (m : Nat) : small m (znR (k m)).zero = false := by
  unfold small
  rw [show (znR (k m)).neg (znR (k m)).zero = (znR (k m)).zero by lib_ring]
  exact LibDetAlt.blt_false (Nat.le_refl _)

theorem rep_t (m : Nat) (y : ZN (k m)) (h : small m y = true) : rep m y = y := by unfold rep; rw [h]; rfl
theorem rep_f (m : Nat) (y : ZN (k m)) (h : small m y = false) : rep m y = (znR (k m)).neg y := by unfold rep; rw [h]; rfl

theorem rep_small (m : Nat) (hp : Prime1 (k m)) (y : ZN (k m)) (hy : y ≠ (znR (k m)).zero) : small m (rep m y) = true := by
  cases e : small m y with
  | true => rw [rep_t m y e]; exact e
  | false => rw [rep_f m y e, small_or m hp y hy, e]; rfl

theorem rep_neg (m : Nat) (hp : Prime1 (k m)) (y : ZN (k m)) (hy : y ≠ (znR (k m)).zero) :
    rep m ((znR (k m)).neg y) = rep m y := by
  cases e : small m y with
  | true => rw [rep_f m _ (by rw [small_or m hp y hy, e]; rfl), neg_neg, rep_t m y e]
  | false => rw [rep_t m _ (by rw [small_or m hp y hy, e]; rfl), rep_f m y e]

/-- rep y is y or -y. -/
theorem rep_pm (m : Nat) (y : ZN (k m)) : rep m y = y ∨ rep m y = (znR (k m)).neg y := by
  cases e : small m y with
  | true => exact Or.inl (rep_t m y e)
  | false => exact Or.inr (rep_f m y e)

theorem rep_ne (m : Nat) (y : ZN (k m)) (hy : y ≠ (znR (k m)).zero) : rep m y ≠ (znR (k m)).zero := by
  cases rep_pm m y with
  | inl h => rw [h]; exact hy
  | inr h => rw [h]; intro e; exact hy (by rw [← neg_neg m y, e]; lib_ring)

theorem neg_ne0 (m : Nat) (y : ZN (k m)) (hy : y ≠ (znR (k m)).zero) : (znR (k m)).neg y ≠ (znR (k m)).zero :=
  fun e => hy (by rw [← neg_neg m y, e]; lib_ring)

/-- rep of 1/rep(z) for small x: rep (iv (rep z)) = rep (iv z). -/
theorem rep_iv_rep (m : Nat) (hp : Prime1 (k m)) (z : ZN (k m)) (hz : z ≠ (znR (k m)).zero) :
    rep m (iv m (rep m z)) = rep m (iv m z) := by
  cases rep_pm m z with
  | inl h => rw [h]
  | inr h => rw [h, iv_neg m hp, rep_neg m hp _ (iv_ne m hp z hz)]

/-- The involution: rep(1/x) on the small half, -rep(1/(-x)) on the large half. -/
def tau2 (m : Nat) (x : ZN (k m)) : ZN (k m) :=
  cond (small m x) (rep m (iv m x)) ((znR (k m)).neg (rep m (iv m ((znR (k m)).neg x))))

theorem tau_zero (m : Nat) : tau2 m (znR (k m)).zero = (znR (k m)).zero := by
  unfold tau2
  rw [small_zero]
  show (znR (k m)).neg (rep m (iv m ((znR (k m)).neg (znR (k m)).zero))) = (znR (k m)).zero
  rw [show (znR (k m)).neg (znR (k m)).zero = (znR (k m)).zero by lib_ring, iv_zero, rep_f m _ (small_zero m)]
  lib_ring

theorem tau_small (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) (hs : small m x = true) :
    tau2 m x = rep m (iv m x) ∧ small m (tau2 m x) = true ∧ tau2 m x ≠ (znR (k m)).zero := by
  have e : tau2 m x = rep m (iv m x) := by unfold tau2; rw [hs]; rfl
  exact ⟨e, by rw [e]; exact rep_small m hp _ (iv_ne m hp x hx), by rw [e]; exact rep_ne m _ (iv_ne m hp x hx)⟩

theorem tau_large (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) (hs : small m x = false) :
    tau2 m x = (znR (k m)).neg (rep m (iv m ((znR (k m)).neg x))) ∧ small m (tau2 m x) = false
      ∧ tau2 m x ≠ (znR (k m)).zero := by
  have e : tau2 m x = (znR (k m)).neg (rep m (iv m ((znR (k m)).neg x))) := by unfold tau2; rw [hs]; rfl
  have hr := rep_ne m _ (iv_ne m hp _ (neg_ne0 m x hx))
  have hrs := rep_small m hp _ (iv_ne m hp _ (neg_ne0 m x hx))
  refine ⟨e, ?_, ?_⟩
  · rw [e, small_or m hp _ hr, hrs]; rfl
  · rw [e]; exact neg_ne0 m _ hr

/-- **tau2 is an involution.** -/
theorem tau_tau (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) : tau2 m (tau2 m x) = x := by
  by_cases hx : x = (znR (k m)).zero
  · rw [hx, tau_zero, tau_zero]
  · cases hs : small m x with
    | true =>
      obtain ⟨e, s2, n2⟩ := tau_small m hp x hx hs
      rw [(tau_small m hp _ n2 s2).1, e, rep_iv_rep m hp _ (iv_ne m hp x hx), iv_iv m hp, rep_t m x hs]
    | false =>
      obtain ⟨e, s2, n2⟩ := tau_large m hp x hx hs
      have hnx := neg_ne0 m x hx
      have hsn : small m ((znR (k m)).neg x) = true := by rw [small_or m hp x hx, hs]; rfl
      rw [(tau_large m hp _ n2 s2).1, e, neg_neg, rep_iv_rep m hp _ (iv_ne m hp _ hnx), iv_iv m hp,
        rep_t m _ hsn, neg_neg]

/-- **Fixed points of tau2 have x = 0 or x^2 = +-1.** -/
theorem tau_fix (m : Nat) (hp : Prime1 (k m)) (x : ZN (k m)) (hf : x = tau2 m x) :
    x = (znR (k m)).zero ∨ ((znR (k m)).mul x x = (znR (k m)).one
      ∨ (znR (k m)).mul x x = (znR (k m)).neg (znR (k m)).one) := by
  by_cases hx : x = (znR (k m)).zero
  · exact Or.inl hx
  · refine Or.inr ?_
    cases hs : small m x with
    | true =>
      rw [(tau_small m hp x hx hs).1] at hf
      have hi := iv_mul m hp x hx
      cases rep_pm m (iv m x) with
      | inl h =>
        rw [h] at hf
        have e : (znR (k m)).mul x x = (znR (k m)).mul x (iv m x) := by rw [← hf]
        exact Or.inl (e.trans hi)
      | inr h =>
        rw [h] at hf
        have e : (znR (k m)).mul x x = (znR (k m)).mul x ((znR (k m)).neg (iv m x)) := by rw [← hf]
        refine Or.inr ?_
        rw [e, ← hi]
        lib_ring
    | false =>
      rw [(tau_large m hp x hx hs).1] at hf
      have hnx := neg_ne0 m x hx
      have hi := iv_mul m hp _ hnx
      cases rep_pm m (iv m ((znR (k m)).neg x)) with
      | inl h =>
        rw [h] at hf
        have hf' : iv m ((znR (k m)).neg x) = (znR (k m)).neg x := by
          have t := congrArg (znR (k m)).neg hf
          rw [neg_neg] at t
          exact t.symm
        rw [hf'] at hi
        refine Or.inl ?_
        rw [← hi]
        lib_ring
      | inr h =>
        rw [h, neg_neg] at hf
        rw [← hf] at hi
        refine Or.inr ?_
        rw [← hi]
        lib_ring

/-- **The count: sum h = 4 sum g.** -/
theorem four_sum (m : Nat) (hp : Prime1 (k m)) (h : ZN (k m) → Int)
    (hneg : ∀ x, h ((znR (k m)).neg x) = h x) (hinv : ∀ x, h (iv m x) = h x) (h0 : h (znR (k m)).zero = 0)
    (hsq : ∀ x, ((znR (k m)).mul x x = (znR (k m)).one ∨ (znR (k m)).mul x x = (znR (k m)).neg (znR (k m)).one) → h x = 0) :
    sum ZK h (allZN m) = ZK.add (ZK.add (sum ZK (fun x => ZK.mul (ZK.mul (h x) (ltI x ((znR (k m)).neg x))) (ltI x (tau2 m x))) (allZN m))
        (sum ZK (fun x => ZK.mul (ZK.mul (h x) (ltI x ((znR (k m)).neg x))) (ltI x (tau2 m x))) (allZN m)))
      (ZK.add (sum ZK (fun x => ZK.mul (ZK.mul (h x) (ltI x ((znR (k m)).neg x))) (ltI x (tau2 m x))) (allZN m))
        (sum ZK (fun x => ZK.mul (ZK.mul (h x) (ltI x ((znR (k m)).neg x))) (ltI x (tau2 m x))) (allZN m))) := by
  have p1 := pair_sum m (fun x => (znR (k m)).neg x) (neg_neg m) h hneg
    (fun x hx => by rw [neg_ne m hp x hx]; exact h0)
  -- the second involution on h1 x = h x [x small]
  have hl : ∀ x, ltI x ((znR (k m)).neg x) = cond (small m x) 1 0 := fun _ => rfl
  have p2 := pair_sum m (tau2 m) (tau_tau m hp) (fun x => ZK.mul (h x) (ltI x ((znR (k m)).neg x)))
    (fun x => by
      show ZK.mul (h (tau2 m x)) (ltI (tau2 m x) ((znR (k m)).neg (tau2 m x))) = ZK.mul (h x) (ltI x ((znR (k m)).neg x))
      rw [hl, hl]
      by_cases hx : x = (znR (k m)).zero
      · rw [hx, tau_zero]
      · cases hs : small m x with
        | true =>
          obtain ⟨e, s2, _⟩ := tau_small m hp x hx hs
          rw [s2, e]
          cases rep_pm m (iv m x) with
          | inl hr => rw [hr, hinv]
          | inr hr => rw [hr, hneg, hinv]
        | false =>
          obtain ⟨_, s2, _⟩ := tau_large m hp x hx hs
          rw [s2]
          show h (tau2 m x) * 0 = h x * 0
          lib_int)
    (fun x hf => by
      show ZK.mul (h x) (ltI x ((znR (k m)).neg x)) = 0
      cases tau_fix m hp x hf with
      | inl h1 =>
        rw [h1, h0]
        generalize ltI (znR (k m)).zero ((znR (k m)).neg (znR (k m)).zero) = t
        show (0 : Int) * t = 0
        lib_int
      | inr h1 =>
        rw [hsq x h1]
        generalize ltI x ((znR (k m)).neg x) = t
        show (0 : Int) * t = 0
        lib_int)
  rw [p1, p2]

end KleinCount

#print axioms KleinCount.one_ne
#print axioms KleinCount.neg_ne
#print axioms KleinCount.iv
#print axioms KleinCount.iv_mul
#print axioms KleinCount.iv_zero
#print axioms KleinCount.iv_ne
#print axioms KleinCount.inv_uniq
#print axioms KleinCount.iv_iv
#print axioms KleinCount.iv_neg
#print axioms KleinCount.small
#print axioms KleinCount.rep
#print axioms KleinCount.neg_neg
#print axioms KleinCount.small_or
#print axioms KleinCount.small_zero
#print axioms KleinCount.rep_t
#print axioms KleinCount.rep_f
#print axioms KleinCount.rep_small
#print axioms KleinCount.rep_neg
#print axioms KleinCount.rep_pm
#print axioms KleinCount.rep_ne
#print axioms KleinCount.neg_ne0
#print axioms KleinCount.rep_iv_rep
#print axioms KleinCount.tau2
#print axioms KleinCount.tau_zero
#print axioms KleinCount.tau_small
#print axioms KleinCount.tau_large
#print axioms KleinCount.tau_tau
#print axioms KleinCount.tau_fix
#print axioms KleinCount.four_sum

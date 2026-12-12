/-
  lang/NthRecip — T49, cycle 607: **the n-th power residue criterion for every n** (Gauss sums in E[C_p]):
  p = j + 3 prime, ψ : 𝔽_p → E multiplicative of order n = k + 2 (ψ(1) = 1, ψ(0) = 0, Σψ^i = 0 for 1 ≤ i ≤ n − 1, ψ^(k+1) = ψ∘ι),
  q prime with q = n·m + 1, E of characteristic q, ψ^q = ψ. Then
    ψ(q⁻¹) = (A·p)^m,   A = (∏_{i≤k} J(ψ^i, ψ))·ψ(ι(−1)),
  so q is an n-th power residue mod p (ψ(q) = 1 for a faithful ψ) iff (A·p)^((q−1)/n) = 1 in E — the cubic and quartic criteria
  (ResidueCriterion) for an arbitrary order n.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GaussCritN

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {S : Type} (E : CRing S) (j : Nat)

theorem mono0_one : mono E (j + 1 + 1) (ring (j + 1 + 1)).zero E.one = gone E (j + 1 + 1) :=
  ext E (j + 1 + 1) _ _ (fun c => by rw [gt_mono]; unfold gone; rw [gt_tb]; exact E.one_mul _)

theorem mono0_mul (s t : S) : gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero s) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero t) =
    mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul s t) := by
  rw [mono_mul, show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero (ring (j + 1 + 1)).zero = (ring (j + 1 + 1)).zero by lib_ring]

/-- (mono0 A · X)^t · G = mono0 ((A p)^t) · G when X G = mono0 p · G. -/
theorem powXG (A : S) (G : V S (j + 1 + 1 + 1))
    (hXG : gmul E (j + 1 + 1) (Xv E j) G = gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) G) : ∀ t,
    (gring E (j + 1 + 1)).mul (pw (gring E (j + 1 + 1)) ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (Xv E j)) t) G =
      (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (pw E (E.mul A (Pp E j)) t)) G
  | 0 => by
    show (gring E (j + 1 + 1)).mul (gring E (j + 1 + 1)).one G = (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero E.one) G
    rw [mono0_one]; rfl
  | t + 1 => by
    have ih := powXG A G hXG t
    have hXG' : (gring E (j + 1 + 1)).mul (Xv E j) G = (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) G := hXG
    show (gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).mul (pw (gring E (j + 1 + 1)) ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (Xv E j)) t)
      ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (Xv E j))) G = _
    generalize pw (gring E (j + 1 + 1)) ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (Xv E j)) t = P at ih
    calc _ = (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) ((gring E (j + 1 + 1)).mul P ((gring E (j + 1 + 1)).mul (Xv E j) G)) := by lib_ring
      _ = (gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)))
            ((gring E (j + 1 + 1)).mul P G) := by rw [hXG']; lib_ring
      _ = (gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)))
            ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (pw E (E.mul A (Pp E j)) t)) G) := by rw [ih]
      _ = (gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (pw E (E.mul A (Pp E j)) t))
            ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)))) G := by lib_ring
      _ = _ := by
        show gmul E (j + 1 + 1) (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (pw E (E.mul A (Pp E j)) t))
          (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)))) G = _
        rw [mono0_mul, mono0_mul]; rfl

/-- **The n-th power residue criterion.** -/
theorem nth_recip (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ : Zp (j + 1 + 1) → S)
    (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h1 : ψ (ring (j + 1 + 1)).one = E.one)
    (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) (hs : sumK E ψ (LL j) = E.zero) (k : Nat)
    (hnt : ∀ i, i < k → sumK E (fun a => pw E (ψ a) (i + 2)) (LL j) = E.zero) (hinv : ∀ x, pw E (ψ x) (k + 1) = ψ (iv j x))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hE : nsm E (k' + 1 + 1) E.one = E.zero)
    (hfix : ∀ a, pw E (ψ a) (k' + 1 + 1) = ψ a) (hQ : nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (m : Nat) (hqn : k' + 1 + 1 = (k + 2) * m + 1) :
    ψ (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one) (j + 1)) =
      pw E (E.mul (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (Pp E j)) m := by
  have hF := gauss_frob E (j + 1) hpr k' hq hE ψ hm hfix hQ
  rw [gauss_Gv] at hF
  have hP : pw (gring E (j + 1 + 1)) (Gv j ψ) (k' + 1 + 1) = (gring E (j + 1 + 1)).mul (pw (gring E (j + 1 + 1)) (pw (gring E (j + 1 + 1)) (Gv j ψ) (k + 2)) m) (Gv j ψ) := by
    rw [hqn, TwoPower.pwpow]; rfl
  rw [hP, gpow_n E j hpr ψ hm h1 h0 hs k hnt hinv] at hF
  have hX := powXG E j (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (Gv j ψ) (XG E j ψ hs) m
  have hF' := hX.symm.trans hF
  have hc : gt E (j + 1 + 1) (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero
        (pw E (E.mul (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (Pp E j)) m)) (Gv j ψ)) (ring (j + 1 + 1)).one =
      gt E (j + 1 + 1) (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero
        (ψ (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one) (j + 1)))) (Gv j ψ)) (ring (j + 1 + 1)).one :=
    congrArg (fun u => gt E (j + 1 + 1) u (ring (j + 1 + 1)).one) hF'
  rw [gt_mono0, gt_mono0] at hc
  unfold Gv at hc
  rw [gt_tb, h1] at hc
  calc _ = E.mul (ψ (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one) (j + 1))) E.one := by lib_ring
    _ = E.mul (pw E (E.mul (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (Pp E j)) m) E.one := hc.symm
    _ = _ := by lib_ring

end CharSumGen

#print axioms CharSumGen.mono0_one
#print axioms CharSumGen.mono0_mul
#print axioms CharSumGen.powXG
#print axioms CharSumGen.nth_recip

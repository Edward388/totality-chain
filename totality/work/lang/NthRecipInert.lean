/-
  lang/NthRecipInert — T49, cycle 608: **the n-th power residue criterion at primes q ≡ −1 (mod n)**:
  with ψ as in NthRecip (order n = k + 2), q prime, q + 1 = n·m, E of characteristic q with ψ^q = ψ̄ (= ψ∘ι):
    gauss_frob_bar   G_ψ^q = ψ(q) G_ψ̄
    nth_recip_inert  ψ(q)·ψ(ι(−1)) = A^m p^(m−1),   A = ∏_{i≤k} J(ψ^i, ψ)·ψ(ι(−1))
  (the cubic case is CubicRecip: χ_p(q) = J^(k+1) p^k for q = 3k + 2).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.NthRecip

namespace CharSumGen

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {S : Type} (E : CRing S) (j : Nat)

theorem gauss_frob_bar (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1)
    (hE : nsm E (k' + 1 + 1) E.one = E.zero) (ψ : Zp (j + 1 + 1) → S)
    (hm : ∀ a b, ψ ((ring (j + 1 + 1)).mul a b) = E.mul (ψ a) (ψ b)) (hbar : ∀ a, pw E (ψ a) (k' + 1 + 1) = ψ (iv j a))
    (hQ : nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero) :
    pw (gring E (j + 1 + 1)) (Gv j ψ) (k' + 1 + 1) =
      gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (ψ (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one))) (Gv j (fun x => ψ (iv j x))) := by
  rw [← gauss_Gv E j ψ, ← gauss_Gv E j (fun x => ψ (iv j x))]
  generalize hQd : nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one = Q at hQ ⊢
  have hinv := inv_exists (j + 1) hpr Q hQ
  generalize hQi : pw (ring (j + 1 + 1)) Q (j + 1) = Qi at hinv
  have hL : pw (gring E (j + 1 + 1)) (gauss E (j + 1) ψ) (k' + 1 + 1) = sumK (gring E (j + 1 + 1)) (fun a => mono E (j + 1 + 1) ((ring (j + 1 + 1)).mul Q a) (ψ (iv j a))) (L (j + 1 + 1)) := by
    unfold gauss
    rw [frob_sum E (j + 1 + 1) k' hq hE]
    apply sumK_ext; intro a
    rw [mono_pow, hbar, nsm_eq_mul, hQd]
  have hc := CMInert.complete_allZ (j + 1 + 1) (gring E (j + 1 + 1))
  have hre := reindex (gring E (j + 1 + 1)) (L (j + 1 + 1)) hc (fun b => (ring (j + 1 + 1)).mul Qi b) (fun a => (ring (j + 1 + 1)).mul Q a)
    (fun b => by show (ring (j + 1 + 1)).mul Q ((ring (j + 1 + 1)).mul Qi b) = b
                 calc _ = (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).mul Qi Q) b := by lib_ring
                   _ = b := by rw [hinv]; lib_ring)
    (fun a => by show (ring (j + 1 + 1)).mul Qi ((ring (j + 1 + 1)).mul Q a) = a
                 calc _ = (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).mul Qi Q) a := by lib_ring
                   _ = a := by rw [hinv]; lib_ring)
    (fun a => mono E (j + 1 + 1) ((ring (j + 1 + 1)).mul Q a) (ψ (iv j a)))
  rw [hL, ← hre]
  unfold gauss
  show _ = (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (ψ Q)) (sumK (gring E (j + 1 + 1)) (fun a => mono E (j + 1 + 1) a (ψ (iv j a))) (L (j + 1 + 1)))
  rw [mul_sumK]
  apply sumK_ext; intro b
  show _ = gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (ψ Q)) (mono E (j + 1 + 1) b (ψ (iv j b)))
  rw [mono_mul, ← hm]
  have e1 : (ring (j + 1 + 1)).mul Q ((ring (j + 1 + 1)).mul Qi b) = (ring (j + 1 + 1)).add (ring (j + 1 + 1)).zero b := by
    calc _ = (ring (j + 1 + 1)).mul ((ring (j + 1 + 1)).mul Qi Q) b := by lib_ring
      _ = _ := by rw [hinv]; lib_ring
  have e2 : iv j ((ring (j + 1 + 1)).mul Qi b) = (ring (j + 1 + 1)).mul Q (iv j b) := by
    rw [iv_mulmul, ← hQi]
    show (ring (j + 1 + 1)).mul (iv j (iv j Q)) (iv j b) = _
    rw [iv_iv j hpr]
  rw [e1, e2]

/-- (mono0 A · X)^(t+1) = mono0 (A^(t+1) p^t) · X. -/
theorem powX (A : S) : ∀ t,
    pw (gring E (j + 1 + 1)) ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (Xv E j)) (t + 1) =
      (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul (pw E A (t + 1)) (pw E (Pp E j) t))) (Xv E j)
  | 0 => by
    show (gring E (j + 1 + 1)).mul (gring E (j + 1 + 1)).one ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (Xv E j)) = _
    rw [(gring E (j + 1 + 1)).one_mul]
    show _ = (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul (E.mul E.one A) E.one)) (Xv E j)
    rw [show E.mul (E.mul E.one A) E.one = A by lib_ring]
  | t + 1 => by
    show (gring E (j + 1 + 1)).mul (pw (gring E (j + 1 + 1)) ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (Xv E j)) (t + 1))
      ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A) (Xv E j)) = _
    rw [powX A t]
    have hXX : (gring E (j + 1 + 1)).mul (Xv E j) (Xv E j) = (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j)) (Xv E j) := XX E j
    calc _ = (gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul (pw E A (t + 1)) (pw E (Pp E j) t))) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A))
          ((gring E (j + 1 + 1)).mul (Xv E j) (Xv E j)) := by lib_ring
      _ = (gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul (pw E A (t + 1)) (pw E (Pp E j) t))) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A))
          (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j))) (Xv E j) := by rw [hXX]; lib_ring
      _ = _ := by
        show gmul E (j + 1 + 1) (gmul E (j + 1 + 1) (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero _) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero A)) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (Pp E j))) (Xv E j) = _
        rw [mono0_mul, mono0_mul]
        show _ = gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul (E.mul (pw E A (t + 1)) A) (E.mul (pw E (Pp E j) t) (Pp E j)))) (Xv E j)
        rw [show E.mul (E.mul (E.mul (pw E A (t + 1)) (pw E (Pp E j) t)) A) (Pp E j) = E.mul (E.mul (pw E A (t + 1)) A) (E.mul (pw E (Pp E j) t) (Pp E j)) by lib_ring]

/-- **The n-th power residue criterion at q ≡ −1 (mod n)**: ψ(q)·ψ(ι(−1)) = A^m p^(m−1). -/
theorem nth_recip_inert (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (ψ : Zp (j + 1 + 1) → S)
    (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h1 : ψ (ring (j + 1 + 1)).one = E.one)
    (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) (hs : sumK E ψ (LL j) = E.zero) (k : Nat)
    (hnt : ∀ i, i < k → sumK E (fun a => pw E (ψ a) (i + 2)) (LL j) = E.zero) (hinv : ∀ x, pw E (ψ x) (k + 1) = ψ (iv j x))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hE : nsm E (k' + 1 + 1) E.one = E.zero)
    (hbar : ∀ a, pw E (ψ a) (k' + 1 + 1) = ψ (iv j a)) (hQ : nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (m : Nat) (hqn : k' + 1 + 1 + 1 = (k + 2) * (m + 1)) :
    E.mul (ψ (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one)) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) =
      E.mul (pw E (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (m + 1)) (pw E (Pp E j) m) := by
  have hF := gauss_frob_bar E j hpr k' hq hE ψ hm hbar hQ
  -- G^(q+1) two ways
  have hA : pw (gring E (j + 1 + 1)) (Gv j ψ) (k' + 1 + 1 + 1) =
      (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul (pw E (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (m + 1)) (pw E (Pp E j) m))) (Xv E j) := by
    rw [hqn, ← TwoPower.pwpow, gpow_n E j hpr ψ hm h1 h0 hs k hnt hinv]
    exact powX E j _ m
  have hB : pw (gring E (j + 1 + 1)) (Gv j ψ) (k' + 1 + 1 + 1) =
      (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul (ψ (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one)) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))))) (Xv E j) := by
    show (gring E (j + 1 + 1)).mul (pw (gring E (j + 1 + 1)) (Gv j ψ) (k' + 1 + 1)) (Gv j ψ) = _
    rw [hF]
    have hN : (gring E (j + 1 + 1)).mul (Gv j ψ) (Gv j (fun x => ψ (iv j x))) = (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (Xv E j) :=
      ext E (j + 1 + 1) _ _ (fun c => by
        show gt E (j + 1 + 1) (gmul E (j + 1 + 1) _ _) c = gt E (j + 1 + 1) (gmul E (j + 1 + 1) _ _) c
        rw [gt_mono0, gauss_norm E j hpr ψ hm h1 h0 hs c])
    calc (gring E (j + 1 + 1)).mul (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (ψ (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one))) (Gv j (fun x => ψ (iv j x)))) (Gv j ψ)
        = (gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (ψ (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one))) ((gring E (j + 1 + 1)).mul (Gv j ψ) (Gv j (fun x => ψ (iv j x)))) := by
          show (gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).mul _ _) _ = _; lib_ring
      _ = (gring E (j + 1 + 1)).mul ((gring E (j + 1 + 1)).mul (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (ψ (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one))) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))))) (Xv E j) := by rw [hN]; lib_ring
      _ = _ := by show gmul E (j + 1 + 1) (gmul E (j + 1 + 1) _ _) _ = _; rw [mono0_mul]; rfl
  have hX1 : gt E (j + 1 + 1) (Xv E j) (ring (j + 1 + 1)).one = E.neg E.one := by
    rw [gt_X]; unfold delta; rw [ite_neg' _ _ (fun e => PowerSum.one_ne_zero' (j + 1) e)]; lib_ring
  have hc' : E.mul (E.mul (pw E (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (m + 1)) (pw E (Pp E j) m)) (E.neg E.one) =
      E.mul (E.mul (ψ (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one)) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (E.neg E.one) := by
    have hc0 : gt E (j + 1 + 1) (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul (pw E (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (m + 1)) (pw E (Pp E j) m))) (Xv E j)) (ring (j + 1 + 1)).one =
        gt E (j + 1 + 1) (gmul E (j + 1 + 1) (mono E (j + 1 + 1) (ring (j + 1 + 1)).zero (E.mul (ψ (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one)) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))))) (Xv E j)) (ring (j + 1 + 1)).one :=
      congrArg (fun u => gt E (j + 1 + 1) u (ring (j + 1 + 1)).one) (hA.symm.trans hB)
    rw [gt_mono0, gt_mono0, hX1] at hc0; exact hc0
  calc _ = E.mul (E.neg E.one) (E.mul (E.mul (ψ (nsm (ring (j + 1 + 1)) (k' + 1 + 1) (ring (j + 1 + 1)).one)) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) (E.neg E.one)) := by lib_ring
    _ = _ := by rw [← hc']; lib_ring

end CharSumGen

#print axioms CharSumGen.gauss_frob_bar
#print axioms CharSumGen.powX
#print axioms CharSumGen.nth_recip_inert

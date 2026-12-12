/-
  ym/ThetaDup5 — T45, G78m route (f), part 3c: the duplication identity with an explicit error.
  For 0 ≤ y ≤ 1, with ϑ₃⁽ᴺ⁾(y) = U_N(y^{c²}), ϑ₄⁽ᴺ⁾(y) = T_N(y^{c²}), ϑ₄⁽ᴺ⁾(y²) = T_N(y^{2c²}):
      ϑ₃⁽ᴺ⁾(y) ϑ₄⁽ᴺ⁾(y) = ϑ₄⁽ᴺ⁾(y²)² + Err,     |Err| ≤ (2N + 1) · 2 y^{(N+1)²}          (dup_err)
  Each box term E_p (V_p − T_N) is a signed product y^{2d²} · 2 A_{W+1}, 0 ≤ A ≤ y^{2(W+1)²}, d + W = N
  (err_term), and 2d² + 2(W+1)² ≥ (N+1)² (sq_sum).
  Lean 4 core only, no axioms.
-/
import ym.ThetaDup4
import ym.ConeBound

namespace ThetaDup5

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaDup ThetaDup2 ThetaDup3 ThetaDup4

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- y^{2c²} -/
def f2 (y : R) (c : Nat) : R := pwR K y (2 * (c * c))

theorem pw_nn (y : R) (hy0 : O.le K.zero y) (h1 : O.le K.zero K.one) : ∀ s, O.le K.zero (pwR K y s)
  | 0 => h1
  | s + 1 => O.mul_nonneg _ _ (pw_nn y hy0 h1 s) hy0

theorem two_nn (h1 : O.le K.zero K.one) : O.le K.zero (AltDiff.two K) := by
  have := O.add_le_add _ _ _ _ h1 h1
  rw [K.zero_add] at this
  exact this

/-- (d + W + 1)² ≤ 2d² + 2(W+1)² -/
theorem exp_le (d W : Nat) : (d + W + 1) * (d + W + 1) ≤ 2 * (d * d) + 2 * ((W + 1) * (W + 1)) := by
  have s := sq_sum d (W + 1)
  rw [show 2 * (d * d) + 2 * ((W + 1) * (W + 1)) = 2 * (d * d + (W + 1) * (W + 1)) by lib_nat, s,
    show d + (W + 1) = d + W + 1 by lib_nat]
  exact Nat.le_add_right _ _

/-- **the signed box term** -/
theorem core (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (n d W : Nat) (A : R)
    (hA0 : O.le K.zero A) (hA1 : O.le A (f2 K y (W + 1))) :
    O.le (K.neg (K.mul (AltDiff.two K) (pwR K y ((d + W + 1) * (d + W + 1)))))
      (K.mul (AltDiff.sg K n) (K.mul (pwR K y (2 * (d * d))) (K.neg (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) A)))))
    ∧ O.le (K.mul (AltDiff.sg K n) (K.mul (pwR K y (2 * (d * d))) (K.neg (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) A)))))
      (K.mul (AltDiff.two K) (pwR K y ((d + W + 1) * (d + W + 1)))) := by
  have hY := pw_nn K O y hy0 h1 (2 * (d * d))
  have h2 := two_nn K O h1
  have hc : O.le K.zero (K.mul (AltDiff.two K) (pwR K y (2 * (d * d)))) := O.mul_nonneg _ _ h2 hY
  -- g0 = A · (2 Y) ∈ [0, B]
  have up1 := O.mul_le_mul_right _ _ _ hA1 hc
  have up2 : O.le (K.mul (f2 K y (W + 1)) (K.mul (AltDiff.two K) (pwR K y (2 * (d * d)))))
      (K.mul (AltDiff.two K) (pwR K y ((d + W + 1) * (d + W + 1)))) := by
    have e : K.mul (f2 K y (W + 1)) (K.mul (AltDiff.two K) (pwR K y (2 * (d * d))))
        = K.mul (pwR K y (2 * (d * d) + 2 * ((W + 1) * (W + 1)))) (AltDiff.two K) := by
      unfold f2; rw [GKS.pwR_add]
      generalize pwR K y (2 * (d * d)) = P; generalize pwR K y (2 * ((W + 1) * (W + 1))) = Q
      lib_ring
    rw [e, K.mul_comm (AltDiff.two K)]
    exact O.mul_le_mul_right _ _ _ (ConeBound.pw_anti K O h1 y hy0 hy1 _ _ (exp_le d W)) h2
  have g0u := O.le_trans _ _ _ up1 up2
  have g0n : O.le K.zero (K.mul A (K.mul (AltDiff.two K) (pwR K y (2 * (d * d))))) := O.mul_nonneg _ _ hA0 hc
  have hB : O.le K.zero (K.mul (AltDiff.two K) (pwR K y ((d + W + 1) * (d + W + 1)))) := O.le_trans _ _ _ g0n g0u
  have nB : O.le (K.neg (K.mul (AltDiff.two K) (pwR K y ((d + W + 1) * (d + W + 1))))) K.zero := by
    have := Signed.neg_le_neg K O _ _ hB
    rw [show K.neg K.zero = K.zero by lib_ring] at this
    exact this
  have s1 := AltDiff.sg_bnd K O _ _ (O.le_trans _ _ _ nB g0n) g0u (W + 1)
  have s2 : O.le (K.neg (K.mul (AltDiff.two K) (pwR K y ((d + W + 1) * (d + W + 1)))))
        (K.neg (K.mul (AltDiff.sg K (W + 1)) (K.mul A (K.mul (AltDiff.two K) (pwR K y (2 * (d * d)))))))
      ∧ O.le (K.neg (K.mul (AltDiff.sg K (W + 1)) (K.mul A (K.mul (AltDiff.two K) (pwR K y (2 * (d * d)))))))
        (K.mul (AltDiff.two K) (pwR K y ((d + W + 1) * (d + W + 1)))) := by
    refine ⟨Signed.neg_le_neg K O _ _ s1.2, ?_⟩
    have c := Signed.neg_le_neg K O _ _ s1.1
    rw [AltDiff.neg_neg'] at c
    exact c
  have s3 := AltDiff.sg_bnd K O _ _ s2.1 s2.2 n
  have e : K.mul (AltDiff.sg K n) (K.mul (pwR K y (2 * (d * d))) (K.neg (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) A))))
      = K.mul (AltDiff.sg K n) (K.neg (K.mul (AltDiff.sg K (W + 1)) (K.mul A (K.mul (AltDiff.two K) (pwR K y (2 * (d * d))))))) := by
    generalize pwR K y (2 * (d * d)) = Y
    generalize AltDiff.sg K n = S
    generalize AltDiff.sg K (W + 1) = T
    generalize AltDiff.two K = t
    lib_ring
  rw [e]
  exact s3

/-- **each box term**: |E_p (V_p − T_N)| ≤ 2 y^{(N+1)²} for p ≤ 2N -/
theorem err_term (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N p : Nat)
    (hp : p < 2 * N + 1) :
    O.le (K.neg (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1)))))
      (K.mul (E K y N p) (K.add (V K y N p) (K.neg (AltDiff.tS K (f2 K y) N))))
    ∧ O.le (K.mul (E K y N p) (K.add (V K y N p) (K.neg (AltDiff.tS K (f2 K y) N))))
      (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1)))) := by
  have hdec : ∀ c, O.le (f2 K y (c + 1)) (f2 K y c) := fun c =>
    ConeBound.pw_anti K O h1 y hy0 hy1 _ _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.le_succ c) (Nat.le_succ c)))
  have hnn : ∀ c, O.le K.zero (f2 K y c) := fun c => pw_nn K O y hy0 h1 _
  cases Nat.lt_or_ge p (N + 1) with
  | inl hlt =>
    match le_ex p N (Nat.le_of_lt_succ hlt) with
    | ⟨r, hr⟩ =>
      subst hr
      have hv : V K y (p + r) p = AltDiff.tS K (f2 K y) p := V_low K y p r
      have ht := tS_split K (f2 K y) p r
      have hA := altT_bnd K O (f2 K y) hdec hnn r (p + 1)
      have c := core K O h1 y hy0 hy1 (p + (p + r)) r p _ hA.1 hA.2
      have e : K.mul (E K y (p + r) p) (K.add (V K y (p + r) p) (K.neg (AltDiff.tS K (f2 K y) (p + r))))
          = K.mul (AltDiff.sg K (p + (p + r))) (K.mul (pwR K y (2 * (r * r)))
              (K.neg (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (p + 1)) (altT K (f2 K y) (p + 1) r))))) := by
        rw [hv, ht]
        show K.mul (K.mul (AltDiff.sg K (p + (p + r))) (pwR K y (2 * (dist p (p + r) * dist p (p + r))))) _ = _
        rw [dist_left]
        generalize AltDiff.tS K (f2 K y) p = T0
        generalize pwR K y (2 * (r * r)) = Y
        generalize AltDiff.sg K (p + (p + r)) = S
        generalize K.mul (AltDiff.sg K (p + 1)) (altT K (f2 K y) (p + 1) r) = Z
        lib_ring
      rw [e, show p + r + 1 = r + p + 1 by lib_nat]
      exact c
  | inr hge =>
    match le_ex (N + 1) p hge with
    | ⟨k, hk⟩ =>
      have hkN : k + 1 ≤ N := by
        have e1 : N + (k + 1) = p := by rw [hk]; lib_nat
        have e2 : N + (N + 1) = 2 * N + 1 := by lib_nat
        apply Nat.le_of_lt_succ
        apply Nat.lt_of_add_lt_add_left (n := N)
        rw [e1, e2]
        exact hp
      match le_ex (k + 1) N hkN with
      | ⟨W, hW⟩ =>
        subst hk
        subst hW
        have hp' : k + 1 + W + 1 + k = W + 2 * (k + 1) := by lib_nat
        have hN' : k + 1 + W = W + (k + 1) := by lib_nat
        rw [hp', hN']
        have hv : V K y (W + (k + 1)) (W + 2 * (k + 1)) = AltDiff.tS K (f2 K y) W := V_high K y W (k + 1)
        have ht := tS_split K (f2 K y) W (k + 1)
        have hA := altT_bnd K O (f2 K y) hdec hnn (k + 1) (W + 1)
        have c := core K O h1 y hy0 hy1 (W + 2 * (k + 1) + (W + (k + 1))) (k + 1) W _ hA.1 hA.2
        have e : K.mul (E K y (W + (k + 1)) (W + 2 * (k + 1)))
              (K.add (V K y (W + (k + 1)) (W + 2 * (k + 1))) (K.neg (AltDiff.tS K (f2 K y) (W + (k + 1)))))
            = K.mul (AltDiff.sg K (W + 2 * (k + 1) + (W + (k + 1)))) (K.mul (pwR K y (2 * ((k + 1) * (k + 1))))
                (K.neg (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (W + 1)) (altT K (f2 K y) (W + 1) (k + 1)))))) := by
          rw [hv, ht]
          show K.mul (K.mul (AltDiff.sg K (W + 2 * (k + 1) + (W + (k + 1))))
            (pwR K y (2 * (dist (W + 2 * (k + 1)) (W + (k + 1)) * dist (W + 2 * (k + 1)) (W + (k + 1)))))) _ = _
          rw [show W + 2 * (k + 1) = W + (k + 1) + (k + 1) by lib_nat, dist_right]
          generalize AltDiff.tS K (f2 K y) W = T0
          generalize pwR K y (2 * ((k + 1) * (k + 1))) = Y
          generalize AltDiff.sg K (W + (k + 1) + (k + 1) + (W + (k + 1))) = S
          generalize K.mul (AltDiff.sg K (W + 1)) (altT K (f2 K y) (W + 1) (k + 1)) = Z
          lib_ring
        rw [e, show W + (k + 1) + 1 = k + 1 + W + 1 by lib_nat]
        exact c

/-- two-sided bounds add up -/
theorem sumN_bnd (z : Nat → R) (B : R) : ∀ n, (∀ p, p < n → O.le (K.neg B) (z p) ∧ O.le (z p) B) →
    O.le (K.neg (QBinom.sumN K (fun _ => B) n)) (QBinom.sumN K z n) ∧ O.le (QBinom.sumN K z n) (QBinom.sumN K (fun _ => B) n)
  | 0, _ => by
    show O.le (K.neg K.zero) K.zero ∧ O.le K.zero K.zero
    rw [show K.neg K.zero = K.zero by lib_ring]
    exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1, h => by
    have ih := sumN_bnd z B n (fun p hp => h p (Nat.lt_succ_of_lt hp))
    have hn := h n (Nat.lt_succ_self n)
    show O.le (K.neg (K.add (QBinom.sumN K (fun _ => B) n) B)) (K.add (QBinom.sumN K z n) (z n))
      ∧ O.le (K.add (QBinom.sumN K z n) (z n)) (K.add (QBinom.sumN K (fun _ => B) n) B)
    refine ⟨?_, O.add_le_add _ _ _ _ ih.2 hn.2⟩
    have := O.add_le_add _ _ _ _ ih.1 hn.1
    rw [show K.add (K.neg (QBinom.sumN K (fun _ => B) n)) (K.neg B) = K.neg (K.add (QBinom.sumN K (fun _ => B) n) B)
      by lib_ring] at this
    exact this

theorem sumN_mulc (f : Nat → R) (c : R) : ∀ n, QBinom.sumN K (fun p => K.mul (f p) c) n = K.mul (QBinom.sumN K f n) c
  | 0 => by show K.zero = K.mul K.zero c; lib_ring
  | n + 1 => by
    show K.add (QBinom.sumN K (fun p => K.mul (f p) c) n) (K.mul (f n) c) = K.mul (K.add (QBinom.sumN K f n) (f n)) c
    rw [sumN_mulc f c n]
    generalize QBinom.sumN K f n = S
    lib_ring

/-- **duplication with error**: ϑ₃⁽ᴺ⁾(y) ϑ₄⁽ᴺ⁾(y) = ϑ₄⁽ᴺ⁾(y²)² + Err, |Err| ≤ (2N+1) · 2 y^{(N+1)²} -/
theorem dup_err (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (N : Nat) :
    ∃ Err : R,
      K.mul (AltDiff.tU K (fun c => pwR K y (c * c)) N) (AltDiff.tS K (fun c => pwR K y (c * c)) N)
        = K.add (K.mul (AltDiff.tS K (f2 K y) N) (AltDiff.tS K (f2 K y) N)) Err
      ∧ O.le (K.neg (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1)))) (2 * N + 1))) Err
      ∧ O.le Err (QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1)))) (2 * N + 1)) := by
  refine ⟨QBinom.sumN K (fun p => K.mul (E K y N p) (K.add (V K y N p) (K.neg (AltDiff.tS K (f2 K y) N)))) (2 * N + 1),
    ?_, (sumN_bnd K O _ _ (2 * N + 1) (fun p hp => err_term K O h1 y hy0 hy1 N p hp)).1,
    (sumN_bnd K O _ _ (2 * N + 1) (fun p hp => err_term K O h1 y hy0 hy1 N p hp)).2⟩
  rw [← dot_xs, ← dot_ys, dup_box]
  have hs : ∀ p, K.mul (E K y N p) (V K y N p)
      = K.add (K.mul (E K y N p) (AltDiff.tS K (f2 K y) N))
          (K.mul (E K y N p) (K.add (V K y N p) (K.neg (AltDiff.tS K (f2 K y) N)))) := fun p => by
    generalize E K y N p = e; generalize V K y N p = v; generalize AltDiff.tS K (f2 K y) N = t
    lib_ring
  rw [QBinom.sumN_ext K _ _ hs, QBinom.sumN_add, sumN_mulc]
  have hE : QBinom.sumN K (E K y N) (2 * N + 1) = AltDiff.tS K (f2 K y) N := sum_E K y N
  show K.add (K.mul (QBinom.sumN K (E K y N) (2 * N + 1)) _) _ = _
  rw [hE]

end ThetaDup5

#print axioms ThetaDup5.pw_nn
#print axioms ThetaDup5.two_nn
#print axioms ThetaDup5.exp_le
#print axioms ThetaDup5.core
#print axioms ThetaDup5.err_term
#print axioms ThetaDup5.sumN_bnd
#print axioms ThetaDup5.sumN_mulc
#print axioms ThetaDup5.dup_err

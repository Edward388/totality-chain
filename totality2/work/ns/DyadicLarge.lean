/-
  ns/DyadicLarge.lean — T37 cycle 4: large data for the dyadic model with supercritical dissipation.

  Lean 4 core plus ns/DyadicHs. If every shell is bounded by A (e.g. A² = E(0), NSChain.cn_global)
  and the critical threshold M_n of shell n (q_n M_n = ν w_n k_n, q_n = (w_{n+1} − w_n) c_n) is ≥ A
  for every n ≥ n₀, then the H^s rate is bounded by B = Σ_{n<n₀} q_n E A, independently of the
  truncation N: the H^s energy grows at most linearly in time, so no truncation blows up and the
  bound is uniform in N. For λ = 2, s = 1 and dissipation degree α > 1/2, M_n = (ν/3)·2^{(2α−1)n}
  grows, so n₀ exists for every A (large data).

  Proved here:
    le_add', le_mul_nn, le_of_eq_add      order lemmas in a Cone
    shell_bound                           q a_n² a_{n+1} ≤ q a_n² M when a_{n+1} ≤ M
    rate_bound                            H^s rate ≤ Σ_{n<N} B'_n, B'_n = [n < n₀] q_n E A
    head_stable                           Σ_{n<N} B'_n = Σ_{n<n₀} B'_n for N ≥ n₀ (uniform in N)
-/
import ns.DyadicHs

namespace DyadicLarge
open DetChain NSChain DyadicHs

section Ring
variable {R : Type} (K : CRing R)

theorem le_add' (P : Cone K) (x y u v : R) (h1 : Le K P x y) (h2 : Le K P u v) :
    Le K P (K.add x u) (K.add y v) := by
  cases h1 with
  | intro d1 h1 =>
    cases h2 with
    | intro d2 h2 =>
      refine ⟨K.add d1 d2, P.nn_add _ _ h1.1 h2.1, ?_⟩
      rw [add_mid4 K, h1.2, h2.2]

theorem le_mul_nn (P : Cone K) (c x y : R) (hc : P.nn c) (h : Le K P x y) :
    Le K P (K.mul c x) (K.mul c y) := by
  cases h with
  | intro d h =>
    exact ⟨K.mul c d, P.nn_mul _ _ hc h.1, by rw [← K.distrib, h.2]⟩

theorem le_of_nn_add (P : Cone K) (x d : R) (hd : P.nn d) : Le K P x (K.add x d) := ⟨d, hd, rfl⟩

theorem le_zero_add (P : Cone K) (x d : R) (hd : P.nn d) : Le K P x (K.add d x) :=
  ⟨d, hd, K.add_comm x d⟩

theorem sum_le (P : Cone K) (f g : Nat → R) (h : ∀ n, Le K P (f n) (g n)) :
    ∀ N, Le K P (sumN K f N) (sumN K g N)
  | 0 => le_refl' K P _
  | N + 1 => le_add' K P _ _ _ _ (sum_le P f g h N) (h N)

/-- One shell: q a² a' ≤ q a² M when a' ≤ M and q ≥ 0. -/
theorem shell_bound (P : Cone K) (q an an1 M : R) (hq : P.nn q) (h : Le K P an1 M) :
    Le K P (K.mul (K.mul q (K.mul an an)) an1) (K.mul (K.mul q (K.mul an an)) M) :=
  le_mul_nn K P _ _ _ (P.nn_mul _ _ hq (P.nn_sq an)) h

def qq (w c : Nat → R) (n : Nat) : R := K.mul (K.add (w (n + 1)) (K.neg (w n))) (c n)

theorem flux_eq (w c a : Nat → R) (n : Nat) :
    K.mul (K.add (w (n + 1)) (K.neg (w n))) (flux K c a n)
      = K.mul (K.mul (qq K w c n) (K.mul (a n) (a n))) (a (n + 1)) := by
  unfold flux qq
  rw [K.mul_assoc (K.add (w (n + 1)) (K.neg (w n))) (c n), ← K.mul_assoc _ (K.mul (c n) _)]

/-- The H^s rate is bounded by the head of the flux, uniformly in N. -/
theorem rate_bound (P : Cone K) (w c k a M : Nat → R) (nu A E : R) (n0 N : Nat)
    (h0 : a 0 = K.zero) (hN : a (N + 1) = K.zero)
    (hq : ∀ n, P.nn (qq K w c n))
    (hcrit : ∀ n, n0 ≤ n → K.mul (qq K w c n) (M n) = K.mul nu (K.mul (w n) (k n)))
    (htail : ∀ n, n0 ≤ n → Le K P (a (n + 1)) (M n))
    (hA : ∀ n, Le K P (a (n + 1)) A) (hAnn : P.nn A)
    (hE : ∀ n, Le K P (K.mul (a n) (a n)) E)
    (hD : ∀ n, P.nn (K.mul nu (K.mul (w n) (K.mul (k n) (K.mul (a n) (a n)))))) :
    Le K P (sumN K (fun n => K.mul (w (n + 1)) (K.mul (a (n + 1))
        (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (a (n + 1))))) (dyN K c a n)))) N)
      (sumN K (fun n => if n < n0 then K.mul (qq K w c n) (K.mul E A) else K.zero) N) := by
  let D : Nat → R := fun n => K.mul nu (K.mul (w n) (K.mul (k n) (K.mul (a n) (a n))))
  let F : Nat → R := fun n => K.mul (K.add (w (n + 1)) (K.neg (w n))) (flux K c a n)
  let B : Nat → R := fun n => if n < n0 then K.mul (qq K w c n) (K.mul E A) else K.zero
  -- per shell: F n ≤ B n + D n
  have per : ∀ n, Le K P (F n) (K.add (B n) (D n)) := by
    intro n
    show Le K P (K.mul (K.add (w (n + 1)) (K.neg (w n))) (flux K c a n)) (K.add (B n) (D n))
    rw [flux_eq K w c a n]
    cases Nat.decLt n n0 with
    | isTrue hl =>
      have hB : B n = K.mul (qq K w c n) (K.mul E A) := ite_eq_left hl
      rw [hB]
      -- q a² a' ≤ q a² A ≤ q E A ≤ q E A + D
      have s1 := shell_bound K P (qq K w c n) (a n) (a (n + 1)) A (hq n) (hA n)
      have s2 : Le K P (K.mul (K.mul (qq K w c n) (K.mul (a n) (a n))) A) (K.mul (qq K w c n) (K.mul E A)) := by
        rw [K.mul_assoc]
        apply le_mul_nn K P _ _ _ (hq n)
        rw [K.mul_comm (K.mul (a n) (a n)) A, K.mul_comm E A]
        exact le_mul_nn K P _ _ _ hAnn (hE n)
      exact le_trans' K P _ _ _ (le_trans' K P _ _ _ s1 s2) (le_of_nn_add K P _ _ (hD n))
    | isFalse hg =>
      have hge : n0 ≤ n := Nat.le_of_not_lt hg
      have hB : B n = K.zero := ite_eq_right hg
      rw [hB, K.zero_add]
      have s1 := shell_bound K P (qq K w c n) (a n) (a (n + 1)) (M n) (hq n) (htail n hge)
      have e : K.mul (K.mul (qq K w c n) (K.mul (a n) (a n))) (M n) = D n := by
        show _ = K.mul nu (K.mul (w n) (K.mul (k n) (K.mul (a n) (a n))))
        rw [K.mul_assoc, K.mul_comm (K.mul (a n) (a n)) (M n), ← K.mul_assoc, hcrit n hge,
          K.mul_assoc nu, K.mul_assoc (w n)]
      rw [e] at s1
      exact s1
  have hr := hs_rate K w c k a nu N h0 hN
  -- Rt + (Σ_{<N} D + D_N) = Σ F ≤ Σ B + Σ_{<N} D
  have hF := sum_le K P F (fun n => K.add (B n) (D n)) per N
  rw [sumN_add] at hF
  cases hF with
  | intro d hd =>
    -- Rt + (ΣD + D_N) + d = ΣB + ΣD  ⇒  Rt + (d + D_N) = ΣB
    refine ⟨K.add d (D N), P.nn_add _ _ hd.1 (hD N), ?_⟩
    have hr' : K.add (sumN K (fun n => K.mul (w (n + 1)) (K.mul (a (n + 1))
        (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (a (n + 1))))) (dyN K c a n)))) N)
        (K.add (sumN K D N) (D N)) = sumN K F N := hr
    have h2 := hd.2
    rw [← hr'] at h2
    apply add_cancel_left K (sumN K D N)
    rw [K.add_comm (sumN K D N) (sumN K B N), ← h2]
    -- ΣD + (Rt + (d + D_N)) = (Rt + (ΣD + D_N)) + d
    generalize sumN K (fun n => K.mul (w (n + 1)) (K.mul (a (n + 1))
        (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (a (n + 1))))) (dyN K c a n)))) N = Rt
    generalize sumN K D N = SD
    rw [K.add_assoc Rt, K.add_comm (K.add SD (D N)) d, ← K.add_assoc d SD, K.add_comm d SD,
      K.add_assoc SD d, ← K.add_assoc Rt SD, K.add_comm Rt SD, K.add_assoc SD Rt]

/-- The bound does not depend on N ≥ n₀. -/
theorem head_stable (B0 : Nat → R) (n0 : Nat) :
    ∀ j, sumN K (fun n => if n < n0 then B0 n else K.zero) (n0 + j)
      = sumN K (fun n => if n < n0 then B0 n else K.zero) n0
  | 0 => rfl
  | j + 1 => by
    show K.add (sumN K (fun n => if n < n0 then B0 n else K.zero) (n0 + j))
        (if n0 + j < n0 then B0 (n0 + j) else K.zero) = _
    rw [head_stable B0 n0 j, ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right n0 j)), add_zero']

end Ring

end DyadicLarge

#print axioms DyadicLarge.le_add'
#print axioms DyadicLarge.le_mul_nn
#print axioms DyadicLarge.le_of_nn_add
#print axioms DyadicLarge.le_zero_add
#print axioms DyadicLarge.sum_le
#print axioms DyadicLarge.shell_bound
#print axioms DyadicLarge.flux_eq
#print axioms DyadicLarge.rate_bound
#print axioms DyadicLarge.head_stable

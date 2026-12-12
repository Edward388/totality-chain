/-
  lib/JTPTheta.lean — T46 shared library (G924): specialization z = c (c² = 1, e.g. c = ±1) of the Jacobi triple product, truncated version.

    prod_c        any ring, c² = 1: Π_{n<N}(1 + q^{2n+1}c)² = Σ_{k≤N} cᵏ corr_{N,k} + Σ_{k≤N} c^{k+1} corr_{N,k+1}
    corr_high     in R[q]/(q^{2r₀+2}), corr_{N,k} = 0 if k² > 2r₀+1
    theta_c       N = K₀ + r₀, if (K₀+1)² > 2r₀+1 then in R[q]/(q^{2r₀+2})
                  (q²;q²)_{2N}·Π_{n<N}(1 + q^{2n+1}c)² = Σ_{k≤K₀} cᵏ q^{k²} + Σ_{k<K₀} c^{k+1} q^{(k+1)²}   (= 1 + 2Σ_{k=1}^{K₀} cᵏ q^{k²})
  i.e. the truncated version of (q²;q²)_∞ Π_{n≥1}(1 ± q^{2n−1})² = Σ_{k∈ℤ} (±1)ᵏ q^{k²} (θ(±1) of agent3 request (2)). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JTPSum
import lib.DiagSum

namespace LibJTPTheta
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibMacMahon LibQPoch LibTPTrunc LibJTPTrunc LibJTPSum LibDiagSum

section Any
variable {S : Type} (T : CRing S)

theorem term_c (q c : S) (hc : T.mul c c = T.one) (N b k : Nat) :
    T.mul (T.mul (T.mul (pw T q ((b + k) * (b + k))) (gb T (T.mul q q) N (b + k))) (pw T c (b + k)))
      (T.mul (T.mul (pw T q (b * b)) (gb T (T.mul q q) N b)) (pw T c b))
    = T.mul (pw T c k) (T.mul (pw T q ((b + k) * (b + k) + b * b)) (T.mul (gb T (T.mul q q) N (b + k)) (gb T (T.mul q q) N b))) := by
  have hcc : T.mul (pw T c b) (pw T c b) = T.one := by rw [← pw_mul', hc, pw_one']
  rw [pw_add' T c b k, pw_add' T q ((b + k) * (b + k)) (b * b)]
  generalize pw T q ((b + k) * (b + k)) = A
  generalize pw T q (b * b) = B
  generalize gb T (T.mul q q) N (b + k) = g1
  generalize gb T (T.mul q q) N b = g2
  generalize pw T c k = ck
  have e : T.mul (T.mul (T.mul A g1) (T.mul (pw T c b) ck)) (T.mul (T.mul B g2) (pw T c b))
      = T.mul (T.mul (pw T c b) (pw T c b)) (T.mul ck (T.mul (T.mul A B) (T.mul g1 g2))) := by lib_ring
  rw [e, hcc]; lib_ring

/-- **c-specialization.** -/
theorem prod_c (q c : S) (hc : T.mul c c = T.one) (N : Nat) :
    prodF T (fun n => T.mul (T.add T.one (T.mul (pw T q (n + n + 1)) c)) (T.add T.one (T.mul (pw T q (n + n + 1)) c))) N
      = T.add (sum (toSemi T) (fun k => T.mul (pw T c k) (corr T q N k)) (rng (N + 1)))
          (sum (toSemi T) (fun k => T.mul (pw T c (k + 1)) (corr T q N (k + 1))) (rng (N + 1))) := by
  rw [jtp_two]
  let F : Nat → Nat → S := fun a b => T.mul (T.mul (T.mul (pw T q (a * a)) (gb T (T.mul q q) N a)) (pw T c a))
    (T.mul (T.mul (pw T q (b * b)) (gb T (T.mul q q) N b)) (pw T c b))
  have hA : ∀ a b, N + 1 ≤ a → F a b = T.zero := by
    intro a b h
    show T.mul (T.mul (T.mul _ (gb T (T.mul q q) N a)) _) _ = _
    rw [gb_above T _ N a h]; lib_ring
  have hB : ∀ a b, N + 1 ≤ b → F a b = T.zero := by
    intro a b h
    show T.mul _ (T.mul (T.mul _ (gb T (T.mul q q) N b)) _) = _
    rw [gb_above T _ N b h]; lib_ring
  have hd := diag_split T F (N + 1) hA hB
  refine hd.trans ?_
  have h1 : sum (toSemi T) (fun k => sum (toSemi T) (fun b => F (b + k) b) (rng (N + 1))) (rng (N + 1))
      = sum (toSemi T) (fun k => T.mul (pw T c k) (corr T q N k)) (rng (N + 1)) := by
    refine sum_ext (toSemi T) _ _ (fun k => ?_) _
    unfold corr
    refine Eq.trans ?_ (mul_sum (toSemi T) _ _ _).symm
    exact sum_ext (toSemi T) _ _ (fun b => term_c T q c hc N b k) _
  have h2 : sum (toSemi T) (fun k => sum (toSemi T) (fun a => F a (a + k + 1)) (rng (N + 1))) (rng (N + 1))
      = sum (toSemi T) (fun k => T.mul (pw T c (k + 1)) (corr T q N (k + 1))) (rng (N + 1)) := by
    refine sum_ext (toSemi T) _ _ (fun k => ?_) _
    unfold corr
    refine Eq.trans ?_ (mul_sum (toSemi T) _ _ _).symm
    refine sum_ext (toSemi T) _ _ (fun a => ?_) _
    exact (T.mul_comm _ _).trans (term_c T q c hc N a (k + 1))
  rw [h1, h2]

end Any

end LibJTPTheta

#print axioms LibJTPTheta.term_c
#print axioms LibJTPTheta.prod_c

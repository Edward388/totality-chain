
/- G470b (cycle 757): for gcd e q = 1 and every j,
     OrbitSum.sumF (fun i => (j + e * i) % q) q = OrbitSum.sumF (fun i => i) q.
   Plan: i ↦ (e i) mod q is injective on range q (euclid), an injective self-map of range q has the identity sum
   (induction on q removing the preimage of q − 1), then shift by j (OrbitSum.cyc).
   G470c: with G470b, for m = qk, 0 < a < k, unit t ≡ e (mod q):
     Σ_{i<q} ⟨t(a + ik)⟩ = q u + k Σ i,  ⟨t(qk − qa)⟩ = qk − q u   (pair_m),  total = (q+1) qk / 2. -/

/- G529b (cycle 821): for every odd prime p, a balanced list c (2·T_t(c) = |c|·p for all units t) is a union of
   complementary pairs. Equivalent to: the multiset c is symmetric under x ↦ −x. Standard proof: the odd part
   f(x) = [x ∈ c] − [−x ∈ c] satisfies Σ_x f(x)·⟨tx/p⟩ = 0 for all t, i.e. f ⋆ B₁ = 0 on (ℤ/p)*, and the Fourier
   coefficients of B₁ (generalized Bernoulli numbers B_{1,χ} for odd χ) are nonzero because L(1, χ) ≠ 0 (or by the
   class-number formula / Stickelberger). Five paths for Lean: (1) L(1, χ) ≠ 0 — analysis, out of core;
   (2) B_{1,χ} ≠ 0 via the class number of ℚ(ζ_p) — algebraic number theory; (3) finite check per p by rfl (done for
   p ≤ 19 length 4, p ≤ 13 length 6); (4) a Kamiak interval-free exact check per p up to a bound (integers only);
   (5) a combinatorial proof for |c| ≤ 6 (Lang–Koblitz style case analysis). Currently (3)/(4). -/

/- G849 (cycle 1718): G529b at every length now reduces, per prime p = q + 1, to the invertibility of the
   h × h integer matrix A_{t,x} = 2⟨tx⟩ − p (1 ≤ t, x ≤ h = (p − 1)/2) (hodge/MailletBridge.pairs_of_bal; the
   finite check deltaOK is rfl). Certified for p ≤ 97 (MailletCert<p>, a2_mcert2) and submitted for p ≤ 199.
   Open lemma G849d: det A_p ≠ 0 for every odd prime p. Up to sign and a power of 2 this is a Maillet-type
   determinant, proportional to the relative class number h⁻(ℚ(ζ_p)) (Carlitz–Olson), so G849d is equivalent to
   h⁻ ≠ 0, i.e. B_{1,χ} ≠ 0 for odd χ. Possible paths: (a) the mod-p reduction of A_p is a circulant-type matrix
   on the cyclic group (ℤ/p)*/±1, whose eigenvalues are sums of p-adic Teichmüller characters; show its
   determinant is nonzero mod p for p not dividing h⁻ (fails for irregular p); (b) a direct lower bound
   |det A_p| ≥ 1 via diagonal dominance after the change of basis x ↦ g^k (fails numerically? to test);
   (c) the classical proof through L(1, χ) ≠ 0. -/

/- G849d update (cycle 1732): computed |det A_p| = 2^(h-1) * p^(h-1) * h^-(Q(zeta_p)) for every odd prime p <= 59
   (exact rational elimination on Kamiak), so G849d is equivalent to h^- != 0 on this range. -/

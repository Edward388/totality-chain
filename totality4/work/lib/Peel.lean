/-
  lib/Peel.lean — T46 shared library (G2380–G2383, for agent1 T48 (CM forms, multiplicativity of r(n)) and agent2):
  removing prime factors from elements of O = ℤ[θ] (θ² = θ − K) by their norms.
    prime_div   p = N(π) prime, N(β) = p·m ⇒ β = πγ ∨ β = π̄γ with N(γ) = m
    peel        p = N(π) prime, N(β) = pᵃ·m ⇒ β = (πⁱπ̄ʲ)·δ with i + j = a, N(δ) = m
    inert_peel  p inert: N(β) = p^(2b)·m ⇒ β = (pᵇ, 0)·δ, N(δ) = m;  N(β) = p^(2b+1)·m ⇒ p ∣ m
    two_primes  K ≥ 2, p = N(π), q = N(ρ) primes, N(β) = pq ⇒ β = ±π′ρ′ with π′ ∈ {π, π̄}, ρ′ ∈ {ρ, ρ̄}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.InertPow

namespace LibPeel
open LibInt LibGcd LibNormPiA LibNormCS LibPrimeRepUnique LibNormClassify LibPiDvd LibPowCover LibInertDvd LibInertPow

/-- **Dividing by a prime element, norm form.** -/
theorem prime_div {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K : Int) (π : Int × Int)
    (hπ : Nm K π = (p : Int)) (β : Int × Int) (m : Int) (h : Nm K β = (p : Int) * m) :
    ∃ γ : Int × Int, (β = mul K π γ ∨ β = mul K (cj π) γ) ∧ Nm K γ = m := by
  obtain ⟨x, y⟩ := π
  obtain ⟨u, v⟩ := β
  have hxy : N K x y = (p : Int) := hπ
  have hβ : N K u v = (p : Int) * m := h
  cases prime_elem hP h1 K x y u v hxy ⟨m, hβ⟩ with
  | inl hd =>
    obtain ⟨n', m', hu, hv⟩ := hd
    refine ⟨(n', m'), Or.inl (pair_eq hu hv), cancel_p h1 ?_⟩
    calc (p : Int) * N K n' m' = N K x y * N K n' m' := by rw [hxy]
      _ = N K u v := by rw [hu, hv]; exact (norm_mul K x y n' m').symm
      _ = (p : Int) * m := hβ
  | inr hd =>
    obtain ⟨n', m', hu, hv⟩ := hd
    refine ⟨(n', m'), Or.inr (pair_eq hu hv), cancel_p h1 ?_⟩
    have hcj : N K (x + y) (-y) = N K x y := by unfold N; lib_int
    calc (p : Int) * N K n' m' = N K (x + y) (-y) * N K n' m' := by rw [hcj, hxy]
      _ = N K u v := by rw [hu, hv]; exact (norm_mul K (x + y) (-y) n' m').symm
      _ = (p : Int) * m := hβ

/-- **Peeling a split (or ramified) prime.** -/
theorem peel {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (K : Int) (π : Int × Int)
    (hπ : Nm K π = (p : Int)) (m : Int) :
    ∀ (a : Nat) (β : Int × Int), Nm K β = powI (p : Int) a * m →
      ∃ (i j : Nat) (δ : Int × Int), i + j = a ∧ β = mul K (mul K (pw K π i) (pw K (cj π) j)) δ ∧ Nm K δ = m
  | 0, β, h => ⟨0, 0, β, rfl, by
      show β = mul K (mul K (1, 0) (1, 0)) β
      rw [mul_one, mul_comm, mul_one], by rw [h]; show 1 * m = m; lib_int⟩
  | a + 1, β, h => by
    have h' : Nm K β = (p : Int) * (powI (p : Int) a * m) := by
      rw [h]; show (p : Int) * powI (p : Int) a * m = _; lib_int
    obtain ⟨γ, hγ, hn⟩ := prime_div hP h1 K π hπ β _ h'
    obtain ⟨i, j, δ, hij, eγ, hδ⟩ := peel hP h1 K π hπ m a γ hn
    cases hγ with
    | inl e =>
      refine ⟨i + 1, j, δ, by rw [← hij]; lib_nat, ?_, hδ⟩
      rw [e, eγ, mul_assoc K π, mul_assoc K π]; rfl
    | inr e =>
      refine ⟨i, j + 1, δ, by rw [← hij]; lib_nat, ?_, hδ⟩
      rw [e, eγ, mul_assoc K (cj π), mul_assoc K (cj π), mul_comm K (cj π) (pw K π i), ← mul_assoc K (pw K π i)]; rfl

/-- **Peeling an inert prime.** -/
theorem inert_peel (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p)
    (hno : ¬ ∃ s : Int, IDv (p : Int) (s * s + (4 * ((k + 2 : Nat) : Int) - 1))) (m : Int) :
    ∀ (b : Nat) (β : Int × Int),
      (Nm ((k + 2 : Nat) : Int) β = powI (p : Int) (2 * b) * m →
        ∃ δ : Int × Int, β = mul ((k + 2 : Nat) : Int) (powI (p : Int) b, 0) δ ∧ Nm ((k + 2 : Nat) : Int) δ = m) ∧
      (Nm ((k + 2 : Nat) : Int) β = powI (p : Int) (2 * b + 1) * m → IDv (p : Int) m)
  | 0, (u, v) => by
    refine ⟨fun h => ⟨(u, v), ?_, ?_⟩, fun h => ?_⟩
    · show ((u, v) : Int × Int) = (mulA _ 1 0 u v, mulB _ 1 0 u v)
      exact pair_eq (by unfold mulA; lib_int) (by unfold mulB; lib_int)
    · rw [h]; show 1 * m = m; lib_int
    · have h' : N ((k + 2 : Nat) : Int) u v = (p : Int) * m := by
        rw [show N ((k + 2 : Nat) : Int) u v = Nm ((k + 2 : Nat) : Int) (u, v) from rfl, h]
        show (p : Int) * 1 * m = _; lib_int
      exact inert_even hP h1 _ u v m hno h'
  | b + 1, (u, v) => by
    have ih := inert_peel k hP h1 hno m b
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : N ((k + 2 : Nat) : Int) u v = (p : Int) * ((p : Int) * (powI (p : Int) (2 * b) * m)) := by
        rw [show N ((k + 2 : Nat) : Int) u v = Nm ((k + 2 : Nat) : Int) (u, v) from rfl, h]
        show (p : Int) * ((p : Int) * powI (p : Int) (2 * b)) * m = _; lib_int
      obtain ⟨a', b', ha, hb, e⟩ := strip hP h1 _ u v hno ⟨_, h'⟩
      rw [h'] at e
      obtain ⟨δ, eδ, hδ⟩ := (ih (a', b')).1 (cancel_p h1 (cancel_p h1 e)).symm
      refine ⟨δ, ?_, hδ⟩
      have e1 : ((u, v) : Int × Int) = mul ((k + 2 : Nat) : Int) ((p : Int), 0) (a', b') := by
        show ((u, v) : Int × Int) = (mulA _ (p : Int) 0 a' b', mulB _ (p : Int) 0 a' b')
        exact pair_eq (by rw [ha]; unfold mulA; lib_int) (by rw [hb]; unfold mulB; lib_int)
      have e2 : mul ((k + 2 : Nat) : Int) ((p : Int), 0) (powI (p : Int) b, 0) = (powI (p : Int) (b + 1), 0) := by
        show ((mulA _ (p : Int) 0 (powI (p : Int) b) 0, mulB _ (p : Int) 0 (powI (p : Int) b) 0) : Int × Int)
          = ((p : Int) * powI (p : Int) b, 0)
        exact pair_eq (by unfold mulA; lib_int) (by unfold mulB; lib_int)
      rw [e1, eδ, mul_assoc, e2]
    · have h' : N ((k + 2 : Nat) : Int) u v = (p : Int) * ((p : Int) * (powI (p : Int) (2 * b + 1) * m)) := by
        rw [show N ((k + 2 : Nat) : Int) u v = Nm ((k + 2 : Nat) : Int) (u, v) from rfl, h]
        show (p : Int) * ((p : Int) * powI (p : Int) (2 * b + 1)) * m = _; lib_int
      obtain ⟨a', b', _, _, e⟩ := strip hP h1 _ u v hno ⟨_, h'⟩
      rw [h'] at e
      exact (ih (a', b')).2 (cancel_p h1 (cancel_p h1 e)).symm

/-- **Two split primes**: N(β) = pq ⇒ β = ±π′ρ′. -/
theorem two_primes (k : Nat) {p q : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p)
    (hQ : ∀ d, d ∣ q → d = 1 ∨ d = q) (hq1 : 1 < q) (π ρ : Int × Int)
    (hπ : Nm ((k + 2 : Nat) : Int) π = (p : Int)) (hρ : Nm ((k + 2 : Nat) : Int) ρ = (q : Int)) (β : Int × Int)
    (h : Nm ((k + 2 : Nat) : Int) β = (p : Int) * (q : Int)) :
    ∃ a b : Int × Int, (a = π ∨ a = cj π) ∧ (b = ρ ∨ b = cj ρ) ∧
      (β = mul ((k + 2 : Nat) : Int) a b ∨ β = neg (mul ((k + 2 : Nat) : Int) a b)) := by
  obtain ⟨γ, hγ, hn⟩ := prime_div hP h1 _ π hπ β _ h
  obtain ⟨r1, r2⟩ := ρ
  obtain ⟨g1, g2⟩ := γ
  have hr : N ((k + 2 : Nat) : Int) r1 r2 = (q : Int) := hρ
  have hg : N ((k + 2 : Nat) : Int) g1 g2 = (q : Int) := hn
  have pick : ∀ a : Int × Int, (a = π ∨ a = cj π) → β = mul ((k + 2 : Nat) : Int) a (g1, g2) →
      ∃ a b : Int × Int, (a = π ∨ a = cj π) ∧ (b = (r1, r2) ∨ b = cj (r1, r2)) ∧
        (β = mul ((k + 2 : Nat) : Int) a b ∨ β = neg (mul ((k + 2 : Nat) : Int) a b)) := fun a ha e => by
    rcases prime_rep_unique k hQ hq1 r1 r2 g1 g2 hr hg with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨a, (r1, r2), ha, Or.inl rfl, Or.inl (by rw [e, e1, e2])⟩
    · refine ⟨a, (r1, r2), ha, Or.inl rfl, Or.inr ?_⟩
      rw [e, e1, e2, ← mul_neg]; rfl
    · exact ⟨a, cj (r1, r2), ha, Or.inr rfl, Or.inl (by rw [e, e1, e2]; rfl)⟩
    · refine ⟨a, cj (r1, r2), ha, Or.inr rfl, Or.inr ?_⟩
      rw [e, e1, e2, ← mul_neg]
      show mul _ a (-(r1 + r2), r2) = mul _ a (-(r1 + r2), -(-r2))
      rw [show -(-r2) = r2 by lib_int]
  cases hγ with
  | inl e => exact pick π (Or.inl rfl) e
  | inr e => exact pick (cj π) (Or.inr rfl) e

end LibPeel

#print axioms LibPeel.prime_div
#print axioms LibPeel.peel
#print axioms LibPeel.inert_peel
#print axioms LibPeel.two_primes

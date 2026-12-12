/-
  lang/EisBridge — T49 (general ℓ): **Eisenstein's relation for a primary element**, every odd ℓ.
  Let χ : 𝔽_p → R be a character with values in any ring R (e.g. ℤ[C_ℓ] or ℤ[ζ_ℓ]) and A = ∏_(i ≤ k) J(χ^i, χ)·χ(ι(−1)).
  For ring maps φ₁ : R → Q (ζ ↦ 1 + π, π² = 0, ℓ·1 = 0) and φ₂ : R → E (characteristic q) through which χ becomes the
  characters of PrimA and NthEis:
    jpr_congr     pointwise equal characters have equal Jacobi products (no function extensionality)
    a_primary     φ₁(A)·p = −1, i.e. A·p ≡ −1 (mod (1 − ζ)²)                          (PrimA, k = ℓ − 2)
    a_eis         ψ(q^(−e)) = φ₂(A)^m when q^e = ℓm + 1, (q − 1) | m, p ≢ 0 (mod q)  (NthEis)
  so one element A of R is primary and satisfies χ_p(q)^(−e) ≡ A^((q^e − 1)/ℓ) (mod q).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.JprHom
import lang.NthEis
import lang.PrimA

namespace EisBridge

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

theorem j2_congr {S : Type} (E : CRing S) (j : Nat) (χ χ' μ μ' : Zp (j + 1 + 1) → S) (hχ : ∀ x, χ x = χ' x)
    (hμ : ∀ x, μ x = μ' x) : J2 E j χ μ = J2 E j χ' μ' :=
  JprHom.sumK_congr E _ _ (fun t => by
    show E.mul (χ t) (μ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t))) =
      E.mul (χ' t) (μ' ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)))
    rw [hχ, hμ]) (LL j)

/-- **pointwise equal characters have equal Jacobi products**. -/
theorem jpr_congr {S : Type} (E : CRing S) (j : Nat) (ψ₁ ψ₂ : Zp (j + 1 + 1) → S) (h : ∀ x, ψ₁ x = ψ₂ x) :
    ∀ k, jpr E j ψ₁ k = jpr E j ψ₂ k
  | 0 => rfl
  | k + 1 => by
    show E.mul (jpr E j ψ₁ k) (J2 E j (psp E j ψ₁ (k + 1)) ψ₁) = E.mul (jpr E j ψ₂ k) (J2 E j (psp E j ψ₂ (k + 1)) ψ₂)
    rw [jpr_congr E j ψ₁ ψ₂ h k,
      j2_congr E j (psp E j ψ₁ (k + 1)) (psp E j ψ₂ (k + 1)) ψ₁ ψ₂
        (fun x => by show pw E (ψ₁ x) (k + 1) = pw E (ψ₂ x) (k + 1); rw [h x]) h]

/-- the element A = ∏_(i ≤ k) J(χ^i, χ)·χ(ι(−1)) of R. -/
def AA {R : Type} (T : CRing R) (j : Nat) (χ : Zp (j + 1 + 1) → R) (k : Nat) : R :=
  T.mul (jpr T j χ k) (χ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))

/-- the image of A under a ring map is A of the image character. -/
theorem aa_map {R S : Type} (T : CRing R) (E : CRing S) (φ : R → S) (hadd : ∀ a b, φ (T.add a b) = E.add (φ a) (φ b))
    (hzero : φ T.zero = E.zero) (hmul : ∀ a b, φ (T.mul a b) = E.mul (φ a) (φ b)) (hone : φ T.one = E.one) (j : Nat)
    (χ : Zp (j + 1 + 1) → R) (ψ : Zp (j + 1 + 1) → S) (hχ : ∀ x, φ (χ x) = ψ x) (k : Nat) :
    φ (AA T j χ k) = AA E j ψ k := by
  show φ (T.mul (jpr T j χ k) (χ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) =
    E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))
  rw [JprHom.a_map T E φ j hadd hzero hmul hone χ k, jpr_congr E j _ ψ hχ k, hχ]

/-- **A is primary**: φ₁(A)·p = −1 in Q, i.e. A·p ≡ −1 (mod (1 − ζ)²), ℓ = 2r + 3. -/
theorem a_primary {R Q : Type} (T : CRing R) (K : CRing Q) (φ : R → Q) (hadd : ∀ a b, φ (T.add a b) = K.add (φ a) (φ b))
    (hzero : φ T.zero = K.zero) (hmul : ∀ a b, φ (T.mul a b) = K.mul (φ a) (φ b)) (hone : φ T.one = K.one)
    (π : Q) (hπ : K.mul π π = K.zero) (j : Nat) (g : Zp (j + 1 + 1)) (χ : Zp (j + 1 + 1) → R)
    (hχ : ∀ x, φ (χ x) = PrimJC.u K π (j + 1) g x)
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (l h : Nat) (hl : nsm K l K.one = K.zero)
    (hN : j + 1 + 1 = l * (2 * h)) (r : Nat) :
    K.mul (φ (AA T j χ (2 * r + 1))) (Pp K j) = K.neg K.one := by
  rw [aa_map T K φ hadd hzero hmul hone j χ _ hχ (2 * r + 1)]
  exact PrimA.gauss_prim K π hπ j g hpr hg l h hl hN r

/-- **Eisenstein's relation for A**: ψ(q^(−e)) = φ₂(A)^m. -/
theorem a_eis {R S : Type} (T : CRing R) (E : CRing S) (φ : R → S) (hadd : ∀ a b, φ (T.add a b) = E.add (φ a) (φ b))
    (hzero : φ T.zero = E.zero) (hmul : ∀ a b, φ (T.mul a b) = E.mul (φ a) (φ b)) (hone : φ T.one = E.one)
    (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1) (χ : Zp (j + 1 + 1) → R)
    (ψ : Zp (j + 1 + 1) → S) (hχ : ∀ x, φ (χ x) = ψ x)
    (hm : ∀ x y, ψ ((ring (j + 1 + 1)).mul x y) = E.mul (ψ x) (ψ y)) (h1 : ψ (ring (j + 1 + 1)).one = E.one)
    (h0 : ψ (ring (j + 1 + 1)).zero = E.zero) (hs : sumK E ψ (LL j) = E.zero) (k : Nat)
    (hnt : ∀ i, i < k → sumK E (fun a => pw E (ψ a) (i + 2)) (LL j) = E.zero) (hinv : ∀ x, pw E (ψ x) (k + 1) = ψ (iv j x))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hE : nsm E (k' + 1 + 1) E.one = E.zero) (e : Nat)
    (hfix : ∀ a, pw E (ψ a) ((k' + 1 + 1) ^ e) = ψ a)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (m : Nat) (hqn : (k' + 1 + 1) ^ e = (k + 2) * m + 1)
    (ι : Zp (k' + 1) → S) (hιa : ∀ a b, ι ((ring (k' + 1)).add a b) = E.add (ι a) (ι b))
    (hιm : ∀ a b, ι ((ring (k' + 1)).mul a b) = E.mul (ι a) (ι b)) (hι1 : ι (ring (k' + 1)).one = E.one)
    (hι0 : ι (ring (k' + 1)).zero = E.zero)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (t : Nat) (ht : m = (k' + 1) * t) :
    ψ (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) =
      pw E (φ (AA T j χ k)) m := by
  rw [aa_map T E φ hadd hzero hmul hone j χ ψ hχ k]
  exact NthEis.nth_eis E j hpr ψ hm h1 h0 hs k hnt hinv k' hq hE e hfix hQ m hqn ι hιa hιm hι1 hι0 hp t ht

end EisBridge

#print axioms EisBridge.j2_congr
#print axioms EisBridge.jpr_congr
#print axioms EisBridge.aa_map
#print axioms EisBridge.a_primary
#print axioms EisBridge.a_eis

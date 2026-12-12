/-
  lang/LGLHT — matching the Hodge–Tate weights of ρ with the weight λ of π (item P2d-6 of the LGL model table),
  on lang/RegAlg and lang/HodgeTate (F = ℚ, one infinite place, one place above ℓ).
  RegAlg hides λ behind ∃; RegAlgL exposes it (RegAlg = ∃ λ, RegAlgL λ, by definition).
  Convention fixed by one reference: Barnet-Lamb–Gee–Geraghty–Taylor, "Potential automorphy and change of weight",
  Ann. of Math. 179 (2014), arXiv 1010.2561 (BLGGT): notation section, HT_τ(ε_l) = {−1}; §2.1, π has weight a when
  π_∞ has the infinitesimal character of Ξ_a^∨; Theorem 2.1.1(3), HT_τ(r_l(π)) = {a_(τ,1) + n − 1, …, a_(τ,n)};
  Artin map sends uniformisers to geometric Frobenius, local correspondence rec(π_v ⊗ |det|^((1−n)/2)).
  That r_l(π) is the cohomological (H¹) side, so that ρ below is its dual, is not stated there; it is inferred from
  the geometric-Frobenius normalisation.
  This chain uses the other side throughout: Frobenius elements are arithmetic (OrdPrime.FrobO: x ↦ x^(Nv)), the
  characteristic polynomial is Σ (−1)^i p^(i(i−1)/2) t_i X^(n−i) with unnormalised Hecke eigenvalues, λ is the
  highest weight of V_λ with the infinitesimal character of π_∞ (RegAlg), and the n = 1 check is |·|^(−w) ↔ χ_cyc^w.
  So ρ = r_(ℓ,ι)(π)^∨ (the Tate-module side) and λ = (−a_n, …, −a_1), hence
      HT(ρ) = {−(a_i + n − i)} = {λ_j + 1 − j : j = 1 … n}.
  Checks: n = 1, λ = (−w): weight −w = that of χ_cyc^w. n = 2, the weight-2 form of 11a (λ = (0, 0): Casimir as on
  constants): ρ = V_ℓ E (arithmetic Frobenius polynomial X² − a_p X + p, as for the 5-torsion in G4), whose weights
  are {0, −1} (det = χ_cyc, and the rational 5-torsion point gives weight 0); htInt 2 [0, 0] = [0, −1]. In BLGGT's
  normalisation the same form has a = (0, 0) and r(π) = H¹(E) with weights {1, 0} = {a_i + n − i}.
    RegAlgL F n φ λ         RegAlg with λ given
    regAlg_of               RegAlgL → RegAlg
    htInt n λ               [λ_j + 1 − j] as integers
    HTMatch ρ λ             ρ has Hodge–Tate weights htInt n λ at every place above ℓ (de Rham included)
    ht_n1, ht_11a           the two checks above
  Lean 4 core plus lang/RegAlg, lang/HodgeTate; definitions and theorems, no axioms.
-/
import lang.RegAlg
import lang.HodgeTate

namespace LGLHT

open NumField AdeleQ AutForm Cusp RegAlg GalRepW AlgClos HodgeTate

/-- RegAlg with the weight λ given. -/
def RegAlgL (F : NF) (n : Nat) (φ : MatA → Cq) (lam : List Int) : Prop :=
  degZ F.f = 1 ∧ Exists fun D : List MatX → MatA → Cq => DerivFam F n φ D ∧
    lam.length = n ∧ Dominant lam ∧
      ∀ k g, 1 ≤ k → k ≤ n → InGL F n g →
        CqEq (gelfandAct D n k g) (cScale (serCoef (hcParams n lam) n k) (φ g))

theorem regAlg_of (F : NF) (n : Nat) (φ : MatA → Cq) (lam : List Int) (h : RegAlgL F n φ lam) : RegAlg F n φ :=
  ⟨h.1, h.2.elim fun D hD => ⟨D, hD.1, lam, hD.2.1, hD.2.2.1, hD.2.2.2⟩⟩

/-- the integers λ_j + 1 − j (j = 1 … n; index i = j − 1 below). -/
def htInt (n : Nat) (lam : List Int) : List Int :=
  (List.range n).map (fun i => nthD 0 lam i - Int.ofNat i)

theorem ht_n1 : htInt 1 [-3] = [-3] := rfl

theorem ht_11a : htInt 2 [0, 0] = [0, -1] := rfl

/-- **the Hodge–Tate weights of ρ are λ_j + 1 − j** at the place above ℓ, for every coefficient embedding. -/
def HTMatch {F : NF} {ℓ n : Nat} {hc : ZP} (ρ : GalRepW F ℓ n hc) (lam : List Int) : Prop :=
  HTWeightsW ρ (fun _ _ _ => htInt n lam)

end LGLHT

#print axioms LGLHT.RegAlgL
#print axioms LGLHT.regAlg_of
#print axioms LGLHT.htInt
#print axioms LGLHT.ht_n1
#print axioms LGLHT.ht_11a
#print axioms LGLHT.HTMatch

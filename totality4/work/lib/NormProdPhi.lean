/-
  lib/NormProdPhi.lean — T46 shared library (G1637): in a ring without zero divisors (1 ≠ 0) with ζ of order ℓ = n + 2,
  the image of the norm of A ∈ ℤ[ζ_ℓ] is the product of the ℓ − 1 conjugate reductions:
  castZ N(A) = Π_{j=1}^{ℓ−1} A(ζ^j).

    norm_prod_phi     castZ (nP A) = Π_{j≤n} redP (ζ^(j+1)) A
    norm_prod_ff      the same in the residue fields of LibPhiRed.redP_ex
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormProd
import lib.PhiRoots
import lib.NormPhi

namespace LibNormProdPhi
open DetChain LibRing LibTPoly LibPhiRed LibNormPhi LibVandEval

/-- **castZ N(A) = Π_{j=1}^{ℓ−1} A(ζ^j).** -/
theorem norm_prod_phi {R : Type} (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero) (n : Nat) (hn : 1 ≤ n) (ζ : R)
    (hζ : pw K ζ (n + 2) = K.one) (ho : ∀ i, 0 < i → i < n + 2 → pw K ζ i ≠ K.one) (A : TP Int n) :
    castZ K (nP n A) = pF K (fun j => redP K n (pw K ζ (j + 1)) A) (n + 1) :=
  LibNormProd.norm_prod LibInt.intR K (castZ K) (LibHeckeHom.castZ_hom K) n (phig n) (phig_supp n)
    (fun j => pw K ζ (j + 1)) (fun j hj => LibPhiRoots.roots_phi K n ζ hζ ho hK j hj) hK h10
    (LibPhiRoots.roots_dist K n ζ hζ ho) hn A

/-- **Residue fields of characteristic p (p odd, ℓ ≠ p prime): castZ N(A) = Π_j A(ζ^j).** -/
theorem norm_prod_ff (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m)) (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))
    (hne : n + 2 ≠ LibEulerCrit.k m + 1) :
    ∃ T : Type, ∃ G : LibKumTower.FFData T, G.p1 = LibEulerCrit.k m ∧ ∃ ζ : T, pw G.K ζ (n + 2) = G.K.one ∧
      (∀ i, 0 < i → i < n + 2 → pw G.K ζ i ≠ G.K.one) ∧
      ∀ A : TP Int n, castZ G.K (nP n A) = pF G.K (fun j => redP G.K n (pw G.K ζ (j + 1)) A) (n + 1) := by
  obtain ⟨T, G, hpG, ζ, h1, h2, _⟩ := redP_ex m hp n hl hne
  exact ⟨T, G, hpG, ζ, h1, h2, fun A => norm_prod_phi G.K G.nozd G.one_ne n hn ζ h1 h2 A⟩

end LibNormProdPhi

#print axioms LibNormProdPhi.norm_prod_phi
#print axioms LibNormProdPhi.norm_prod_ff

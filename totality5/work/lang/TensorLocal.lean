/-
  lang/TensorLocal — T43, cycle 94 (functoriality, local, unramified): the tensor product GL2 × GL2 → GL4.

  The L-homomorphism (g, h) ↦ g ⊗ h sends Satake data (α, β), (γ, δ) to (αγ, αδ, βγ, βδ). With t₁ = α + β, d₁ = αβ,
  t₂ = γ + δ, d₂ = γδ its Satake polynomial is
      Π (1 − λX) = 1 − t₁t₂ X + (d₂t₁² + d₁t₂² − 2d₁d₂) X² − d₁d₂t₁t₂ X³ + d₁²d₂² X⁴,
  a function of the two GL2 eigen-systems at p alone:
    cT              the polynomial in (t₁, d₁, t₂, d₂)
    tensor_poly     cf [αγ, αδ, βγ, βδ] = cT (t₁, d₁, t₂, d₂)
    tensor_lift     the GL4 eigen-system h_k(αγ, αδ, βγ, βδ) is the unique solution of conv (cT) h = δ  — local
                    Rankin–Selberg functoriality at unramified p (the local factor of L(s, π × π'))
  Checked first on 200 random integer quadruples (α, β, γ, δ).

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Sym2Local
import lib.RingTac

namespace TensorLocal

open GLnLocal

variable {R : Type} (K : DetChain.CRing R)

def cT (t₁ d₁ t₂ d₂ : R) : Nat → R
  | 0 => K.one
  | 1 => K.neg (K.mul t₁ t₂)
  | 2 => K.add (K.add (K.mul d₂ (K.mul t₁ t₁)) (K.mul d₁ (K.mul t₂ t₂))) (K.neg (K.add (K.mul d₁ d₂) (K.mul d₁ d₂)))
  | 3 => K.neg (K.mul (K.mul d₁ d₂) (K.mul t₁ t₂))
  | 4 => K.mul (K.mul d₁ d₁) (K.mul d₂ d₂)
  | _ + 5 => K.zero

/-- **The tensor-product Satake polynomial depends only on the two GL2 data.** -/
theorem tensor_poly (α β γ δ : R) : ∀ k,
    cf K [K.mul α γ, K.mul α δ, K.mul β γ, K.mul β δ] k = cT K (K.add α β) (K.mul α β) (K.add γ δ) (K.mul γ δ) k
  | 0 => by
    show K.one = K.one
    lib_ring
  | 1 => by
    show K.add (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.one)))) (K.neg (K.mul (K.mul β γ) (K.one)))) (K.neg (K.mul (K.mul α δ) (K.one)))) (K.neg (K.mul (K.mul α γ) (K.one))) = K.neg (K.mul (K.add α β) (K.add γ δ))
    lib_ring
  | 2 => by
    show K.add (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.one))))))) (K.neg (K.mul (K.mul α δ) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.one)))) (K.neg (K.mul (K.mul β γ) (K.one))))))) (K.neg (K.mul (K.mul α γ) (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.one)))) (K.neg (K.mul (K.mul β γ) (K.one)))) (K.neg (K.mul (K.mul α δ) (K.one)))))) = K.add (K.add (K.mul (K.mul γ δ) (K.mul (K.add α β) (K.add α β))) (K.mul (K.mul α β) (K.mul (K.add γ δ) (K.add γ δ)))) (K.neg (K.add (K.mul (K.mul α β) (K.mul γ δ)) (K.mul (K.mul α β) (K.mul γ δ))))
    lib_ring
  | 3 => by
    show K.add (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero))))))) (K.neg (K.mul (K.mul α δ) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.one)))))))))) (K.neg (K.mul (K.mul α γ) (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.one))))))) (K.neg (K.mul (K.mul α δ) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.one)))) (K.neg (K.mul (K.mul β γ) (K.one))))))))) = K.neg (K.mul (K.mul (K.mul α β) (K.mul γ δ)) (K.mul (K.add α β) (K.add γ δ)))
    lib_ring
  | 4 => by
    show K.add (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero))))))) (K.neg (K.mul (K.mul α δ) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))))))))) (K.neg (K.mul (K.mul α γ) (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero))))))) (K.neg (K.mul (K.mul α δ) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.one)))))))))))) = K.mul (K.mul (K.mul α β) (K.mul α β)) (K.mul (K.mul γ δ) (K.mul γ δ))
    lib_ring
  | k + 5 => by
    show K.add (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero))))))) (K.neg (K.mul (K.mul α δ) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))))))))) (K.neg (K.mul (K.mul α γ) (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero))))))) (K.neg (K.mul (K.mul α δ) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))) (K.neg (K.mul (K.mul β γ) (K.add (K.zero) (K.neg (K.mul (K.mul β δ) (K.zero)))))))))))) = K.zero
    lib_ring

/-- **Local GL2 × GL2 → GL4 functoriality.** -/
theorem tensor_lift (α β γ δ : R) (g : Nat → R)
    (hg : ∀ k, conv K (cT K (K.add α β) (K.mul α β) (K.add γ δ) (K.mul γ δ)) g k = delta K k) :
    ∀ k, hk K [K.mul α γ, K.mul α δ, K.mul β γ, K.mul β δ] k = g k := fun k =>
  conv_unique K (cT K (K.add α β) (K.mul α β) (K.add γ δ) (K.mul γ δ)) _ g rfl
    (fun j => (conv_ext_left K _ _ _ (fun i => (tensor_poly K α β γ δ i).symm) j).trans
      (conv_cf_hk K [K.mul α γ, K.mul α δ, K.mul β γ, K.mul β δ] j)) hg k k (Nat.le_refl k)

end TensorLocal

#print axioms TensorLocal.tensor_poly
#print axioms TensorLocal.tensor_lift

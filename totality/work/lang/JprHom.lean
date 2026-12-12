/-
  lang/JprHom — T49 (general ℓ): **Jacobi sums and their products commute with ring maps**.
  For a ring map φ : E → F and ψ : 𝔽_p → E,
    sumK_congr   pointwise equal summands give equal sums (no function extensionality)
    j2_map       φ J(χ, μ) = J(φ∘χ, φ∘μ)
    jpr_map      φ (∏_(i ≤ k) J(ψ^i, ψ)) = ∏_(i ≤ k) J((φ∘ψ)^i, φ∘ψ)
    a_map        φ (∏ J(ψ^i, ψ)·ψ(ι(−1))) = ∏ J((φ∘ψ)^i, φ∘ψ)·(φ∘ψ)(ι(−1))
  so the element A of the residue criterion (NthRecipPow, NthEis) and of the primary normalisation (PrimA) are images of
  one element of any ring through which the character factors.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.GaussPowN

namespace JprHom

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable {S F : Type} (E : CRing S) (K : CRing F) (φ : S → F) (j : Nat)

theorem sumK_congr {A : Type} (f g : A → F) (h : ∀ a, f a = g a) : ∀ l : List A, sumK K f l = sumK K g l
  | [] => rfl
  | a :: l => by
    show K.add (f a) (sumK K f l) = K.add (g a) (sumK K g l)
    rw [h a, sumK_congr f g h l]

theorem map_sum {A : Type} (hadd : ∀ a b, φ (E.add a b) = K.add (φ a) (φ b)) (hzero : φ E.zero = K.zero) (f : A → S) :
    ∀ l : List A, φ (sumK E f l) = sumK K (fun a => φ (f a)) l
  | [] => hzero
  | a :: l => by
    show φ (E.add (f a) (sumK E f l)) = K.add (φ (f a)) (sumK K (fun a => φ (f a)) l)
    rw [hadd, map_sum hadd hzero f l]

theorem map_pw (hmul : ∀ a b, φ (E.mul a b) = K.mul (φ a) (φ b)) (hone : φ E.one = K.one) (a : S) :
    ∀ k, φ (pw E a k) = pw K (φ a) k
  | 0 => hone
  | k + 1 => by
    show φ (E.mul (pw E a k) a) = K.mul (pw K (φ a) k) (φ a)
    rw [hmul, map_pw hmul hone a k]

/-- **φ J(χ, μ) = J(φ∘χ, φ∘μ)**. -/
theorem j2_map (hadd : ∀ a b, φ (E.add a b) = K.add (φ a) (φ b)) (hzero : φ E.zero = K.zero)
    (hmul : ∀ a b, φ (E.mul a b) = K.mul (φ a) (φ b)) (χ μ : Zp (j + 1 + 1) → S) :
    φ (J2 E j χ μ) = J2 K j (fun x => φ (χ x)) (fun x => φ (μ x)) := by
  show φ (sumK E (fun t => E.mul (χ t) (μ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)))) (LL j)) =
    sumK K (fun t => K.mul (φ (χ t)) (φ (μ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t))))) (LL j)
  rw [map_sum E K φ hadd hzero]
  exact sumK_congr K _ _ (fun t => hmul _ _) (LL j)

/-- **φ (∏_(i ≤ k) J(ψ^i, ψ)) = ∏_(i ≤ k) J((φ∘ψ)^i, φ∘ψ)**. -/
theorem jpr_map (hadd : ∀ a b, φ (E.add a b) = K.add (φ a) (φ b)) (hzero : φ E.zero = K.zero)
    (hmul : ∀ a b, φ (E.mul a b) = K.mul (φ a) (φ b)) (hone : φ E.one = K.one) (ψ : Zp (j + 1 + 1) → S) :
    ∀ k, φ (jpr E j ψ k) = jpr K j (fun x => φ (ψ x)) k
  | 0 => hone
  | k + 1 => by
    show φ (E.mul (jpr E j ψ k) (J2 E j (psp E j ψ (k + 1)) ψ)) =
      K.mul (jpr K j (fun x => φ (ψ x)) k) (J2 K j (psp K j (fun x => φ (ψ x)) (k + 1)) (fun x => φ (ψ x)))
    rw [hmul, jpr_map hadd hzero hmul hone ψ k, j2_map E K φ j hadd hzero hmul]
    show K.mul (jpr K j (fun x => φ (ψ x)) k)
        (sumK K (fun t => K.mul (φ (pw E (ψ t) (k + 1))) (φ (ψ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t))))) (LL j)) =
      K.mul (jpr K j (fun x => φ (ψ x)) k)
        (sumK K (fun t => K.mul (pw K (φ (ψ t)) (k + 1)) (φ (ψ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t))))) (LL j))
    exact congrArg (K.mul (jpr K j (fun x => φ (ψ x)) k)) (sumK_congr K _ _ (fun t =>
      congrArg (fun z => K.mul z (φ (ψ ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg t)))))
        (map_pw E K φ hmul hone (ψ t) (k + 1))) (LL j))

/-- **the residue-criterion element maps to the residue-criterion element**. -/
theorem a_map (hadd : ∀ a b, φ (E.add a b) = K.add (φ a) (φ b)) (hzero : φ E.zero = K.zero)
    (hmul : ∀ a b, φ (E.mul a b) = K.mul (φ a) (φ b)) (hone : φ E.one = K.one) (ψ : Zp (j + 1 + 1) → S) (k : Nat) :
    φ (E.mul (jpr E j ψ k) (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) =
      K.mul (jpr K j (fun x => φ (ψ x)) k) (φ (ψ (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) := by
  rw [hmul, jpr_map E K φ j hadd hzero hmul hone ψ k]

end JprHom

#print axioms JprHom.sumK_congr
#print axioms JprHom.map_sum
#print axioms JprHom.map_pw
#print axioms JprHom.j2_map
#print axioms JprHom.jpr_map
#print axioms JprHom.a_map

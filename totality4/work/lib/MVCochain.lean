/-
  lib/MVCochain.lean — T46 shared library: gluing simplicial cochains on a union of subcomplexes (the middle of the
  Mayer–Vietoris sequence, agent1 SC S4). A, B are Boolean predicates on ordered simplices closed under faces;
  φ_A, φ_B agree on A ∩ B; glue σ = φ_A σ if A σ, else φ_B σ.
    glue_A, glue_B     glue = φ_A on A and glue = φ_B on B
    glue_cob_A         δ(glue) = δφ_A on A
    glue_cob_B         δ(glue) = δφ_B on B
    glue_cocycle       φ_A cocycle on A, φ_B cocycle on B ⇒ glue cocycle on A ∪ B
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.SimpCob

namespace LibMVCochain
open DetChain LibRing LibSum SimpCup SimpCob

variable {R : Type} (K : CRing R)

def glue (A : List Nat → Bool) (φA φB : List Nat → R) : List Nat → R := fun σ => cond (A σ) (φA σ) (φB σ)

section
variable (A B : List Nat → Bool) (hA : ∀ σ i, A σ = true → A (del σ i) = true)
  (hB : ∀ σ i, B σ = true → B (del σ i) = true) (φA φB : List Nat → R)
  (hAB : ∀ σ, A σ = true → B σ = true → φA σ = φB σ)

theorem glue_A (σ : List Nat) (h : A σ = true) : glue A φA φB σ = φA σ := by
  show cond (A σ) (φA σ) (φB σ) = φA σ
  rw [h]; rfl

include hAB in
theorem glue_B (σ : List Nat) (h : B σ = true) : glue A φA φB σ = φB σ := by
  show cond (A σ) (φA σ) (φB σ) = φB σ
  cases hσ : A σ with
  | false => rfl
  | true => exact hAB σ hσ h

include hA in
theorem glue_cob_A (n : Nat) (σ : List Nat) (h : A σ = true) : cob K n (glue A φA φB) σ = cob K n φA σ :=
  sum_ext_lt K _ _ (n + 1) (fun i _ => by
    show K.mul (sg K i) (glue A φA φB (del σ i)) = K.mul (sg K i) (φA (del σ i))
    rw [glue_A A φA φB _ (hA σ i h)])

include hB hAB in
theorem glue_cob_B (n : Nat) (σ : List Nat) (h : B σ = true) : cob K n (glue A φA φB) σ = cob K n φB σ :=
  sum_ext_lt K _ _ (n + 1) (fun i _ => by
    show K.mul (sg K i) (glue A φA φB (del σ i)) = K.mul (sg K i) (φB (del σ i))
    rw [glue_B A B φA φB hAB _ (hB σ i h)])

include hA hB hAB in
/-- **Gluing cocycles.** -/
theorem glue_cocycle (n : Nat) (cA : ∀ σ, A σ = true → cob K n φA σ = K.zero)
    (cB : ∀ σ, B σ = true → cob K n φB σ = K.zero) (σ : List Nat) (h : A σ = true ∨ B σ = true) :
    cob K n (glue A φA φB) σ = K.zero := by
  cases h with
  | inl h => rw [glue_cob_A K A hA φA φB n σ h]; exact cA σ h
  | inr h => rw [glue_cob_B K A B hB φA φB hAB n σ h]; exact cB σ h

end
end LibMVCochain

#print axioms LibMVCochain.glue_A
#print axioms LibMVCochain.glue_B
#print axioms LibMVCochain.glue_cob_A
#print axioms LibMVCochain.glue_cob_B
#print axioms LibMVCochain.glue_cocycle

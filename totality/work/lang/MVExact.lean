/-
  lang/MVExact — Mayer–Vietoris exactness at H(A) ⊕ H(B) for simplicial cochains (SC_MAP step S4d, Poincaré duality
  by Mayer–Vietoris induction). For closed complexes A, B and cocycles φ on A, ψ on B whose difference on A ∩ B is
  a coboundary, φ = ψ + δχ on A ∩ B, there is a cocycle Φ on A ∪ B with Φ = φ on A and Φ = ψ + δχ′ on B
  (mv_exact): χ′ is χ extended by zero off A ∩ B (ext0), whose coboundary agrees with δχ on A ∩ B because A ∩ B is
  closed under faces, ψ + δχ′ is still a cocycle on B (δδ = 0, lib/SimpCobCob), and lang/MVGlue glues.
    inter, and_tt', and_l', and_r', inter_closed, cob_add, ext0, ext0_on, cob_ext0, mv_exact
  Lean 4 core plus lang/MVGlue and lib/SimpCobCob; proofs by hand (lib_ring), no axioms.
-/
import lang.MVGlue
import lib.SimpCobCob

namespace MVExact

open DetChain LibSum SimpCob MVGlue

/-- the intersection of two complexes. -/
def inter (A B : List Nat → Bool) : List Nat → Bool := fun σ => A σ && B σ

theorem and_tt' : ∀ a b : Bool, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, h, _ => Bool.noConfusion h
  | true, false, _, h => Bool.noConfusion h

theorem and_l' : ∀ a b : Bool, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => h

theorem and_r' : ∀ a b : Bool, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

theorem inter_closed (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) : Closed (inter A B) :=
  fun σ i h => and_tt' _ _ (hA σ i (and_l' _ _ h)) (hB σ i (and_r' _ _ h))

section
variable {R : Type} (K : CRing R)

/-- δ is additive. -/
theorem cob_add (n : Nat) (φ ψ : List Nat → R) (τ : List Nat) :
    cob K n (fun σ => K.add (φ σ) (ψ σ)) τ = K.add (cob K n φ τ) (cob K n ψ τ) := by
  show sum (toSemi K) (fun i => K.mul (sg K i) (K.add (φ (del τ i)) (ψ (del τ i)))) (rng (n + 1))
    = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (φ (del τ i))) (rng (n + 1)))
      (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del τ i))) (rng (n + 1)))
  exact (sum_ext (toSemi K) _ (fun i => K.add (K.mul (sg K i) (φ (del τ i))) (K.mul (sg K i) (ψ (del τ i))))
    (fun i => K.distrib _ _ _) _).trans
    (sum_add (toSemi K) (fun i => K.mul (sg K i) (φ (del τ i))) (fun i => K.mul (sg K i) (ψ (del τ i))) _)

/-- χ extended by zero off C. -/
def ext0 (C : List Nat → Bool) (χ : List Nat → R) : List Nat → R := fun σ => cond (C σ) (χ σ) K.zero

theorem ext0_on (C : List Nat → Bool) (χ : List Nat → R) (σ : List Nat) (h : C σ = true) : ext0 K C χ σ = χ σ := by
  show cond (C σ) (χ σ) K.zero = χ σ
  rw [h]
  rfl

/-- on a closed C, δ(ext0 χ) = δχ. -/
theorem cob_ext0 (C : List Nat → Bool) (hC : Closed C) (n : Nat) (χ : List Nat → R) (τ : List Nat) (h : C τ = true) :
    cob K n (ext0 K C χ) τ = cob K n χ τ :=
  cob_on K n _ _ τ (fun i => ext0_on K C χ _ (hC τ i h))

/-- **Mayer–Vietoris exactness at H(A) ⊕ H(B).** -/
theorem mv_exact (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (n : Nat) (φ ψ χ : List Nat → R)
    (hφ : CocOn K A (n + 1) φ) (hψ : CocOn K B (n + 1) ψ)
    (hd : ∀ σ, A σ = true → B σ = true → φ σ = K.add (ψ σ) (cob K n χ σ)) :
    Exists fun Φ : List Nat → R => CocOn K (union A B) (n + 1) Φ ∧ (∀ σ, A σ = true → Φ σ = φ σ) ∧
      Exists fun χ' : List Nat → R => ∀ σ, B σ = true → Φ σ = K.add (ψ σ) (cob K n χ' σ) := by
  have hψ' : CocOn K B (n + 1) (fun σ => K.add (ψ σ) (cob K n (ext0 K (inter A B) χ) σ)) := fun τ hτ => by
    rw [cob_add K (n + 1) ψ (cob K n (ext0 K (inter A B) χ)) τ, hψ τ hτ, LibSimpCobCob.cob_cob]
    exact K.zero_add _
  have hag : ∀ σ, A σ = true → B σ = true → φ σ = K.add (ψ σ) (cob K n (ext0 K (inter A B) χ) σ) :=
    fun σ ha hb => by
      rw [cob_ext0 K (inter A B) (inter_closed A B hA hB) n χ σ (and_tt' _ _ ha hb)]
      exact hd σ ha hb
  refine ⟨glue A φ (fun σ => K.add (ψ σ) (cob K n (ext0 K (inter A B) χ) σ)),
    glue_cocycle K A B hA hB (n + 1) _ _ hag hφ hψ', fun σ h => glue_left A _ _ σ h,
    ext0 K (inter A B) χ, fun σ h => glue_right A B _ _ hag σ h⟩

end

end MVExact

#print axioms MVExact.inter
#print axioms MVExact.and_tt'
#print axioms MVExact.and_l'
#print axioms MVExact.and_r'
#print axioms MVExact.inter_closed
#print axioms MVExact.cob_add
#print axioms MVExact.ext0
#print axioms MVExact.ext0_on
#print axioms MVExact.cob_ext0
#print axioms MVExact.mv_exact

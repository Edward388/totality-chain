/-
  ym/ThetaPlane — T45C-g7d step 2b: a substitution θ = F[s] that fixes the variables of the plane parts maps
  Σ_j a_j b_j to Σ_j a_j θb_j, and θb depends only on the links on which the images s v of the variables of b
  depend.  These are the hypotheses hFθ and hB' of SwapTheta.site_gen for the lattice reflection.
    subst_mul, subst_sumP   substitution is multiplicative and additive (values)
    subst_fix               s v ≡ v on the variables of a ⇒ a[s] ≡ a
    theta_split             F ≡ Σ a_j b_j, s fixes the a_j ⇒ F[s] ≡ Σ a_j b_j[s]
    dep_subst               every s v (v a variable of b) depends only on S ⇒ b[s] depends only on S
  Lean 4 core only, no axioms.
-/
import ym.SwapVal

namespace ThetaPlane

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI SiteRP StarB0 ThetaVal SwapVal

theorem subst_mul (s : Nat → MP) (A B : MP) : PEq (subst s (mpMul A B)) (mpMul (subst s A) (subst s B)) := fun ρ => by
  rw [evP_subst, evP_mul, evP_mul, evP_subst, evP_subst]

theorem subst_sumP {A : Type} (s : Nat → MP) (f : A → MP) : ∀ l : List A, PEq (subst s (sumP f l)) (sumP (fun a => subst s (f a)) l)
  | [] => fun ρ => by rw [evP_subst]; rfl
  | a :: l => fun ρ => by
    show evP ρ (subst s (mpAdd (f a) (sumP f l))) = evP ρ (mpAdd (subst s (f a)) (sumP (fun a => subst s (f a)) l))
    rw [evP_subst, evP_add, evP_add, ← evP_subst ρ s (f a), ← evP_subst ρ s (sumP f l), subst_sumP s f l ρ]

theorem subst_fix (s : Nat → MP) (a : MP) (h : ∀ t, t ∈ a → ∀ v, v ∈ t.2 → PEq (s v) (mpV v)) : PEq (subst s a) a := fun ρ => by
  rw [evP_subst]
  exact BlkDep.evP_on _ _ a (fun t ht v hv => by rw [h t ht v hv ρ, evP_V])

/-- **θ of Σ a_j b_j with θ fixing the plane parts** -/
theorem theta_split (s : Nat → MP) (F : MP) (D : List (MP × MP)) (hF : PEq F (sumP (fun d => mpMul d.1 d.2) D))
    (hfix : ∀ d, d ∈ D → ∀ t, t ∈ d.1 → ∀ v, v ∈ t.2 → PEq (s v) (mpV v)) :
    PEq (subst s F) (sumP (fun d => mpMul d.1 (subst s d.2)) D) := fun ρ => by
  rw [subst_peq s _ _ hF ρ, subst_sumP s _ D ρ]
  have e : ∀ l : List (MP × MP), (∀ d, d ∈ l → ∀ t, t ∈ d.1 → ∀ v, v ∈ t.2 → PEq (s v) (mpV v)) →
      evP ρ (sumP (fun d => subst s (mpMul d.1 d.2)) l) = evP ρ (sumP (fun d => mpMul d.1 (subst s d.2)) l) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons d l ih =>
      intro hl
      show evP ρ (mpAdd (subst s (mpMul d.1 d.2)) _) = evP ρ (mpAdd (mpMul d.1 (subst s d.2)) _)
      rw [evP_add, evP_add, subst_mul s d.1 d.2 ρ, evP_mul, evP_mul,
        subst_fix s d.1 (hl d (List.Mem.head _)) ρ, ih (fun d' hd' => hl d' (List.Mem.tail _ hd'))]
  exact e D hfix

/-- **dependence of a substituted polynomial** -/
theorem dep_subst (N n : Nat) (S : List Bool) (s : Nat → MP) (b : MP)
    (h : ∀ t, t ∈ b → ∀ v, v ∈ t.2 → depOnN n S (evC N (s v))) : depOnN n S (evC N (subst s b)) :=
  fun c c' hc hc' a => by
    show evP _ (subst s b) = evP _ (subst s b)
    rw [evP_subst, evP_subst]
    exact BlkDep.evP_on _ _ b (fun t ht v hv => h t ht v hv c c' hc hc' a)

end ThetaPlane

#print axioms ThetaPlane.subst_mul
#print axioms ThetaPlane.subst_sumP
#print axioms ThetaPlane.subst_fix
#print axioms ThetaPlane.theta_split
#print axioms ThetaPlane.dep_subst

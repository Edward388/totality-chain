/-
  T96b, the effective topos, part 11. found/Eff11 — the power object is a
  power object: pulling membership back along χ_R gives R
  (R(b, x) ⊣⊢ ∃φ. χ_R(b, φ) ∧ x ∈ φ), and any arrow with this property is
  equal to χ_R. With Eff5–Eff10: the realizability category over any PCA
  has finite limits and power objects — it is a topos (in the form with
  morphisms up to equality of functional relations).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Eff10

namespace Found

namespace Eff

variable {P : PCA}

section U

variable {B A : Obj P}

/-- the relation obtained by pulling membership back along an arrow into PA -/
def pbR (χ : Fn B (powO A)) : B.X × A.X → Pr P :=
  exP (andP (fun q : (B.X × A.X) × (A.X → Pr P) => χ.F q.1.1 q.2) (memF A (fun q => q.1.2) (fun q => q.2)))

/-- φ(x) from "x ∈ φ" -/
theorem mem_at {Γ : Type} (x : Γ → A.X) (φ : Γ → A.X → Pr P) : Ent (memF A x φ) (fun γ => φ γ (x γ)) :=
  ent_trans (and_r _ _) (and_r _ _)

/-- the instance of an equivalence of predicates at a point, one direction -/
theorem iff_bwd {Γ : Type} (φ ψ : Γ → A.X → Pr P) (x : Γ → A.X) :
    Ent (andP (IffF A φ ψ) (fun γ => ψ γ (x γ))) (fun γ => φ γ (x γ)) :=
  ent_trans (and_i (ent_trans (and_l _ _) (ent_trans (all_elim _ x) (and_r _ _))) (and_r _ _)) (eval_ent _ _)

theorem iff_fwd {Γ : Type} (φ ψ : Γ → A.X → Pr P) (x : Γ → A.X) :
    Ent (andP (IffF A φ ψ) (fun γ => φ γ (x γ))) (fun γ => ψ γ (x γ)) :=
  ent_trans (and_i (ent_trans (and_l _ _) (ent_trans (all_elim _ x) (and_l _ _))) (and_r _ _)) (eval_ent _ _)

/-- strictness of a good predicate at a point -/
theorem good_str {Γ : Type} (φ : Γ → A.X → Pr P) (x : Γ → A.X) :
    Ent (andP (GoodF A φ) (fun γ => φ γ (x γ))) (fun γ => A.E (x γ) (x γ)) :=
  ent_trans (and_i (ent_trans (and_l _ _) (ent_trans (and_l _ _) (all_elim _ x))) (and_r _ _)) (eval_ent _ _)

variable (R : Rel B A)

/-- membership pulled back along χ_R is R -/
theorem chi_pb : Ent (fun p : B.X × A.X => R.R p.1 p.2) (pbR (chiF R)) ∧ Ent (pbR (chiF R)) (fun p : B.X × A.X => R.R p.1 p.2) := by
  constructor
  · refine ex_intro (fun p : B.X × A.X => R.R p.1) ?_
    have ebb : Ent (fun p : B.X × A.X => R.R p.1 p.2) (fun p => B.E p.1 p.1) := ent_trans R.st (and_l _ _)
    have exx : Ent (fun p : B.X × A.X => R.R p.1 p.2) (fun p => A.E p.2 p.2) := ent_trans R.st (and_r _ _)
    have gR : Ent (fun p : B.X × A.X => R.R p.1 p.2) (GoodF A (fun p => R.R p.1)) := ent_trans ebb (goodR R (fun p : B.X × A.X => p.1))
    exact ent_trans (and_i (and_i ebb (and_i gR (and_i gR (iff_refl A _ (fun p : B.X × A.X => R.R p.1))))) (and_i exx (and_i gR (ent_refl _))))
      (ent_of (fun _ _ h => h))
  · refine ex_elim ?_
    let L := andP (andP (fun q : (B.X × A.X) × (A.X → Pr P) => B.E q.1.1 q.1.1) (EPF A (fun q => R.R q.1.1) (fun q => q.2)))
      (memF A (fun q : (B.X × A.X) × (A.X → Pr P) => q.1.2) (fun q => q.2))
    have h : Ent (andP (fun q : (B.X × A.X) × (A.X → Pr P) => (chiF R).F q.1.1 q.2) (memF A (fun q => q.1.2) (fun q => q.2))) L :=
      ent_of (fun _ _ h => h)
    exact ent_trans h (ent_trans (and_i (ent_trans (and_l _ _) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_r _ _))))
      (ent_trans (and_r _ _) (mem_at _ _))) (iff_bwd _ _ (fun q : (B.X × A.X) × (A.X → Pr P) => q.1.2)))

/-- an arrow pulling membership back to R is χ_R -/
theorem chi_uniq (χ : Fn B (powO A)) (h1 : Ent (fun p : B.X × A.X => R.R p.1 p.2) (pbR χ))
    (h2 : Ent (pbR χ) (fun p : B.X × A.X => R.R p.1 p.2)) : FEq χ (chiF R) := by
  -- χ(b, φ) ⊢ χ_R(b, φ)
  have fwd : Ent (fun p : B.X × (A.X → Pr P) => χ.F p.1 p.2) (fun p => (chiF R).F p.1 p.2) := by
    have ebb : Ent (fun p : B.X × (A.X → Pr P) => χ.F p.1 p.2) (fun p => B.E p.1 p.1) := ent_trans χ.st (and_l _ _)
    have gφ : Ent (fun p : B.X × (A.X → Pr P) => χ.F p.1 p.2) (GoodF A (fun p => p.2)) :=
      ent_trans χ.st (ent_trans (and_r _ _) (ent_trans (pE_un (fun p : B.X × (A.X → Pr P) => p.2) (fun p => p.2)) (and_l _ _)))
    -- the equivalence R(b, -) ⇔ φ, pointwise
    have iff : Ent (fun p : B.X × (A.X → Pr P) => χ.F p.1 p.2) (IffF A (fun p => R.R p.1) (fun p => p.2)) := by
      refine all_intro (and_i (curry ?_) (curry ?_))
      · -- χ(b, φ) ∧ R(b, x) ⊢ φ(x)
        let L := andP (fun r : ((B.X × (A.X → Pr P)) × A.X) × (A.X → Pr P) => χ.F r.1.1.1 r.1.1.2)
          (andP (fun r => χ.F r.1.1.1 r.2) (memF A (fun r => r.1.2) (fun r => r.2)))
        have pull : Ent (andP (fun q : (B.X × (A.X → Pr P)) × A.X => χ.F q.1.1 q.1.2) (fun q => pbR χ (q.1.1, q.2))) (exP L) :=
          ent_of (fun _ _ ⟨a, b, hc, ha, ⟨φ', hb⟩⟩ => ⟨φ', a, b, hc, ha, hb⟩)
        have e : Ent L (fun r => (powO A).E r.2 r.1.1.2) := ent_and2 (ent_trans (and_r _ _) (and_l _ _)) (and_l _ _)
          (ent_re (fun r : ((B.X × (A.X → Pr P)) × A.X) × (A.X → Pr P) => (r.1.1.1, r.2, r.1.1.2)) χ.sv)
        have i : Ent L (IffF A (fun r => r.2) (fun r => r.1.1.2)) :=
          ent_trans e (ent_trans (pE_un (fun r : ((B.X × (A.X → Pr P)) × A.X) × (A.X → Pr P) => r.2) (fun r => r.1.1.2))
            (ent_trans (and_r _ _) (and_r _ _)))
        exact ent_trans (and_i (and_l _ _) (ent_trans (and_r _ _) (ent_re (fun q : (B.X × (A.X → Pr P)) × A.X => (q.1.1, q.2)) h1)))
          (ent_trans pull (ex_elim (ent_trans (and_i i (ent_trans (and_r _ _) (ent_trans (and_r _ _) (mem_at _ _))))
            (iff_fwd _ _ (fun r : ((B.X × (A.X → Pr P)) × A.X) × (A.X → Pr P) => r.1.2)))))
      · -- χ(b, φ) ∧ φ(x) ⊢ R(b, x)
        have gq : Ent (andP (fun q : (B.X × (A.X → Pr P)) × A.X => χ.F q.1.1 q.1.2) (fun q => q.1.2 q.2)) (GoodF A (fun q => q.1.2)) :=
          ent_trans (and_l _ _) (ent_re (fun q : (B.X × (A.X → Pr P)) × A.X => q.1) gφ)
        have exx : Ent (andP (fun q : (B.X × (A.X → Pr P)) × A.X => χ.F q.1.1 q.1.2) (fun q => q.1.2 q.2)) (fun q => A.E q.2 q.2) :=
          ent_trans (and_i gq (and_r _ _)) (good_str _ (fun q : (B.X × (A.X → Pr P)) × A.X => q.2))
        have inm : Ent (andP (fun q : (B.X × (A.X → Pr P)) × A.X => χ.F q.1.1 q.1.2) (fun q => q.1.2 q.2)) (fun q => pbR χ (q.1.1, q.2)) :=
          ex_intro (φ := fun r : ((B.X × (A.X → Pr P)) × A.X) × (A.X → Pr P) =>
              andP (fun r : ((B.X × (A.X → Pr P)) × A.X) × (A.X → Pr P) => χ.F r.1.1.1 r.2) (memF A (fun r => r.1.2) (fun r => r.2)) r)
            (fun q => q.1.2) (ent_trans (and_i (and_l _ _) (and_i exx (and_i gq (and_r _ _)))) (ent_of (fun _ _ h => h)))
        exact ent_trans inm (ent_re (fun q : (B.X × (A.X → Pr P)) × A.X => (q.1.1, q.2)) h2)
    exact ent_trans (and_i ebb (and_i (ent_trans ebb (goodR R (fun p : B.X × (A.X → Pr P) => p.1))) (and_i gφ iff)))
      (un_chi R (fun p : B.X × (A.X → Pr P) => p.1) (fun p => p.2))
  refine ⟨fwd, ?_⟩
  -- χ_R(b, φ) ⊢ χ(b, φ): χ is total, its value is χ_R-related, so equal to φ
  let L := andP (fun r : (B.X × (A.X → Pr P)) × (A.X → Pr P) => (chiF R).F r.1.1 r.1.2) (fun r => χ.F r.1.1 r.2)
  have pull : Ent (fun p : B.X × (A.X → Pr P) => (chiF R).F p.1 p.2) (exP L) :=
    ent_trans (and_i (ent_refl _) (ent_trans (ent_trans (chi_un R (fun p : B.X × (A.X → Pr P) => p.1) (fun p => p.2)) (and_l _ _))
      (ent_re (fun p : B.X × (A.X → Pr P) => p.1) χ.tot)))
      (ent_of (fun _ _ ⟨a, b, hc, ha, ⟨φ', hb⟩⟩ => ⟨φ', a, b, hc, ha, hb⟩))
  have e : Ent L (fun r => (powO A).E r.2 r.1.2) := ent_and2 (ent_trans (and_r _ _) (ent_re (fun r : (B.X × (A.X → Pr P)) × (A.X → Pr P) => (r.1.1, r.2)) fwd))
    (and_l _ _) (ent_re (fun r : (B.X × (A.X → Pr P)) × (A.X → Pr P) => (r.1.1, r.2, r.1.2)) (chiF R).sv)
  have ebb : Ent L (fun r => B.E r.1.1 r.1.1) := ent_trans (and_l _ _)
    (ent_trans (chi_un R (fun r : (B.X × (A.X → Pr P)) × (A.X → Pr P) => r.1.1) (fun r => r.1.2)) (and_l _ _))
  exact ent_trans pull (ex_elim (ent_and2 ebb (and_i (and_r _ _) e)
    (ent_re (fun r : (B.X × (A.X → Pr P)) × (A.X → Pr P) => ((r.1.1, r.1.1), (r.2, r.1.2))) χ.rel)))

end U

end Eff

end Found

#print axioms Found.Eff.iff_bwd
#print axioms Found.Eff.chi_pb
#print axioms Found.Eff.chi_uniq
#print axioms Found.Eff.mem_at
#print axioms Found.Eff.iff_fwd
#print axioms Found.Eff.good_str

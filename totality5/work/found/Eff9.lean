/-
  T96b, the effective topos, part 9. found/Eff9 — the power object PA:
  predicates φ on A that are strict (φ(x) ⊢ E(x, x)) and extensional
  (φ(x) ∧ E(x, x') ⊢ φ(x')), with equality "both good and equivalent";
  membership x ∈ φ. Derived rules for implication and the universal
  quantifier.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Eff8

namespace Found

namespace Eff

variable {P : PCA}

/-! ## derived rules -/

theorem imp_comp {Γ : Type} (φ ψ χ : Γ → Pr P) : Ent (andP (impP φ ψ) (impP ψ χ)) (impP φ χ) :=
  curry (ent_trans (and_i (ent_trans (and_l _ _) (and_r _ _))
    (ent_trans (and_i (ent_trans (and_l _ _) (and_l _ _)) (and_r _ _)) (eval_ent φ ψ))) (eval_ent ψ χ))

theorem imp_id {Γ : Type} (χ φ : Γ → Pr P) : Ent χ (impP φ φ) := curry (and_r _ _)

/-- the instance at the context variable -/
theorem all_at {Γ Y : Type} (φ : Γ × Y → Pr P) : Ent (fun p : Γ × Y => allP φ p.1) φ :=
  ent_trans (ent_of (fun _ _ h => h) : Ent (fun p : Γ × Y => allP φ p.1) (allP (fun q : (Γ × Y) × Y => φ (q.1.1, q.2))))
    (all_elim (fun q : (Γ × Y) × Y => φ (q.1.1, q.2)) (fun p => p.2))

theorem all_mono {Γ Y : Type} {φ ψ : Γ × Y → Pr P} (h : Ent φ ψ) : Ent (allP φ) (allP ψ) :=
  all_intro (ent_trans (all_at φ) h)

theorem all_and {Γ Y : Type} (φ ψ : Γ × Y → Pr P) : Ent (andP (allP φ) (allP ψ)) (allP (andP φ ψ)) :=
  all_intro (and_i (ent_trans (ent_re (fun p : Γ × Y => p.1) (and_l _ _)) (all_at φ))
    (ent_trans (ent_re (fun p : Γ × Y => p.1) (and_r _ _)) (all_at ψ)))

/-! ## good predicates -/

section G

variable (A : Obj P)

def StrF {Γ : Type} (φ : Γ → A.X → Pr P) : Γ → Pr P :=
  allP (impP (fun q : Γ × A.X => φ q.1 q.2) (fun q => A.E q.2 q.2))

def ExtF {Γ : Type} (φ : Γ → A.X → Pr P) : Γ → Pr P :=
  allP (impP (andP (fun q : Γ × (A.X × A.X) => φ q.1 q.2.1) (fun q => A.E q.2.1 q.2.2)) (fun q => φ q.1 q.2.2))

def IffF {Γ : Type} (φ ψ : Γ → A.X → Pr P) : Γ → Pr P :=
  allP (andP (impP (fun q : Γ × A.X => φ q.1 q.2) (fun q => ψ q.1 q.2)) (impP (fun q => ψ q.1 q.2) (fun q => φ q.1 q.2)))

def GoodF {Γ : Type} (φ : Γ → A.X → Pr P) : Γ → Pr P := andP (StrF A φ) (ExtF A φ)

def EPF {Γ : Type} (φ ψ : Γ → A.X → Pr P) : Γ → Pr P := andP (GoodF A φ) (andP (GoodF A ψ) (IffF A φ ψ))

theorem iff_refl {Γ : Type} (χ : Γ → Pr P) (φ : Γ → A.X → Pr P) : Ent χ (IffF A φ φ) :=
  all_intro (and_i (imp_id _ _) (imp_id _ _))

theorem iff_symm {Γ : Type} (φ ψ : Γ → A.X → Pr P) : Ent (IffF A φ ψ) (IffF A ψ φ) := all_mono (and_comm' _ _)

theorem iff_trans {Γ : Type} (φ ψ χ : Γ → A.X → Pr P) : Ent (andP (IffF A φ ψ) (IffF A ψ χ)) (IffF A φ χ) :=
  ent_trans (all_and _ _) (all_mono (and_i
    (ent_trans (and_i (ent_trans (and_l _ _) (and_l _ _)) (ent_trans (and_r _ _) (and_l _ _))) (imp_comp _ _ _))
    (ent_trans (and_i (ent_trans (and_r _ _) (and_r _ _)) (ent_trans (and_l _ _) (and_r _ _))) (imp_comp _ _ _))))

/-- the power object -/
def powO : Obj P where
  X := A.X → Pr P
  E := fun φ ψ => EPF A (fun _ : Unit => φ) (fun _ => ψ) ()
  sym := ent_trans (ent_of (fun _ _ h => h) : Ent (fun p : (A.X → Pr P) × (A.X → Pr P) => EPF A (fun _ : Unit => p.1) (fun _ => p.2) ())
      (EPF A (fun p : (A.X → Pr P) × (A.X → Pr P) => p.1) (fun p => p.2)))
    (ent_trans (and_i (ent_trans (and_r _ _) (and_l _ _)) (and_i (and_l _ _) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (iff_symm A _ _)))))
      (ent_of (fun _ _ h => h)))
  tr := ent_trans (ent_of (fun _ _ h => h) : Ent (andP (fun p : (A.X → Pr P) × (A.X → Pr P) × (A.X → Pr P) =>
        EPF A (fun _ : Unit => p.1) (fun _ => p.2.1) ()) (fun p => EPF A (fun _ : Unit => p.2.1) (fun _ => p.2.2) ()))
      (andP (EPF A (fun p : (A.X → Pr P) × (A.X → Pr P) × (A.X → Pr P) => p.1) (fun p => p.2.1)) (EPF A (fun p => p.2.1) (fun p => p.2.2))))
    (ent_trans (and_i (ent_trans (and_l _ _) (and_l _ _)) (and_i (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_l _ _)))
      (ent_trans (and_i (ent_trans (and_l _ _) (ent_trans (and_r _ _) (and_r _ _))) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_r _ _))))
        (iff_trans A _ _ _)))) (ent_of (fun _ _ h => h)))

/-- membership x ∈ φ -/
def memF {Γ : Type} (x : Γ → A.X) (φ : Γ → A.X → Pr P) : Γ → Pr P :=
  andP (fun γ => A.E (x γ) (x γ)) (andP (GoodF A φ) (fun γ => φ γ (x γ)))

end G

end Eff

end Found

#print axioms Found.Eff.imp_comp
#print axioms Found.Eff.all_mono
#print axioms Found.Eff.iff_trans
#print axioms Found.Eff.powO
#print axioms Found.Eff.imp_id
#print axioms Found.Eff.all_at
#print axioms Found.Eff.all_and
#print axioms Found.Eff.iff_refl
#print axioms Found.Eff.iff_symm

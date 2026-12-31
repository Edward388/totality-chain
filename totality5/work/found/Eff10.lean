/-
  T96b, the effective topos, part 10. found/Eff10 — the classifying arrow
  of a relation: for a strict relational R ⊆ B × A, the arrow
  χ_R : B → PA, χ_R(b, φ) = E(b, b) ∧ "R(b, -) and φ are good and
  equivalent", is a functional relation.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Eff9

namespace Found

namespace Eff

variable {P : PCA}

/-- a relation between B and A: strict and relational -/
structure Rel (B A : Obj P) where
  R : B.X → A.X → Pr P
  st : Ent (fun p : B.X × A.X => R p.1 p.2) (andP (fun p => B.E p.1 p.1) (fun p => A.E p.2 p.2))
  rel : Ent (andP (andP (fun p : (B.X × A.X) × (B.X × A.X) => R p.1.1 p.1.2) (fun p => B.E p.1.1 p.2.1)) (fun p => A.E p.1.2 p.2.2))
    (fun p => R p.2.1 p.2.2)

section C

variable {B A : Obj P} (R : Rel B A)

/-- the sections R(b, -) are good when b exists -/
theorem goodR {Γ : Type} (b : Γ → B.X) : Ent (fun γ => B.E (b γ) (b γ)) (GoodF A (fun γ => R.R (b γ))) := by
  refine and_i (all_intro (curry ?_)) (all_intro (curry ?_))
  · exact ent_trans (and_r _ _) (ent_trans (ent_re (fun q : Γ × A.X => (b q.1, q.2)) R.st) (and_r _ _))
  · exact ent_trans (and_i (and_i (ent_trans (and_r _ _) (and_l _ _)) (and_l _ _)) (ent_trans (and_r _ _) (and_r _ _)))
      (ent_re (fun q : Γ × (A.X × A.X) => ((b q.1, q.2.1), (b q.1, q.2.2))) R.rel)

/-- equal arguments give equivalent sections -/
theorem iffR {Γ : Type} (b b' : Γ → B.X) :
    Ent (fun γ => B.E (b γ) (b' γ)) (IffF A (fun γ => R.R (b γ)) (fun γ => R.R (b' γ))) := by
  refine all_intro (and_i (curry ?_) (curry ?_))
  · exact ent_trans (and_i (and_i (and_r _ _) (and_l _ _))
      (ent_trans (and_r _ _) (ent_trans (ent_re (fun q : Γ × A.X => (b q.1, q.2)) R.st) (and_r _ _))))
      (ent_re (fun q : Γ × A.X => ((b q.1, q.2), (b' q.1, q.2))) R.rel)
  · exact ent_trans (and_i (and_i (and_r _ _) (ent_trans (and_l _ _) (sym' B (fun q : Γ × A.X => b q.1) (fun q => b' q.1))))
      (ent_trans (and_r _ _) (ent_trans (ent_re (fun q : Γ × A.X => (b' q.1, q.2)) R.st) (and_r _ _))))
      (ent_re (fun q : Γ × A.X => ((b' q.1, q.2), (b q.1, q.2))) R.rel)

/-- the classifying relation -/
def chiR (b : B.X) (φ : A.X → Pr P) : Pr P :=
  andP (fun _ : Unit => B.E b b) (EPF A (fun _ : Unit => R.R b) (fun _ => φ)) ()

theorem chi_un {Γ : Type} (b : Γ → B.X) (φ : Γ → A.X → Pr P) :
    Ent (fun γ => chiR R (b γ) (φ γ)) (andP (fun γ => B.E (b γ) (b γ)) (EPF A (fun γ => R.R (b γ)) φ)) := ent_of (fun _ _ h => h)

theorem un_chi {Γ : Type} (b : Γ → B.X) (φ : Γ → A.X → Pr P) :
    Ent (andP (fun γ => B.E (b γ) (b γ)) (EPF A (fun γ => R.R (b γ)) φ)) (fun γ => chiR R (b γ) (φ γ)) := ent_of (fun _ _ h => h)

theorem pE_un {Γ : Type} (φ ψ : Γ → A.X → Pr P) :
    Ent (fun γ => (powO A).E (φ γ) (ψ γ)) (EPF A φ ψ) := ent_of (fun _ _ h => h)

theorem un_pE {Γ : Type} (φ ψ : Γ → A.X → Pr P) :
    Ent (EPF A φ ψ) (fun γ => (powO A).E (φ γ) (ψ γ)) := ent_of (fun _ _ h => h)

/-- the classifying arrow -/
def chiF : Fn B (powO A) where
  F := chiR R
  st := by
    let b := fun p : B.X × (A.X → Pr P) => p.1
    let φ := fun p : B.X × (A.X → Pr P) => p.2
    refine ent_trans (chi_un R b φ) (and_i (and_l _ _) (ent_trans ?_ (un_pE φ φ)))
    have gφ : Ent (andP (fun p : B.X × (A.X → Pr P) => B.E (b p) (b p)) (EPF A (fun p => R.R (b p)) φ)) (GoodF A φ) :=
      ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_l _ _))
    exact and_i gφ (and_i gφ (iff_refl A _ φ))
  rel := by
    let b := fun p : (B.X × B.X) × ((A.X → Pr P) × (A.X → Pr P)) => p.1.1
    let b' := fun p : (B.X × B.X) × ((A.X → Pr P) × (A.X → Pr P)) => p.1.2
    let φ := fun p : (B.X × B.X) × ((A.X → Pr P) × (A.X → Pr P)) => p.2.1
    let φ' := fun p : (B.X × B.X) × ((A.X → Pr P) × (A.X → Pr P)) => p.2.2
    let L := andP (fun p => B.E (b p) (b' p)) (andP (andP (fun p => B.E (b p) (b p)) (EPF A (fun p => R.R (b p)) φ)) (EPF A φ φ'))
    have pull : Ent (andP (fun p : (B.X × B.X) × ((A.X → Pr P) × (A.X → Pr P)) => B.E p.1.1 p.1.2)
        (andP (fun p => chiR R p.1.1 p.2.1) (fun p => (powO A).E p.2.1 p.2.2))) L := ent_of (fun _ _ h => h)
    have eb' : Ent L (fun p => B.E (b' p) (b' p)) := ent_trans (and_l _ _) (refl_r B b b')
    have ir : Ent L (IffF A (fun p => R.R (b' p)) (fun p => R.R (b p))) :=
      ent_trans (ent_trans (and_l _ _) (sym' B b b')) (iffR R b' b)
    have i1 : Ent L (IffF A (fun p => R.R (b p)) φ) := ent_trans (and_r _ _) (ent_trans (and_l _ _) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_r _ _))))
    have i2 : Ent L (IffF A φ φ') := ent_trans (and_r _ _) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_r _ _)))
    have g' : Ent L (GoodF A φ') := ent_trans (and_r _ _) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_l _ _)))
    have ifin : Ent L (IffF A (fun p => R.R (b' p)) φ') :=
      ent_trans (and_i (ent_trans (and_i ir i1) (iff_trans A _ _ _)) i2) (iff_trans A _ _ _)
    exact ent_trans pull (ent_trans (and_i eb' (and_i (ent_trans eb' (goodR R b')) (and_i g' ifin))) (un_chi R b' φ'))
  sv := by
    let b := fun p : B.X × (A.X → Pr P) × (A.X → Pr P) => p.1
    let φ := fun p : B.X × (A.X → Pr P) × (A.X → Pr P) => p.2.1
    let φ' := fun p : B.X × (A.X → Pr P) × (A.X → Pr P) => p.2.2
    let L := andP (andP (fun p => B.E (b p) (b p)) (EPF A (fun p => R.R (b p)) φ))
      (andP (fun p => B.E (b p) (b p)) (EPF A (fun p => R.R (b p)) φ'))
    have pull : Ent (andP (fun p : B.X × (A.X → Pr P) × (A.X → Pr P) => chiR R p.1 p.2.1) (fun p => chiR R p.1 p.2.2)) L :=
      ent_of (fun _ _ h => h)
    have g1 : Ent L (GoodF A φ) := ent_trans (and_l _ _) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_l _ _)))
    have g2 : Ent L (GoodF A φ') := ent_trans (and_r _ _) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_l _ _)))
    have i1 : Ent L (IffF A φ (fun p => R.R (b p))) :=
      ent_trans (and_l _ _) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (iff_symm A _ _))))
    have i2 : Ent L (IffF A (fun p => R.R (b p)) φ') := ent_trans (and_r _ _) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_r _ _)))
    exact ent_trans pull (ent_trans (and_i g1 (and_i g2 (ent_trans (and_i i1 i2) (iff_trans A _ _ _)))) (un_pE φ φ'))
  tot := ex_intro (fun b => R.R b) (ent_trans (and_i (ent_refl _) (ent_trans (goodR R (fun b => b))
      (and_i (ent_refl _) (and_i (ent_refl _) (iff_refl A _ _))))) (un_chi R (fun b => b) (fun b => R.R b)))

end C

end Eff

end Found

#print axioms Found.Eff.goodR
#print axioms Found.Eff.iffR
#print axioms Found.Eff.chiF
#print axioms Found.Eff.chi_un
#print axioms Found.Eff.un_chi
#print axioms Found.Eff.pE_un
#print axioms Found.Eff.un_pE

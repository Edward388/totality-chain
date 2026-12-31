/-
  T96b, the effective topos, part 5. found/Eff5 — finite limits, part 1:
  the terminal object (one point, every realizer) with its unique arrows,
  and binary products (pairs, equality realized by pairs of equalities)
  with projections, pairing and the universal property.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Eff4

namespace Found

namespace Eff

variable {P : PCA}

/-! ## the terminal object -/

def one (P : PCA) : Obj P where
  X := Unit
  E := fun _ _ _ => True
  sym := ent_of (fun _ _ h => h)
  tr := top_intro _

/-- the arrow to the terminal object -/
def bang (A : Obj P) : Fn A (one P) where
  F := fun x _ => A.E x x
  st := and_i (ent_refl _) (top_intro _)
  rel := ent_trans (and_l _ _) (refl_r A (fun p : (A.X × A.X) × (Unit × Unit) => p.1.1) (fun p => p.1.2))
  sv := top_intro _
  tot := ex_intro (fun _ => ()) (ent_refl _)

/-- every arrow to the terminal object is the bang -/
theorem bang_uniq {A : Obj P} (G : Fn A (one P)) : FEq G (bang A) :=
  ⟨ent_trans G.st (and_l _ _), ent_trans (ent_re (fun p : A.X × Unit => p.1) G.tot) (ent_of (fun _ _ ⟨_, h⟩ => h))⟩

/-! ## binary products -/

def prodO (A B : Obj P) : Obj P where
  X := A.X × B.X
  E := fun u v => andP (fun _ : Unit => A.E u.1 v.1) (fun _ => B.E u.2 v.2) ()
  sym := ent_trans (ent_of (fun _ _ h => h) : Ent (fun p : (A.X × B.X) × (A.X × B.X) => andP (fun _ : Unit => A.E p.1.1 p.2.1) (fun _ => B.E p.1.2 p.2.2) ())
      (andP (fun p : (A.X × B.X) × (A.X × B.X) => A.E p.1.1 p.2.1) (fun p => B.E p.1.2 p.2.2)))
    (ent_trans (and_mono (sym' A (fun p : (A.X × B.X) × (A.X × B.X) => p.1.1) (fun p => p.2.1))
      (sym' B (fun p : (A.X × B.X) × (A.X × B.X) => p.1.2) (fun p => p.2.2))) (ent_of (fun _ _ h => h)))
  tr := by
    let L : (A.X × B.X) × (A.X × B.X) × (A.X × B.X) → Pr P :=
      andP (andP (fun p => A.E p.1.1 p.2.1.1) (fun p => B.E p.1.2 p.2.1.2))
        (andP (fun p => A.E p.2.1.1 p.2.2.1) (fun p => B.E p.2.1.2 p.2.2.2))
    have pull : Ent (andP (fun p : (A.X × B.X) × (A.X × B.X) × (A.X × B.X) =>
        andP (fun _ : Unit => A.E p.1.1 p.2.1.1) (fun _ => B.E p.1.2 p.2.1.2) ())
        (fun p => andP (fun _ : Unit => A.E p.2.1.1 p.2.2.1) (fun _ => B.E p.2.1.2 p.2.2.2) ())) L := ent_of (fun _ _ h => h)
    exact ent_trans pull (ent_trans (and_i
      (ent_and2 (ent_trans (and_l _ _) (and_l _ _)) (ent_trans (and_r _ _) (and_l _ _))
        (tr' A (fun p : (A.X × B.X) × (A.X × B.X) × (A.X × B.X) => p.1.1) (fun p => p.2.1.1) (fun p => p.2.2.1)))
      (ent_and2 (ent_trans (and_l _ _) (and_r _ _)) (ent_trans (and_r _ _) (and_r _ _))
        (tr' B (fun p : (A.X × B.X) × (A.X × B.X) × (A.X × B.X) => p.1.2) (fun p => p.2.1.2) (fun p => p.2.2.2))))
      (ent_of (fun _ _ h => h)))

/-- unfolding the product equality into a pair -/
theorem pE (A B : Obj P) {Γ : Type} (f g : Γ → A.X × B.X) :
    Ent (fun γ => (prodO A B).E (f γ) (g γ)) (andP (fun γ => A.E (f γ).1 (g γ).1) (fun γ => B.E (f γ).2 (g γ).2)) :=
  ent_of (fun _ _ h => h)

theorem Ep (A B : Obj P) {Γ : Type} (f g : Γ → A.X × B.X) :
    Ent (andP (fun γ => A.E (f γ).1 (g γ).1) (fun γ => B.E (f γ).2 (g γ).2)) (fun γ => (prodO A B).E (f γ) (g γ)) :=
  ent_of (fun _ _ h => h)

/-- witnesses mapped into another existential -/
theorem ex_into {Γ Y Z : Type} {φ : Γ × Y → Pr P} {ψ : Γ × Z → Pr P} (t : Γ × Y → Z) (h : Ent φ (fun q => ψ (q.1, t q))) :
    Ent (exP φ) (exP ψ) :=
  match h with
  | ⟨r, hr⟩ => ⟨r, fun γ a ⟨y, hy⟩ => match hr (γ, y) a hy with
    | ⟨b, h1, h2⟩ => ⟨b, h1, t (γ, y), h2⟩⟩

section Pr

variable (A B : Obj P)

/-- the first projection -/
def pi1 : Fn (prodO A B) A where
  F := fun u a => andP (fun _ : Unit => A.E u.1 a) (fun _ => B.E u.2 u.2) ()
  st := by
    have h : Ent (fun p : (A.X × B.X) × A.X => andP (fun _ : Unit => A.E p.1.1 p.2) (fun _ => B.E p.1.2 p.1.2) ())
        (andP (fun p : (A.X × B.X) × A.X => A.E p.1.1 p.2) (fun p => B.E p.1.2 p.1.2)) := ent_of (fun _ _ h => h)
    exact ent_trans h (and_i (ent_trans (and_i (ent_trans (and_l _ _) (refl_l A (fun p : (A.X × B.X) × A.X => p.1.1) (fun p => p.2)))
      (and_r _ _)) (Ep A B (fun p : (A.X × B.X) × A.X => p.1) (fun p => p.1)))
      (ent_trans (and_l _ _) (refl_r A (fun p : (A.X × B.X) × A.X => p.1.1) (fun p => p.2))))
  rel := by
    let L : ((A.X × B.X) × (A.X × B.X)) × (A.X × A.X) → Pr P :=
      andP (andP (fun p => A.E p.1.1.1 p.1.2.1) (fun p => B.E p.1.1.2 p.1.2.2))
        (andP (andP (fun p => A.E p.1.1.1 p.2.1) (fun p => B.E p.1.1.2 p.1.1.2)) (fun p => A.E p.2.1 p.2.2))
    have pull : Ent (andP (fun p : ((A.X × B.X) × (A.X × B.X)) × (A.X × A.X) => (prodO A B).E p.1.1 p.1.2)
        (andP (fun p => andP (fun _ : Unit => A.E p.1.1.1 p.2.1) (fun _ => B.E p.1.1.2 p.1.1.2) ()) (fun p => A.E p.2.1 p.2.2))) L :=
      ent_of (fun _ _ h => h)
    have a1 : Ent L (fun p => A.E p.1.2.1 p.2.2) := ent_and2
      (ent_trans (ent_trans (and_l _ _) (and_l _ _)) (sym' A (fun p : ((A.X × B.X) × (A.X × B.X)) × (A.X × A.X) => p.1.1.1) (fun p => p.1.2.1)))
      (ent_and2 (ent_trans (ent_trans (and_r _ _) (and_l _ _)) (and_l _ _)) (ent_trans (and_r _ _) (and_r _ _))
        (tr' A (fun p : ((A.X × B.X) × (A.X × B.X)) × (A.X × A.X) => p.1.1.1) (fun p => p.2.1) (fun p => p.2.2)))
      (tr' A (fun p : ((A.X × B.X) × (A.X × B.X)) × (A.X × A.X) => p.1.2.1) (fun p => p.1.1.1) (fun p => p.2.2))
    have b1 : Ent L (fun p => B.E p.1.2.2 p.1.2.2) :=
      ent_trans (ent_trans (and_l _ _) (and_r _ _)) (refl_r B (fun p : ((A.X × B.X) × (A.X × B.X)) × (A.X × A.X) => p.1.1.2) (fun p => p.1.2.2))
    exact ent_trans pull (ent_trans (and_i a1 b1) (ent_of (fun _ _ h => h)))
  sv := by
    have h : Ent (andP (fun p : (A.X × B.X) × A.X × A.X => andP (fun _ : Unit => A.E p.1.1 p.2.1) (fun _ => B.E p.1.2 p.1.2) ())
        (fun p => andP (fun _ : Unit => A.E p.1.1 p.2.2) (fun _ => B.E p.1.2 p.1.2) ()))
        (andP (andP (fun p : (A.X × B.X) × A.X × A.X => A.E p.1.1 p.2.1) (fun p => B.E p.1.2 p.1.2))
          (andP (fun p => A.E p.1.1 p.2.2) (fun p => B.E p.1.2 p.1.2))) := ent_of (fun _ _ h => h)
    exact ent_trans h (ent_and2 (ent_trans (ent_trans (and_l _ _) (and_l _ _)) (sym' A (fun p : (A.X × B.X) × A.X × A.X => p.1.1) (fun p => p.2.1)))
      (ent_trans (and_r _ _) (and_l _ _)) (tr' A (fun p : (A.X × B.X) × A.X × A.X => p.2.1) (fun p => p.1.1) (fun p => p.2.2)))
  tot := ex_intro (fun u => u.1) (ent_of (fun _ _ h => h))

/-- the second projection -/
def pi2 : Fn (prodO A B) B where
  F := fun u b => andP (fun _ : Unit => A.E u.1 u.1) (fun _ => B.E u.2 b) ()
  st := by
    have h : Ent (fun p : (A.X × B.X) × B.X => andP (fun _ : Unit => A.E p.1.1 p.1.1) (fun _ => B.E p.1.2 p.2) ())
        (andP (fun p : (A.X × B.X) × B.X => A.E p.1.1 p.1.1) (fun p => B.E p.1.2 p.2)) := ent_of (fun _ _ h => h)
    exact ent_trans h (and_i (ent_trans (and_i (and_l _ _) (ent_trans (and_r _ _) (refl_l B (fun p : (A.X × B.X) × B.X => p.1.2) (fun p => p.2))))
      (Ep A B (fun p : (A.X × B.X) × B.X => p.1) (fun p => p.1)))
      (ent_trans (and_r _ _) (refl_r B (fun p : (A.X × B.X) × B.X => p.1.2) (fun p => p.2))))
  rel := by
    let L : ((A.X × B.X) × (A.X × B.X)) × (B.X × B.X) → Pr P :=
      andP (andP (fun p => A.E p.1.1.1 p.1.2.1) (fun p => B.E p.1.1.2 p.1.2.2))
        (andP (andP (fun p => A.E p.1.1.1 p.1.1.1) (fun p => B.E p.1.1.2 p.2.1)) (fun p => B.E p.2.1 p.2.2))
    have pull : Ent (andP (fun p : ((A.X × B.X) × (A.X × B.X)) × (B.X × B.X) => (prodO A B).E p.1.1 p.1.2)
        (andP (fun p => andP (fun _ : Unit => A.E p.1.1.1 p.1.1.1) (fun _ => B.E p.1.1.2 p.2.1) ()) (fun p => B.E p.2.1 p.2.2))) L :=
      ent_of (fun _ _ h => h)
    have a1 : Ent L (fun p => A.E p.1.2.1 p.1.2.1) :=
      ent_trans (ent_trans (and_l _ _) (and_l _ _)) (refl_r A (fun p : ((A.X × B.X) × (A.X × B.X)) × (B.X × B.X) => p.1.1.1) (fun p => p.1.2.1))
    have b1 : Ent L (fun p => B.E p.1.2.2 p.2.2) := ent_and2
      (ent_trans (ent_trans (and_l _ _) (and_r _ _)) (sym' B (fun p : ((A.X × B.X) × (A.X × B.X)) × (B.X × B.X) => p.1.1.2) (fun p => p.1.2.2)))
      (ent_and2 (ent_trans (ent_trans (and_r _ _) (and_l _ _)) (and_r _ _)) (ent_trans (and_r _ _) (and_r _ _))
        (tr' B (fun p : ((A.X × B.X) × (A.X × B.X)) × (B.X × B.X) => p.1.1.2) (fun p => p.2.1) (fun p => p.2.2)))
      (tr' B (fun p : ((A.X × B.X) × (A.X × B.X)) × (B.X × B.X) => p.1.2.2) (fun p => p.1.1.2) (fun p => p.2.2))
    exact ent_trans pull (ent_trans (and_i a1 b1) (ent_of (fun _ _ h => h)))
  sv := by
    have h : Ent (andP (fun p : (A.X × B.X) × B.X × B.X => andP (fun _ : Unit => A.E p.1.1 p.1.1) (fun _ => B.E p.1.2 p.2.1) ())
        (fun p => andP (fun _ : Unit => A.E p.1.1 p.1.1) (fun _ => B.E p.1.2 p.2.2) ()))
        (andP (andP (fun p : (A.X × B.X) × B.X × B.X => A.E p.1.1 p.1.1) (fun p => B.E p.1.2 p.2.1))
          (andP (fun p => A.E p.1.1 p.1.1) (fun p => B.E p.1.2 p.2.2))) := ent_of (fun _ _ h => h)
    exact ent_trans h (ent_and2 (ent_trans (ent_trans (and_l _ _) (and_r _ _)) (sym' B (fun p : (A.X × B.X) × B.X × B.X => p.1.2) (fun p => p.2.1)))
      (ent_trans (and_r _ _) (and_r _ _)) (tr' B (fun p : (A.X × B.X) × B.X × B.X => p.2.1) (fun p => p.1.2) (fun p => p.2.2)))
  tot := ex_intro (fun u => u.2) (ent_of (fun _ _ h => h))

end Pr

end Eff

end Found

#print axioms Found.Eff.bang
#print axioms Found.Eff.bang_uniq
#print axioms Found.Eff.prodO
#print axioms Found.Eff.pi1
#print axioms Found.Eff.pi2
#print axioms Found.Eff.pE
#print axioms Found.Eff.Ep
#print axioms Found.Eff.ex_into

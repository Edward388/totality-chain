/-
  T96b, the effective topos, part 7. found/Eff7 — finite limits, part 3:
  the equalizer of two arrows F, G : A → B, the subobject of A where
  E(x, x') holds together with some y with F(x, y) and G(x, y); its
  inclusion equalizes F and G.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Eff6

namespace Found

namespace Eff

variable {P : PCA}

section Q

variable {A B : Obj P} (F G : Fn A B)

/-- the agreement of F and G at x -/
def agree (x : A.X) : Pr P := exP (fun q : Unit × B.X => andP (fun q : Unit × B.X => F.F x q.2) (fun q => G.F x q.2) q) ()

/-- a relation transports along the equality of its first argument -/
theorem transport (H : Fn A B) {Γ : Type} (f g : Γ → A.X) (y : Γ → B.X) :
    Ent (andP (fun γ => A.E (f γ) (g γ)) (fun γ => H.F (f γ) (y γ))) (fun γ => H.F (g γ) (y γ)) :=
  ent_and2 (and_l _ _) (and_i (and_r _ _) (ent_trans (and_r _ _) (ent_trans (ent_re (fun γ => (f γ, y γ)) H.st) (and_r _ _))))
    (ent_re (fun γ => ((f γ, g γ), (y γ, y γ))) H.rel)

/-- agreement transports along equality -/
theorem agree_tr {Γ : Type} (f g : Γ → A.X) :
    Ent (andP (fun γ => A.E (f γ) (g γ)) (fun γ => agree F G (f γ))) (fun γ => agree F G (g γ)) := by
  let L : Γ × B.X → Pr P := andP (fun q => A.E (f q.1) (g q.1)) (andP (fun q => F.F (f q.1) q.2) (fun q => G.F (f q.1) q.2))
  have pull : Ent (andP (fun γ => A.E (f γ) (g γ)) (fun γ => agree F G (f γ))) (exP L) :=
    ent_of (fun _ _ ⟨a, b, hc, ha, ⟨y, hb⟩⟩ => ⟨y, a, b, hc, ha, hb⟩)
  have fg : Ent L (fun q => F.F (g q.1) q.2) :=
    ent_trans (and_i (and_l _ _) (ent_trans (and_r _ _) (and_l _ _))) (transport F (fun q : Γ × B.X => f q.1) (fun q => g q.1) (fun q => q.2))
  have gg : Ent L (fun q => G.F (g q.1) q.2) :=
    ent_trans (and_i (and_l _ _) (ent_trans (and_r _ _) (and_r _ _))) (transport G (fun q : Γ × B.X => f q.1) (fun q => g q.1) (fun q => q.2))
  exact ent_trans pull (ent_trans (ex_mono (Γ := Γ) (and_i fg gg)) (ent_of (fun _ _ ⟨y, h⟩ => ⟨y, h⟩)))

/-- the equalizer object -/
def eqO : Obj P where
  X := A.X
  E := fun x x' => andP (fun _ : Unit => A.E x x') (fun _ => agree F G x) ()
  sym := by
    have h1 : Ent (fun p : A.X × A.X => andP (fun _ : Unit => A.E p.1 p.2) (fun _ => agree F G p.1) ())
        (andP (fun p : A.X × A.X => A.E p.1 p.2) (fun p => agree F G p.1)) := ent_of (fun _ _ h => h)
    exact ent_trans h1 (ent_trans (and_i (ent_trans (and_l _ _) (sym' A (fun p : A.X × A.X => p.1) (fun p => p.2)))
      (agree_tr F G (fun p : A.X × A.X => p.1) (fun p => p.2))) (ent_of (fun _ _ h => h)))
  tr := by
    have h1 : Ent (andP (fun p : A.X × A.X × A.X => andP (fun _ : Unit => A.E p.1 p.2.1) (fun _ => agree F G p.1) ())
        (fun p => andP (fun _ : Unit => A.E p.2.1 p.2.2) (fun _ => agree F G p.2.1) ()))
        (andP (andP (fun p : A.X × A.X × A.X => A.E p.1 p.2.1) (fun p => agree F G p.1))
          (andP (fun p => A.E p.2.1 p.2.2) (fun p => agree F G p.2.1))) := ent_of (fun _ _ h => h)
    exact ent_trans h1 (ent_trans (and_i (ent_and2 (ent_trans (and_l _ _) (and_l _ _)) (ent_trans (and_r _ _) (and_l _ _))
        (tr' A (fun p : A.X × A.X × A.X => p.1) (fun p => p.2.1) (fun p => p.2.2)))
      (ent_trans (and_l _ _) (and_r _ _))) (ent_of (fun _ _ h => h)))

theorem eqE (Γ : Type) (f g : Γ → A.X) :
    Ent (fun γ => (eqO F G).E (f γ) (g γ)) (andP (fun γ => A.E (f γ) (g γ)) (fun γ => agree F G (f γ))) := ent_of (fun _ _ h => h)

theorem Eeq (Γ : Type) (f g : Γ → A.X) :
    Ent (andP (fun γ => A.E (f γ) (g γ)) (fun γ => agree F G (f γ))) (fun γ => (eqO F G).E (f γ) (g γ)) := ent_of (fun _ _ h => h)

/-- the inclusion of the equalizer -/
def incl : Fn (eqO F G) A where
  F := (eqO F G).E
  st := ent_trans (eqE F G _ (fun p : A.X × A.X => p.1) (fun p => p.2)) (and_i
      (ent_trans (and_i (ent_trans (and_l _ _) (refl_l A (fun p : A.X × A.X => p.1) (fun p => p.2))) (and_r _ _))
        (Eeq F G _ (fun p : A.X × A.X => p.1) (fun p => p.1)))
      (ent_trans (and_l _ _) (refl_r A (fun p : A.X × A.X => p.1) (fun p => p.2))))
  rel := by
    let L : (A.X × A.X) × (A.X × A.X) → Pr P :=
      andP (andP (fun p => A.E p.1.1 p.1.2) (fun p => agree F G p.1.1))
        (andP (andP (fun p => A.E p.1.1 p.2.1) (fun p => agree F G p.1.1)) (fun p => A.E p.2.1 p.2.2))
    have pull : Ent (andP (fun p : (A.X × A.X) × (A.X × A.X) => (eqO F G).E p.1.1 p.1.2)
        (andP (fun p => (eqO F G).E p.1.1 p.2.1) (fun p => A.E p.2.1 p.2.2))) L := ent_of (fun _ _ h => h)
    have e01 : Ent L (fun p => A.E p.1.1 p.1.2) := ent_trans (and_l _ _) (and_l _ _)
    have e10 : Ent L (fun p => A.E p.1.2 p.1.1) := ent_trans e01 (sym' A (fun p : (A.X × A.X) × (A.X × A.X) => p.1.1) (fun p => p.1.2))
    have e0a : Ent L (fun p => A.E p.1.1 p.2.2) := ent_and2 (ent_trans (and_r _ _) (ent_trans (and_l _ _) (and_l _ _)))
      (ent_trans (and_r _ _) (and_r _ _)) (tr' A (fun p : (A.X × A.X) × (A.X × A.X) => p.1.1) (fun p => p.2.1) (fun p => p.2.2))
    have e1a : Ent L (fun p => A.E p.1.2 p.2.2) := ent_and2 e10 e0a
      (tr' A (fun p : (A.X × A.X) × (A.X × A.X) => p.1.2) (fun p => p.1.1) (fun p => p.2.2))
    have ag1 : Ent L (fun p => agree F G p.1.2) := ent_trans (and_l _ _) (agree_tr F G (fun p : (A.X × A.X) × (A.X × A.X) => p.1.1) (fun p => p.1.2))
    exact ent_trans pull (ent_trans (and_i e1a ag1) (Eeq F G _ (fun p : (A.X × A.X) × (A.X × A.X) => p.1.2) (fun p => p.2.2)))
  sv := by
    have h : Ent (andP (fun p : A.X × A.X × A.X => (eqO F G).E p.1 p.2.1) (fun p => (eqO F G).E p.1 p.2.2))
        (andP (fun p : A.X × A.X × A.X => A.E p.1 p.2.1) (fun p => A.E p.1 p.2.2)) :=
      and_mono (ent_trans (eqE F G _ (fun p : A.X × A.X × A.X => p.1) (fun p => p.2.1)) (and_l _ _))
        (ent_trans (eqE F G _ (fun p : A.X × A.X × A.X => p.1) (fun p => p.2.2)) (and_l _ _))
    exact ent_trans h (ent_and2 (ent_trans (and_l _ _) (sym' A (fun p : A.X × A.X × A.X => p.1) (fun p => p.2.1))) (and_r _ _)
      (tr' A (fun p : A.X × A.X × A.X => p.2.1) (fun p => p.1) (fun p => p.2.2)))
  tot := ex_intro (fun x => x) (ent_refl _)

/-- from F(a, y), E(x, a) and the agreement at x, G(a, y) -/
theorem swapFG (F G : Fn A B) {Γ : Type} (x a : Γ → A.X) (y : Γ → B.X) :
    Ent (andP (andP (fun γ => A.E (x γ) (a γ)) (fun γ => agree F G (x γ))) (fun γ => F.F (a γ) (y γ))) (fun γ => G.F (a γ) (y γ)) := by
  let L : Γ × B.X → Pr P :=
    andP (andP (fun q => A.E (x q.1) (a q.1)) (andP (fun q => F.F (x q.1) q.2) (fun q => G.F (x q.1) q.2))) (fun q => F.F (a q.1) (y q.1))
  have pull : Ent (andP (andP (fun γ => A.E (x γ) (a γ)) (fun γ => agree F G (x γ))) (fun γ => F.F (a γ) (y γ))) (exP L) :=
    ent_of (fun _ _ ⟨c1, c2, hc, ⟨d1, d2, hd, h1, ⟨y', h2⟩⟩, h3⟩ => ⟨y', c1, c2, hc, ⟨d1, d2, hd, h1, h2⟩, h3⟩)
  have exa : Ent L (fun q => A.E (x q.1) (a q.1)) := ent_trans (and_l _ _) (and_l _ _)
  have eax : Ent L (fun q => A.E (a q.1) (x q.1)) := ent_trans exa (sym' A (fun q : Γ × B.X => x q.1) (fun q => a q.1))
  have fxy : Ent L (fun q => F.F (x q.1) (y q.1)) := ent_trans (and_i eax (and_r _ _)) (transport F (fun q : Γ × B.X => a q.1) (fun q => x q.1) (fun q => y q.1))
  have fxy' : Ent L (fun q => F.F (x q.1) q.2) := ent_trans (and_l _ _) (ent_trans (and_r _ _) (and_l _ _))
  have gxy' : Ent L (fun q => G.F (x q.1) q.2) := ent_trans (and_l _ _) (ent_trans (and_r _ _) (and_r _ _))
  have eyy : Ent L (fun q => B.E q.2 (y q.1)) := ent_and2 fxy' fxy (ent_re (fun q : Γ × B.X => (x q.1, q.2, y q.1)) F.sv)
  have exx : Ent L (fun q => A.E (x q.1) (x q.1)) := ent_trans exa (refl_l A (fun q : Γ × B.X => x q.1) (fun q => a q.1))
  have gxy : Ent L (fun q => G.F (x q.1) (y q.1)) := ent_and2 exx (and_i gxy' eyy)
    (ent_re (fun q : Γ × B.X => ((x q.1, x q.1), (q.2, y q.1))) G.rel)
  exact ent_trans pull (ex_elim (ent_trans (and_i exa gxy) (transport G (fun q : Γ × B.X => x q.1) (fun q => a q.1) (fun q => y q.1))))

theorem agree_symm {Γ : Type} (x : Γ → A.X) : Ent (fun γ => agree F G (x γ)) (fun γ => agree G F (x γ)) :=
  ent_trans (ent_of (fun _ _ h => h) : Ent (fun γ => agree F G (x γ))
      (exP (fun q : Γ × B.X => andP (fun q : Γ × B.X => F.F (x q.1) q.2) (fun q => G.F (x q.1) q.2) q)))
    (ent_trans (ex_mono (and_comm' _ _)) (ent_of (fun _ _ h => h)))

/-- the inclusion equalizes F and G -/
theorem incl_eq : FEq (compF (incl F G) F) (compF (incl F G) G) := by
  have hF : Ent (compB (incl F G) F) (andP (andP (fun q : (A.X × B.X) × A.X => A.E q.1.1 q.2) (fun q => agree F G q.1.1))
      (fun q => F.F q.2 q.1.2)) := ent_of (fun _ _ h => h)
  have hG : Ent (compB (incl F G) G) (andP (andP (fun q : (A.X × B.X) × A.X => A.E q.1.1 q.2) (fun q => agree F G q.1.1))
      (fun q => G.F q.2 q.1.2)) := ent_of (fun _ _ h => h)
  have d1 : Ent (compB (incl F G) F) (compB (incl F G) G) :=
    ent_trans hF (ent_trans (and_i (and_l _ _)
      (swapFG F G (fun q : (A.X × B.X) × A.X => q.1.1) (fun q => q.2) (fun q => q.1.2))) (ent_of (fun _ _ h => h)))
  have d2 : Ent (compB (incl F G) G) (compB (incl F G) F) :=
    ent_trans hG (ent_trans (and_i (and_l _ _)
      (ent_trans (and_mono (and_mono (ent_refl _) (agree_symm F G (fun q : (A.X × B.X) × A.X => q.1.1))) (ent_refl _))
        (swapFG G F (fun q : (A.X × B.X) × A.X => q.1.1) (fun q => q.2) (fun q => q.1.2)))) (ent_of (fun _ _ h => h)))
  exact ⟨ent_trans (compR_ex _ _) (ent_trans (ex_mono d1) (ex_compR (incl F G) G)),
    ent_trans (compR_ex _ _) (ent_trans (ex_mono d2) (ex_compR (incl F G) F))⟩

end Q

end Eff

end Found

#print axioms Found.Eff.transport
#print axioms Found.Eff.agree_tr
#print axioms Found.Eff.eqO
#print axioms Found.Eff.incl
#print axioms Found.Eff.swapFG
#print axioms Found.Eff.incl_eq
#print axioms Found.Eff.eqE
#print axioms Found.Eff.Eeq
#print axioms Found.Eff.agree_symm

/-
  T96b, the effective topos, part 6. found/Eff6 — finite limits, part 2:
  pairing of two arrows into a product, the two projection equations, and
  uniqueness: the product is a product in the realizability category.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Eff5

namespace Found

namespace Eff

variable {P : PCA}

section Pa

variable {A B C : Obj P} (F : Fn C A) (G : Fn C B)

/-- pairing -/
def pairF : Fn C (prodO A B) where
  F := fun c u => andP (fun _ : Unit => F.F c u.1) (fun _ => G.F c u.2) ()
  st := by
    have h : Ent (fun p : C.X × (A.X × B.X) => andP (fun _ : Unit => F.F p.1 p.2.1) (fun _ => G.F p.1 p.2.2) ())
        (andP (fun p : C.X × (A.X × B.X) => F.F p.1 p.2.1) (fun p => G.F p.1 p.2.2)) := ent_of (fun _ _ h => h)
    have f := ent_re (fun p : C.X × (A.X × B.X) => (p.1, p.2.1)) F.st
    have g := ent_re (fun p : C.X × (A.X × B.X) => (p.1, p.2.2)) G.st
    exact ent_trans h (and_i (ent_trans (and_l _ _) (ent_trans f (and_l _ _)))
      (ent_trans (and_mono (ent_trans f (and_r _ _)) (ent_trans g (and_r _ _)))
        (Ep A B (fun p : C.X × (A.X × B.X) => p.2) (fun p => p.2))))
  rel := by
    let L : (C.X × C.X) × ((A.X × B.X) × (A.X × B.X)) → Pr P :=
      andP (fun p => C.E p.1.1 p.1.2) (andP (andP (fun p => F.F p.1.1 p.2.1.1) (fun p => G.F p.1.1 p.2.1.2))
        (andP (fun p => A.E p.2.1.1 p.2.2.1) (fun p => B.E p.2.1.2 p.2.2.2)))
    have pull : Ent (andP (fun p : (C.X × C.X) × ((A.X × B.X) × (A.X × B.X)) => C.E p.1.1 p.1.2)
        (andP (fun p => andP (fun _ : Unit => F.F p.1.1 p.2.1.1) (fun _ => G.F p.1.1 p.2.1.2) ())
          (fun p => (prodO A B).E p.2.1 p.2.2))) L := ent_of (fun _ _ h => h)
    have f : Ent L (fun p => F.F p.1.2 p.2.2.1) := ent_and2 (and_l _ _)
      (and_i (ent_trans (and_r _ _) (ent_trans (and_l _ _) (and_l _ _))) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_l _ _))))
      (ent_re (fun p : (C.X × C.X) × ((A.X × B.X) × (A.X × B.X)) => ((p.1.1, p.1.2), (p.2.1.1, p.2.2.1))) F.rel)
    have g : Ent L (fun p => G.F p.1.2 p.2.2.2) := ent_and2 (and_l _ _)
      (and_i (ent_trans (and_r _ _) (ent_trans (and_l _ _) (and_r _ _))) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_r _ _))))
      (ent_re (fun p : (C.X × C.X) × ((A.X × B.X) × (A.X × B.X)) => ((p.1.1, p.1.2), (p.2.1.2, p.2.2.2))) G.rel)
    exact ent_trans pull (ent_trans (and_i f g) (ent_of (fun _ _ h => h)))
  sv := by
    have h : Ent (andP (fun p : C.X × (A.X × B.X) × (A.X × B.X) => andP (fun _ : Unit => F.F p.1 p.2.1.1) (fun _ => G.F p.1 p.2.1.2) ())
        (fun p => andP (fun _ : Unit => F.F p.1 p.2.2.1) (fun _ => G.F p.1 p.2.2.2) ()))
        (andP (andP (fun p : C.X × (A.X × B.X) × (A.X × B.X) => F.F p.1 p.2.1.1) (fun p => G.F p.1 p.2.1.2))
          (andP (fun p => F.F p.1 p.2.2.1) (fun p => G.F p.1 p.2.2.2))) := ent_of (fun _ _ h => h)
    exact ent_trans h (ent_trans (and_i
      (ent_and2 (ent_trans (and_l _ _) (and_l _ _)) (ent_trans (and_r _ _) (and_l _ _))
        (ent_re (fun p : C.X × (A.X × B.X) × (A.X × B.X) => (p.1, p.2.1.1, p.2.2.1)) F.sv))
      (ent_and2 (ent_trans (and_l _ _) (and_r _ _)) (ent_trans (and_r _ _) (and_r _ _))
        (ent_re (fun p : C.X × (A.X × B.X) × (A.X × B.X) => (p.1, p.2.1.2, p.2.2.2)) G.sv)))
      (Ep A B (fun p : C.X × (A.X × B.X) × (A.X × B.X) => p.2.1) (fun p => p.2.2)))
  tot := ent_trans (and_i F.tot G.tot) (ent_of (fun _ _ ⟨a, b, hc, ⟨x, ha⟩, ⟨y, hb⟩⟩ => ⟨(x, y), a, b, hc, ha, hb⟩))

/-- the first projection equation -/
theorem beta1 : FEq (compF (pairF F G) (pi1 A B)) F := by
  refine ⟨ent_trans (compR_ex _ _) (ex_elim ?_), ?_⟩
  · -- (F(c, u.1) ∧ G(c, u.2)) ∧ (E(u.1, a) ∧ E(u.2, u.2)) ⊢ F(c, a)
    let L : (C.X × A.X) × (A.X × B.X) → Pr P :=
      andP (andP (fun q => F.F q.1.1 q.2.1) (fun q => G.F q.1.1 q.2.2)) (andP (fun q => A.E q.2.1 q.1.2) (fun q => B.E q.2.2 q.2.2))
    have h : Ent (compB (pairF F G) (pi1 A B)) L := ent_of (fun _ _ h => h)
    have fcu : Ent L (fun q => F.F q.1.1 q.2.1) := ent_trans (and_l _ _) (and_l _ _)
    have ecc : Ent L (fun q => C.E q.1.1 q.1.1) := ent_trans fcu (ent_trans (ent_re (fun q : (C.X × A.X) × (A.X × B.X) => (q.1.1, q.2.1)) F.st) (and_l _ _))
    exact ent_trans h (ent_and2 ecc (and_i fcu (ent_trans (and_r _ _) (and_l _ _)))
      (ent_re (fun q : (C.X × A.X) × (A.X × B.X) => ((q.1.1, q.1.1), (q.2.1, q.1.2))) F.rel))
  · -- F(c, a) ⊢ ∃ b. G(c, b), then the witness (a, b)
    have ecc : Ent (fun p : C.X × A.X => F.F p.1 p.2) (fun p => C.E p.1 p.1) := ent_trans F.st (and_l _ _)
    have exb : Ent (fun p : C.X × A.X => F.F p.1 p.2) (exP (fun q : (C.X × A.X) × B.X => andP (fun q => F.F q.1.1 q.1.2) (fun q => G.F q.1.1 q.2) q)) :=
      ent_trans (and_i (ent_refl _) (ent_trans ecc (ent_re (fun p : C.X × A.X => p.1) G.tot)))
        (ent_of (fun _ _ ⟨a, b, hc, ha, ⟨y, hb⟩⟩ => ⟨y, a, b, hc, ha, hb⟩))
    refine ent_trans exb (ent_trans (ex_into (ψ := compB (pairF F G) (pi1 A B)) (fun q : (C.X × A.X) × B.X => (q.1.2, q.2)) ?_) (ex_compR (pairF F G) (pi1 A B)))
    have fa := and_l (fun q : (C.X × A.X) × B.X => F.F q.1.1 q.1.2) (fun q => G.F q.1.1 q.2)
    have gb := and_r (fun q : (C.X × A.X) × B.X => F.F q.1.1 q.1.2) (fun q => G.F q.1.1 q.2)
    have eaa : Ent (andP (fun q : (C.X × A.X) × B.X => F.F q.1.1 q.1.2) (fun q => G.F q.1.1 q.2)) (fun q => A.E q.1.2 q.1.2) :=
      ent_trans fa (ent_trans (ent_re (fun q : (C.X × A.X) × B.X => q.1) F.st) (and_r _ _))
    have ebb : Ent (andP (fun q : (C.X × A.X) × B.X => F.F q.1.1 q.1.2) (fun q => G.F q.1.1 q.2)) (fun q => B.E q.2 q.2) :=
      ent_trans gb (ent_trans (ent_re (fun q : (C.X × A.X) × B.X => (q.1.1, q.2)) G.st) (and_r _ _))
    exact ent_trans (and_i (and_i fa gb) (and_i eaa ebb)) (ent_of (fun _ _ h => h))

/-- the second projection equation -/
theorem beta2 : FEq (compF (pairF F G) (pi2 A B)) G := by
  refine ⟨ent_trans (compR_ex _ _) (ex_elim ?_), ?_⟩
  · let L : (C.X × B.X) × (A.X × B.X) → Pr P :=
      andP (andP (fun q => F.F q.1.1 q.2.1) (fun q => G.F q.1.1 q.2.2)) (andP (fun q => A.E q.2.1 q.2.1) (fun q => B.E q.2.2 q.1.2))
    have h : Ent (compB (pairF F G) (pi2 A B)) L := ent_of (fun _ _ h => h)
    have gcu : Ent L (fun q => G.F q.1.1 q.2.2) := ent_trans (and_l _ _) (and_r _ _)
    have ecc : Ent L (fun q => C.E q.1.1 q.1.1) := ent_trans gcu (ent_trans (ent_re (fun q : (C.X × B.X) × (A.X × B.X) => (q.1.1, q.2.2)) G.st) (and_l _ _))
    exact ent_trans h (ent_and2 ecc (and_i gcu (ent_trans (and_r _ _) (and_r _ _)))
      (ent_re (fun q : (C.X × B.X) × (A.X × B.X) => ((q.1.1, q.1.1), (q.2.2, q.1.2))) G.rel))
  · have ecc : Ent (fun p : C.X × B.X => G.F p.1 p.2) (fun p => C.E p.1 p.1) := ent_trans G.st (and_l _ _)
    have exa : Ent (fun p : C.X × B.X => G.F p.1 p.2) (exP (fun q : (C.X × B.X) × A.X => andP (fun q => F.F q.1.1 q.2) (fun q => G.F q.1.1 q.1.2) q)) :=
      ent_trans (and_i (ent_trans ecc (ent_re (fun p : C.X × B.X => p.1) F.tot)) (ent_refl _))
        (ent_of (fun _ _ ⟨a, b, hc, ⟨x, ha⟩, hb⟩ => ⟨x, a, b, hc, ha, hb⟩))
    refine ent_trans exa (ent_trans (ex_into (ψ := compB (pairF F G) (pi2 A B)) (fun q : (C.X × B.X) × A.X => (q.2, q.1.2)) ?_)
      (ex_compR (pairF F G) (pi2 A B)))
    have fa := and_l (fun q : (C.X × B.X) × A.X => F.F q.1.1 q.2) (fun q => G.F q.1.1 q.1.2)
    have gb := and_r (fun q : (C.X × B.X) × A.X => F.F q.1.1 q.2) (fun q => G.F q.1.1 q.1.2)
    have eaa : Ent (andP (fun q : (C.X × B.X) × A.X => F.F q.1.1 q.2) (fun q => G.F q.1.1 q.1.2)) (fun q => A.E q.2 q.2) :=
      ent_trans fa (ent_trans (ent_re (fun q : (C.X × B.X) × A.X => (q.1.1, q.2)) F.st) (and_r _ _))
    have ebb : Ent (andP (fun q : (C.X × B.X) × A.X => F.F q.1.1 q.2) (fun q => G.F q.1.1 q.1.2)) (fun q => B.E q.1.2 q.1.2) :=
      ent_trans gb (ent_trans (ent_re (fun q : (C.X × B.X) × A.X => q.1) G.st) (and_r _ _))
    exact ent_trans (and_i (and_i fa gb) (and_i eaa ebb)) (ent_of (fun _ _ h => h))

/-- uniqueness of the pairing -/
theorem prod_uniq (K : Fn C (prodO A B)) (h1 : FEq (compF K (pi1 A B)) F) (h2 : FEq (compF K (pi2 A B)) G) :
    FEq K (pairF F G) := by
  have euu : Ent (fun p : C.X × (A.X × B.X) => K.F p.1 p.2) (fun p => (prodO A B).E p.2 p.2) := ent_trans K.st (and_r _ _)
  have k1 : Ent (fun p : C.X × (A.X × B.X) => K.F p.1 p.2) (fun p => compR K (pi1 A B) p.1 p.2.1) :=
    ent_trans (ex_intro (φ := fun q : (C.X × (A.X × B.X)) × (A.X × B.X) => compB K (pi1 A B) ((q.1.1, q.1.2.1), q.2)) (fun p => p.2)
      (and_i (ent_refl _) (ent_trans euu (ent_of (fun _ _ h => h)))))
      (ent_re (fun p : C.X × (A.X × B.X) => (p.1, p.2.1)) (ex_compR K (pi1 A B)))
  have k2 : Ent (fun p : C.X × (A.X × B.X) => K.F p.1 p.2) (fun p => compR K (pi2 A B) p.1 p.2.2) :=
    ent_trans (ex_intro (φ := fun q : (C.X × (A.X × B.X)) × (A.X × B.X) => compB K (pi2 A B) ((q.1.1, q.1.2.2), q.2)) (fun p => p.2)
      (and_i (ent_refl _) (ent_trans euu (ent_of (fun _ _ h => h)))))
      (ent_re (fun p : C.X × (A.X × B.X) => (p.1, p.2.2)) (ex_compR K (pi2 A B)))
  refine ⟨ent_trans (and_i (ent_trans k1 (ent_re (fun p : C.X × (A.X × B.X) => (p.1, p.2.1)) h1.1))
      (ent_trans k2 (ent_re (fun p : C.X × (A.X × B.X) => (p.1, p.2.2)) h2.1))) (ent_of (fun _ _ h => h)), ?_⟩
  -- F(c, w.1) ∧ G(c, w.2) ⊢ K(c, w)
  let L : (C.X × (A.X × B.X)) × ((A.X × B.X) × (A.X × B.X)) → Pr P :=
    andP (andP (fun q => K.F q.1.1 q.2.1) (andP (fun q => A.E q.2.1.1 q.1.2.1) (fun q => B.E q.2.1.2 q.2.1.2)))
      (andP (fun q => K.F q.1.1 q.2.2) (andP (fun q => A.E q.2.2.1 q.2.2.1) (fun q => B.E q.2.2.2 q.1.2.2)))
  have pull : Ent (andP (fun p : C.X × (A.X × B.X) => compR K (pi1 A B) p.1 p.2.1) (fun p => compR K (pi2 A B) p.1 p.2.2)) (exP L) :=
    ent_of (fun _ _ ⟨a, b, hc, ⟨u, ha⟩, ⟨u', hb⟩⟩ => ⟨(u, u'), a, b, hc, ha, hb⟩)
  have into : Ent (fun p : C.X × (A.X × B.X) => (pairF F G).F p.1 p.2)
      (andP (fun p : C.X × (A.X × B.X) => compR K (pi1 A B) p.1 p.2.1) (fun p => compR K (pi2 A B) p.1 p.2.2)) :=
    ent_trans (ent_of (fun _ _ h => h) : Ent (fun p : C.X × (A.X × B.X) => (pairF F G).F p.1 p.2)
      (andP (fun p : C.X × (A.X × B.X) => F.F p.1 p.2.1) (fun p => G.F p.1 p.2.2)))
      (and_mono (ent_re (fun p : C.X × (A.X × B.X) => (p.1, p.2.1)) h1.2) (ent_re (fun p : C.X × (A.X × B.X) => (p.1, p.2.2)) h2.2))
  have kcu : Ent L (fun q => K.F q.1.1 q.2.1) := ent_trans (and_l _ _) (and_l _ _)
  have kcu' : Ent L (fun q => K.F q.1.1 q.2.2) := ent_trans (and_r _ _) (and_l _ _)
  have euu' : Ent L (fun q => (prodO A B).E q.2.1 q.2.2) := ent_and2 kcu kcu'
    (ent_re (fun q : (C.X × (A.X × B.X)) × ((A.X × B.X) × (A.X × B.X)) => (q.1.1, q.2.1, q.2.2)) K.sv)
  have e2 : Ent L (fun q => B.E q.2.1.2 q.1.2.2) := ent_and2
    (ent_trans euu' (ent_trans (pE A B (fun q : (C.X × (A.X × B.X)) × ((A.X × B.X) × (A.X × B.X)) => q.2.1) (fun q => q.2.2)) (and_r _ _)))
    (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_r _ _)))
    (tr' B (fun q : (C.X × (A.X × B.X)) × ((A.X × B.X) × (A.X × B.X)) => q.2.1.2) (fun q => q.2.2.2) (fun q => q.1.2.2))
  have e1 : Ent L (fun q => A.E q.2.1.1 q.1.2.1) := ent_trans (and_l _ _) (ent_trans (and_r _ _) (and_l _ _))
  have euw : Ent L (fun q => (prodO A B).E q.2.1 q.1.2) :=
    ent_trans (and_i e1 e2) (Ep A B (fun q : (C.X × (A.X × B.X)) × ((A.X × B.X) × (A.X × B.X)) => q.2.1) (fun q => q.1.2))
  have ecc : Ent L (fun q => C.E q.1.1 q.1.1) :=
    ent_trans kcu (ent_trans (ent_re (fun q : (C.X × (A.X × B.X)) × ((A.X × B.X) × (A.X × B.X)) => (q.1.1, q.2.1)) K.st) (and_l _ _))
  exact ent_trans into (ent_trans pull (ex_elim (ent_and2 ecc (and_i kcu euw)
    (ent_re (fun q : (C.X × (A.X × B.X)) × ((A.X × B.X) × (A.X × B.X)) => ((q.1.1, q.1.1), (q.2.1, q.1.2))) K.rel))))

end Pa

end Eff

end Found

#print axioms Found.Eff.pairF
#print axioms Found.Eff.beta1
#print axioms Found.Eff.beta2
#print axioms Found.Eff.prod_uniq

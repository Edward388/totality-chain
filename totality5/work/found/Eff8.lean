/-
  T96b, the effective topos, part 8. found/Eff8 — finite limits, part 4:
  the universal property of the equalizer. An arrow H : C → A with
  H ; F = H ; G lands in the agreement of F and G, so it lifts through the
  inclusion, and the lift is unique. With Eff5–Eff6: the realizability
  category over any PCA has all finite limits.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Eff7

namespace Found

namespace Eff

variable {P : PCA}

section L

variable {A B C : Obj P} (F G : Fn A B) (H : Fn C A) (heq : FEq (compF H F) (compF H G))
include heq

/-- an arrow equalizing F and G lands where they agree -/
theorem agreeH : Ent (fun p : C.X × A.X => H.F p.1 p.2) (fun p => agree F G p.2) := by
  -- H(c, x) ⊢ ∃ y. H(c, x) ∧ F(x, y)
  have s1 : Ent (fun p : C.X × A.X => H.F p.1 p.2) (exP (andP (fun q : (C.X × A.X) × B.X => H.F q.1.1 q.1.2) (fun q => F.F q.1.2 q.2))) :=
    ent_trans (and_i (ent_refl _) (ent_trans (ent_trans H.st (and_r _ _)) (ent_re (fun p : C.X × A.X => p.2) F.tot)))
      (ent_of (fun _ _ ⟨a, b, hc, ha, ⟨y, hb⟩⟩ => ⟨y, a, b, hc, ha, hb⟩))
  -- H(c, x) ∧ F(x, y) ⊢ ∃ x'. H(c, x') ∧ G(x', y)
  have s2 : Ent (andP (fun q : (C.X × A.X) × B.X => H.F q.1.1 q.1.2) (fun q => F.F q.1.2 q.2)) (fun q => compR H G q.1.1 q.2) :=
    ent_trans (ex_intro (φ := fun r : ((C.X × A.X) × B.X) × A.X => compB H F ((r.1.1.1, r.1.2), r.2)) (fun q => q.1.2) (ent_of (fun _ _ h => h)))
      (ent_trans (ent_re (fun q : (C.X × A.X) × B.X => (q.1.1, q.2)) (ex_compR H F))
        (ent_re (fun q : (C.X × A.X) × B.X => (q.1.1, q.2)) heq.1))
  let L : ((C.X × A.X) × B.X) × A.X → Pr P :=
    andP (andP (fun r => H.F r.1.1.1 r.1.1.2) (fun r => F.F r.1.1.2 r.1.2)) (andP (fun r => H.F r.1.1.1 r.2) (fun r => G.F r.2 r.1.2))
  have pull : Ent (andP (andP (fun q : (C.X × A.X) × B.X => H.F q.1.1 q.1.2) (fun q => F.F q.1.2 q.2)) (fun q => compR H G q.1.1 q.2)) (exP L) :=
    ent_of (fun _ _ ⟨a, b, hc, ha, ⟨x', hb⟩⟩ => ⟨x', a, b, hc, ha, hb⟩)
  have exx : Ent L (fun r => A.E r.2 r.1.1.2) := ent_and2 (ent_trans (and_r _ _) (and_l _ _)) (ent_trans (and_l _ _) (and_l _ _))
    (ent_re (fun r : ((C.X × A.X) × B.X) × A.X => (r.1.1.1, r.2, r.1.1.2)) H.sv)
  have gxy : Ent L (fun r => G.F r.1.1.2 r.1.2) := ent_trans (and_i exx (ent_trans (and_r _ _) (and_r _ _)))
    (transport G (fun r : ((C.X × A.X) × B.X) × A.X => r.2) (fun r => r.1.1.2) (fun r => r.1.2))
  have fg : Ent (andP (fun q : (C.X × A.X) × B.X => H.F q.1.1 q.1.2) (fun q => F.F q.1.2 q.2))
      (andP (fun q : (C.X × A.X) × B.X => F.F q.1.2 q.2) (fun q => G.F q.1.2 q.2)) :=
    ent_trans (and_i (ent_refl _) s2) (ent_trans pull (ex_elim (and_i (ent_trans (and_l _ _) (and_r _ _)) gxy)))
  exact ent_trans s1 (ent_trans (ex_mono fg) (ent_of (fun _ _ ⟨y, h⟩ => ⟨y, h⟩)))

/-- the lift through the equalizer -/
def liftK : Fn C (eqO F G) where
  F := fun c x => andP (fun _ : Unit => H.F c x) (fun _ => agree F G x) ()
  st := by
    have h : Ent (fun p : C.X × A.X => andP (fun _ : Unit => H.F p.1 p.2) (fun _ => agree F G p.2) ())
        (andP (fun p : C.X × A.X => H.F p.1 p.2) (fun p => agree F G p.2)) := ent_of (fun _ _ h => h)
    exact ent_trans h (and_i (ent_trans (and_l _ _) (ent_trans H.st (and_l _ _)))
      (ent_trans (and_mono (ent_trans H.st (and_r _ _)) (ent_refl _)) (Eeq F G _ (fun p : C.X × A.X => p.2) (fun p => p.2))))
  rel := by
    let L : (C.X × C.X) × (A.X × A.X) → Pr P :=
      andP (fun p => C.E p.1.1 p.1.2) (andP (andP (fun p => H.F p.1.1 p.2.1) (fun p => agree F G p.2.1))
        (andP (fun p => A.E p.2.1 p.2.2) (fun p => agree F G p.2.1)))
    have pull : Ent (andP (fun p : (C.X × C.X) × (A.X × A.X) => C.E p.1.1 p.1.2)
        (andP (fun p => andP (fun _ : Unit => H.F p.1.1 p.2.1) (fun _ => agree F G p.2.1) ()) (fun p => (eqO F G).E p.2.1 p.2.2))) L :=
      ent_of (fun _ _ h => h)
    have h' : Ent L (fun p => H.F p.1.2 p.2.2) := ent_and2 (and_l _ _)
      (and_i (ent_trans (and_r _ _) (ent_trans (and_l _ _) (and_l _ _))) (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_l _ _))))
      (ent_re (fun p : (C.X × C.X) × (A.X × A.X) => ((p.1.1, p.1.2), (p.2.1, p.2.2))) H.rel)
    have ag : Ent L (fun p => agree F G p.2.2) := ent_trans (and_i (ent_trans (and_r _ _) (ent_trans (and_r _ _) (and_l _ _)))
      (ent_trans (and_r _ _) (ent_trans (and_l _ _) (and_r _ _)))) (agree_tr F G (fun p : (C.X × C.X) × (A.X × A.X) => p.2.1) (fun p => p.2.2))
    exact ent_trans pull (ent_trans (and_i h' ag) (ent_of (fun _ _ h => h)))
  sv := by
    have h : Ent (andP (fun p : C.X × A.X × A.X => andP (fun _ : Unit => H.F p.1 p.2.1) (fun _ => agree F G p.2.1) ())
        (fun p => andP (fun _ : Unit => H.F p.1 p.2.2) (fun _ => agree F G p.2.2) ()))
        (andP (andP (fun p : C.X × A.X × A.X => H.F p.1 p.2.1) (fun p => agree F G p.2.1))
          (andP (fun p => H.F p.1 p.2.2) (fun p => agree F G p.2.2))) := ent_of (fun _ _ h => h)
    exact ent_trans h (ent_trans (and_i (ent_and2 (ent_trans (and_l _ _) (and_l _ _)) (ent_trans (and_r _ _) (and_l _ _)) H.sv)
      (ent_trans (and_l _ _) (and_r _ _))) (Eeq F G _ (fun p : C.X × A.X × A.X => p.2.1) (fun p => p.2.2)))
  tot := ent_trans H.tot (ent_trans (ex_mono (and_i (ent_refl _) (agreeH F G H heq))) (ent_of (fun _ _ ⟨x, h⟩ => ⟨x, h⟩)))

/-- the lift commutes with the inclusion -/
theorem lift_comm : FEq (compF (liftK F G H heq) (incl F G)) H := by
  refine ⟨ent_trans (compR_ex _ _) (ex_elim ?_), ?_⟩
  · let L : (C.X × A.X) × A.X → Pr P :=
      andP (andP (fun q => H.F q.1.1 q.2) (fun q => agree F G q.2)) (andP (fun q => A.E q.2 q.1.2) (fun q => agree F G q.2))
    have h : Ent (compB (liftK F G H heq) (incl F G)) L := ent_of (fun _ _ h => h)
    have hcx : Ent L (fun q => H.F q.1.1 q.2) := ent_trans (and_l _ _) (and_l _ _)
    have ecc : Ent L (fun q => C.E q.1.1 q.1.1) := ent_trans hcx (ent_trans (ent_re (fun q : (C.X × A.X) × A.X => (q.1.1, q.2)) H.st) (and_l _ _))
    exact ent_trans h (ent_and2 ecc (and_i hcx (ent_trans (and_r _ _) (and_l _ _)))
      (ent_re (fun q : (C.X × A.X) × A.X => ((q.1.1, q.1.1), (q.2, q.1.2))) H.rel))
  · have ag := agreeH F G H heq
    have eaa : Ent (fun p : C.X × A.X => H.F p.1 p.2) (fun p => A.E p.2 p.2) := ent_trans H.st (and_r _ _)
    refine ent_trans (ex_intro (φ := compB (liftK F G H heq) (incl F G)) (fun p => p.2) ?_) (ex_compR (liftK F G H heq) (incl F G))
    exact ent_trans (and_i (and_i (ent_refl _) ag) (and_i eaa ag)) (ent_of (fun _ _ h => h))

/-- the lift is unique -/
theorem lift_uniq (K : Fn C (eqO F G)) (hK : FEq (compF K (incl F G)) H) : FEq K (liftK F G H heq) := by
  have exx : Ent (fun p : C.X × A.X => K.F p.1 p.2) (fun p => (eqO F G).E p.2 p.2) := ent_trans K.st (and_r _ _)
  have k1 : Ent (fun p : C.X × A.X => K.F p.1 p.2) (fun p => compR K (incl F G) p.1 p.2) :=
    ent_trans (ex_intro (φ := compB K (incl F G)) (fun p => p.2) (and_i (ent_refl _) exx)) (ex_compR K (incl F G))
  refine ⟨ent_trans (and_i (ent_trans k1 hK.1) (ent_trans exx (ent_trans (eqE F G _ (fun p : C.X × A.X => p.2) (fun p => p.2)) (and_r _ _))))
    (ent_of (fun _ _ h => h)), ?_⟩
  have into : Ent (fun p : C.X × A.X => (liftK F G H heq).F p.1 p.2) (fun p => compR K (incl F G) p.1 p.2) :=
    ent_trans (ent_trans (ent_of (fun _ _ h => h) : Ent (fun p : C.X × A.X => (liftK F G H heq).F p.1 p.2)
      (andP (fun p : C.X × A.X => H.F p.1 p.2) (fun p => agree F G p.2))) (and_l _ _)) hK.2
  have ecc : Ent (compB K (incl F G)) (fun q => C.E q.1.1 q.1.1) :=
    ent_trans (and_l _ _) (ent_trans (ent_re (fun q : (C.X × A.X) × A.X => (q.1.1, q.2)) K.st) (and_l _ _))
  exact ent_trans into (ent_trans (compR_ex _ _) (ex_elim (ent_and2 ecc (and_i (and_l _ _) (and_r _ _))
    (ent_re (fun q : (C.X × A.X) × A.X => ((q.1.1, q.1.1), (q.2, q.1.2))) K.rel))))

end L

end Eff

end Found

#print axioms Found.Eff.agreeH
#print axioms Found.Eff.liftK
#print axioms Found.Eff.lift_comm
#print axioms Found.Eff.lift_uniq

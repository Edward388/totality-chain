/-
  T96b, the effective topos, part 4. found/Eff4 — the category of the
  realizability topos: composition of functional relations respects
  equality of morphisms, the identity relation is a unit on both sides, and
  composition is associative (up to equality of morphisms).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Eff3

namespace Found

namespace Eff

variable {P : PCA}

/-- entailment passes under an existential -/
theorem ex_mono {Γ Y : Type} {φ ψ : Γ × Y → Pr P} (h : Ent φ ψ) : Ent (exP φ) (exP ψ) :=
  match h with
  | ⟨r, hr⟩ => ⟨r, fun γ a ⟨y, hy⟩ => match hr (γ, y) a hy with
    | ⟨b, h1, h2⟩ => ⟨b, h1, y, h2⟩⟩

section C

variable {A B C D : Obj P}

/-- composition respects equality of morphisms -/
theorem comp_resp {F F' : Fn A B} {G G' : Fn B C} (hF : FEq F F') (hG : FEq G G') : FEq (compF F G) (compF F' G') :=
  ⟨ent_trans (compR_ex F G) (ent_trans (ex_mono (and_mono
      (ent_re (fun q : (A.X × C.X) × B.X => (q.1.1, q.2)) hF.1) (ent_re (fun q : (A.X × C.X) × B.X => (q.2, q.1.2)) hG.1)))
      (ex_compR F' G')),
   ent_trans (compR_ex F' G') (ent_trans (ex_mono (and_mono
      (ent_re (fun q : (A.X × C.X) × B.X => (q.1.1, q.2)) hF.2) (ent_re (fun q : (A.X × C.X) × B.X => (q.2, q.1.2)) hG.2)))
      (ex_compR F G))⟩

/-- the identity is a left unit -/
theorem id_l (F : Fn A B) : FEq (compF (idF A) F) F := by
  refine ⟨ent_trans (compR_ex (idF A) F) (ex_elim ?_), ent_trans (ex_intro (fun p : A.X × B.X => p.1) ?_) (ex_compR (idF A) F)⟩
  · -- E(x, x') ∧ F(x', y) ⊢ F(x, y)
    have eyy : Ent (compB (idF A) F) (fun q => B.E q.1.2 q.1.2) :=
      ent_trans (and_r _ _) (ent_trans (ent_re (fun q : (A.X × B.X) × A.X => (q.2, q.1.2)) F.st) (and_r _ _))
    exact ent_and2 (ent_trans (and_l _ _) (sym' A (fun q : (A.X × B.X) × A.X => q.1.1) (fun q => q.2)))
      (and_i (and_r _ _) eyy) (ent_re (fun q : (A.X × B.X) × A.X => ((q.2, q.1.1), (q.1.2, q.1.2))) F.rel)
  · -- F(x, y) ⊢ E(x, x) ∧ F(x, y)
    exact and_i (ent_trans (F.st) (and_l _ _)) (ent_refl _)

/-- the identity is a right unit -/
theorem id_r (F : Fn A B) : FEq (compF F (idF B)) F := by
  refine ⟨ent_trans (compR_ex F (idF B)) (ex_elim ?_), ent_trans (ex_intro (fun p : A.X × B.X => p.2) ?_) (ex_compR F (idF B))⟩
  · -- F(x, y') ∧ E(y', y) ⊢ F(x, y)
    have exx : Ent (compB F (idF B)) (fun q => A.E q.1.1 q.1.1) :=
      ent_trans (and_l _ _) (ent_trans (ent_re (fun q : (A.X × B.X) × B.X => (q.1.1, q.2)) F.st) (and_l _ _))
    exact ent_and2 exx (and_i (and_l _ _) (and_r _ _))
      (ent_re (fun q : (A.X × B.X) × B.X => ((q.1.1, q.1.1), (q.2, q.1.2))) F.rel)
  · -- F(x, y) ⊢ F(x, y) ∧ E(y, y)
    exact and_i (ent_refl _) (ent_trans (F.st) (and_r _ _))

/-- composition is associative -/
theorem assoc (F : Fn A B) (G : Fn B C) (H : Fn C D) : FEq (compF (compF F G) H) (compF F (compF G H)) := by
  let L1 : (A.X × D.X) × (B.X × C.X) → Pr P :=
    andP (andP (fun q => F.F q.1.1 q.2.1) (fun q => G.F q.2.1 q.2.2)) (fun q => H.F q.2.2 q.1.2)
  let L2 : (A.X × D.X) × (B.X × C.X) → Pr P :=
    andP (fun q => F.F q.1.1 q.2.1) (andP (fun q => G.F q.2.1 q.2.2) (fun q => H.F q.2.2 q.1.2))
  have pull1 : Ent (fun p : A.X × D.X => compR (compF F G) H p.1 p.2) (exP L1) :=
    ent_of (fun _ c ⟨z, a, b, hc, ⟨y, ha⟩, hb⟩ => ⟨(y, z), a, b, hc, ha, hb⟩)
  have push1 : Ent (exP L1) (fun p : A.X × D.X => compR (compF F G) H p.1 p.2) :=
    ent_of (fun _ c ⟨(y, z), a, b, hc, ha, hb⟩ => ⟨z, a, b, hc, ⟨y, ha⟩, hb⟩)
  have pull2 : Ent (fun p : A.X × D.X => compR F (compF G H) p.1 p.2) (exP L2) :=
    ent_of (fun _ c ⟨y, a, b, hc, ha, ⟨z, hb⟩⟩ => ⟨(y, z), a, b, hc, ha, hb⟩)
  have push2 : Ent (exP L2) (fun p : A.X × D.X => compR F (compF G H) p.1 p.2) :=
    ent_of (fun _ c ⟨(y, z), a, b, hc, ha, hb⟩ => ⟨y, a, b, hc, ha, ⟨z, hb⟩⟩)
  have r12 : Ent L1 L2 := and_i (ent_trans (and_l _ _) (and_l _ _)) (and_i (ent_trans (and_l _ _) (and_r _ _)) (and_r _ _))
  have r21 : Ent L2 L1 := and_i (and_i (and_l _ _) (ent_trans (and_r _ _) (and_l _ _))) (ent_trans (and_r _ _) (and_r _ _))
  exact ⟨ent_trans pull1 (ent_trans (ex_mono r12) push2), ent_trans pull2 (ent_trans (ex_mono r21) push1)⟩

end C

end Eff

end Found

#print axioms Found.Eff.ex_mono
#print axioms Found.Eff.comp_resp
#print axioms Found.Eff.id_l
#print axioms Found.Eff.id_r
#print axioms Found.Eff.assoc

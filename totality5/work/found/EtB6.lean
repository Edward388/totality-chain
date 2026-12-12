/-
  T209 (Lawvere–Mitchell), direction B, part 6. found/EtB6 — points of a
  coproduct in an ETCS model: the injections never meet, each is injective
  on points, and every point of A + B comes from A or from B (the internal
  predicate "in the image of i1 or of i2" is true on both summands, so its
  test is the constant true by the uniqueness of copairing).

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB5

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

theorem i1_ne_i2 {A B : E.Obj} (a : E.Hom E.one A) (b : E.Hom E.one B) (h : E.comp E.i1 a = E.comp E.i2 b) : False :=
  fls_ne E (by
    have e : E.comp (E.comp (E.copair (E.comp E.tru (E.bang A)) (E.comp (fls E) (E.bang B))) E.i1) a =
        E.comp (E.comp (E.copair (E.comp E.tru (E.bang A)) (E.comp (fls E) (E.bang B))) E.i2) b := by
      rw [← E.assoc, h, E.assoc]
    rw [E.copair_i1, E.copair_i2, const_pt, const_pt] at e
    exact e.symm)

theorem i1_inj {A B : E.Obj} (a a' : E.Hom E.one A) (h : E.comp (E.i1 (B := B)) a = E.comp E.i1 a') :
    a = a' := by
  have r : E.comp (E.copair (E.id A) (E.comp a (E.bang B))) (E.comp (E.i1 (B := B)) a) =
      E.comp (E.copair (E.id A) (E.comp a (E.bang B))) (E.comp E.i1 a') := by rw [h]
  rw [E.assoc, E.assoc, E.copair_i1, E.id_l, E.id_l] at r
  exact r

theorem i2_inj {A B : E.Obj} (b b' : E.Hom E.one B) (h : E.comp (E.i2 (A := A)) b = E.comp E.i2 b') :
    b = b' := by
  have r : E.comp (E.copair (E.comp b (E.bang A)) (E.id B)) (E.comp (E.i2 (A := A)) b) =
      E.comp (E.copair (E.comp b (E.bang A)) (E.id B)) (E.comp E.i2 b') := by rw [h]
  rw [E.assoc, E.assoc, E.copair_i2, E.id_l, E.id_l] at r
  exact r

/-- every point of A + B comes from A or from B -/
theorem cop_pt (K : CP.Classical') {A B : E.Obj} (p : E.Hom E.one (E.coprod A B)) :
    (∃ a, p = E.comp E.i1 a) ∨ (∃ b, p = E.comp E.i2 b) := by
  have hI : Int E (fun p : E.Hom E.one (E.coprod A B) => (∃ a, p = E.comp E.i1 a) ∨ (∃ b, p = E.comp E.i2 b)) :=
    int_resp E (fun p => ⟨fun h => h, fun h => h⟩) (int_semE E K (Γ := [E.coprod A B])
      (.or (.ex A (.eq (.var (.s .z)) (.ap E.i1 (.var .z)))) (.ex B (.eq (.var (.s .z)) (.ap E.i2 (.var .z)))))
      |> fun ⟨χ, e⟩ => ⟨E.comp χ (E.pair (E.bang _) (E.id _)), fun p => (e (p, ())).trans (by
          have h1 : E.comp (E.comp χ (E.pair (E.bang (E.coprod A B)) (E.id (E.coprod A B)))) p =
              E.comp χ (E.comp (E.pair (E.bang (E.coprod A B)) (E.id (E.coprod A B))) p) := (E.assoc _ _ _).symm
          have h2 : E.comp (E.pair (E.bang (E.coprod A B)) (E.id (E.coprod A B))) p = E.pair (E.id E.one) p := by
            rw [pair_comp, bang_comp, bang_one, E.id_l]
          have h3 : E.comp χ (E.comp (E.pair (E.bang (E.coprod A B)) (E.id (E.coprod A B))) p) =
              E.comp χ (E.pair (E.id E.one) p) := congrArg (fun k => E.comp χ k) h2
          show E.comp χ (E.pair (E.id E.one) p) = E.tru ↔ _
          rw [h1, h3])⟩)
  match hI with
  | ⟨χ, e⟩ =>
    have c1 : E.comp χ E.i1 = E.comp (E.comp E.tru (E.bang _)) (E.i1 (B := B)) := E.wp _ _ (fun a => by
      rw [← E.assoc, ← E.assoc, const_pt]
      exact (e _).1 (.inl ⟨a, rfl⟩))
    have c2 : E.comp χ E.i2 = E.comp (E.comp E.tru (E.bang _)) (E.i2 (A := A)) := E.wp _ _ (fun b => by
      rw [← E.assoc, ← E.assoc, const_pt]
      exact (e _).1 (.inr ⟨b, rfl⟩))
    have all : χ = E.comp E.tru (E.bang _) := by
      rw [E.copair_u χ, E.copair_u (E.comp E.tru (E.bang _)), c1, c2]
    exact (e p).2 (by rw [all, const_pt])

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.i1_ne_i2
#print axioms Found.ETB.ETCS.i1_inj
#print axioms Found.ETB.ETCS.i2_inj
#print axioms Found.ETB.ETCS.cop_pt

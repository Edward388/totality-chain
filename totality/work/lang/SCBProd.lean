/-
  lang/SCBProd — SC_MAP step S11-B4a: the Lefschetz sl₂-triples of two factors add (the operator part of
  B(X) ∧ B(Y) ⇒ B(X × Y)). In a ring S of operators that need not commute (lang/SCBC.NRing), an sl₂-triple is
      L Λ = Λ L + h,      h L = L h + 2L,      Λ h = h Λ + 2Λ                                     (SL2)
  On H^*(X × Y) = H^*(X) ⊗ H^*(Y) the operators L1 = L_X ⊗ 1, h1, Λ1 of X commute with L2 = 1 ⊗ L_Y, h2, Λ2 of
  Y. If (L1, h1, Λ1) and (L2, h2, Λ2) are sl₂-triples and the mixed pairs commute, then
      (L1 + L2, h1 + h2, Λ1 + Λ2)    is an sl₂-triple                                              (sl2_sum)
  — L1 + L2 is cup product with the class H_X ⊗ 1 + 1 ⊗ H_Y of the product polarization. For a set A of operators
  closed under sums (the algebraic correspondences on X × Y), Λ1, Λ2 ∈ A gives Λ1 + Λ2 ∈ A (b_prod).
    add_lc, swap4, ac6, sum_rel, SL2, sl2_sum, b_prod
  Lean 4 core plus lang/SCBC; proofs by hand, no axioms.
-/
import lang.SCBC

namespace SCBProd

open SCBC (NRing)

section
variable {R : Type} (S : NRing R)

theorem add_lc (a b c : R) : S.add a (S.add b c) = S.add b (S.add a c) := by
  rw [← S.add_assoc a b c, S.add_comm a b, S.add_assoc b a c]

theorem swap4 (a b c d : R) : S.add (S.add a b) (S.add c d) = S.add (S.add a c) (S.add b d) := by
  rw [S.add_assoc a b (S.add c d), add_lc S b c d, ← S.add_assoc a c (S.add b d)]

theorem ac6 (a b c d e f : R) :
    S.add (S.add (S.add a b) c) (S.add d (S.add e f)) = S.add (S.add (S.add a d) (S.add c e)) (S.add b f) := by
  rw [S.add_assoc a b c, S.add_comm b c, ← S.add_assoc a c b, ← S.add_assoc d e f,
    swap4 S (S.add a c) b (S.add d e) f, swap4 S a c d e]

/-- a commutator relation X Y = Y X + T of two commuting pairs adds up. -/
theorem sum_rel (X1 X2 Y1 Y2 T1 T2 : R) (h1 : S.mul X1 Y1 = S.add (S.mul Y1 X1) T1)
    (h2 : S.mul X2 Y2 = S.add (S.mul Y2 X2) T2) (c12 : S.mul X1 Y2 = S.mul Y2 X1) (c21 : S.mul X2 Y1 = S.mul Y1 X2) :
    S.mul (S.add X1 X2) (S.add Y1 Y2) = S.add (S.mul (S.add Y1 Y2) (S.add X1 X2)) (S.add T1 T2) := by
  rw [S.rdistrib X1 X2 (S.add Y1 Y2), S.ldistrib X1 Y1 Y2, S.ldistrib X2 Y1 Y2, h1, c12, c21, h2,
    S.rdistrib Y1 Y2 (S.add X1 X2), S.ldistrib Y1 X1 X2, S.ldistrib Y2 X1 X2]
  exact ac6 S _ _ _ _ _ _

/-- **an sl₂-triple** (L, h, Λ). -/
def SL2 (L h Λ : R) : Prop :=
  S.mul L Λ = S.add (S.mul Λ L) h ∧ S.mul h L = S.add (S.mul L h) (S.add L L) ∧
    S.mul Λ h = S.add (S.mul h Λ) (S.add Λ Λ)

/-- **the sum of two commuting sl₂-triples is an sl₂-triple.** -/
theorem sl2_sum (L1 h1 Λ1 L2 h2 Λ2 : R) (t1 : SL2 S L1 h1 Λ1) (t2 : SL2 S L2 h2 Λ2)
    (cLΛ : S.mul L1 Λ2 = S.mul Λ2 L1) (cΛL : S.mul L2 Λ1 = S.mul Λ1 L2)
    (chL : S.mul h1 L2 = S.mul L2 h1) (cLh : S.mul h2 L1 = S.mul L1 h2)
    (cΛh : S.mul Λ1 h2 = S.mul h2 Λ1) (chΛ : S.mul Λ2 h1 = S.mul h1 Λ2) :
    SL2 S (S.add L1 L2) (S.add h1 h2) (S.add Λ1 Λ2) := by
  refine ⟨sum_rel S L1 L2 Λ1 Λ2 h1 h2 t1.1 t2.1 cLΛ cΛL, ?_, ?_⟩
  · rw [sum_rel S h1 h2 L1 L2 _ _ t1.2.1 t2.2.1 chL cLh, swap4 S L1 L2 L1 L2]
  · rw [sum_rel S Λ1 Λ2 h1 h2 _ _ t1.2.2 t2.2.2 cΛh chΛ, swap4 S Λ1 Λ2 Λ1 Λ2]

/-- **B4a**: Λ of the product is algebraic when Λ of each factor is. -/
theorem b_prod (A : R → Prop) (hA : ∀ x y, A x → A y → A (S.add x y)) (L1 h1 Λ1 L2 h2 Λ2 : R)
    (t1 : SL2 S L1 h1 Λ1) (t2 : SL2 S L2 h2 Λ2) (a1 : A Λ1) (a2 : A Λ2)
    (cLΛ : S.mul L1 Λ2 = S.mul Λ2 L1) (cΛL : S.mul L2 Λ1 = S.mul Λ1 L2)
    (chL : S.mul h1 L2 = S.mul L2 h1) (cLh : S.mul h2 L1 = S.mul L1 h2)
    (cΛh : S.mul Λ1 h2 = S.mul h2 Λ1) (chΛ : S.mul Λ2 h1 = S.mul h1 Λ2) :
    SL2 S (S.add L1 L2) (S.add h1 h2) (S.add Λ1 Λ2) ∧ A (S.add Λ1 Λ2) :=
  ⟨sl2_sum S L1 h1 Λ1 L2 h2 Λ2 t1 t2 cLΛ cΛL chL cLh cΛh chΛ, hA Λ1 Λ2 a1 a2⟩

end

end SCBProd

#print axioms SCBProd.add_lc
#print axioms SCBProd.swap4
#print axioms SCBProd.ac6
#print axioms SCBProd.sum_rel
#print axioms SCBProd.SL2
#print axioms SCBProd.sl2_sum
#print axioms SCBProd.b_prod

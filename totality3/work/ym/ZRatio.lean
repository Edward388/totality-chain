/-
  ym/ZRatio — T45C-g5 step 7: comparable upper and lower bounds of the truncated partition function Z_N(1) for all
  large orders N.  If Z_{N1+j}(1) ≥ c for all j and 12δ ≤ c (δ > 0), then with the Cauchy estimate of
  ym/ZNGCauchy there are N0 and Z_m with, for every j,
      abs(Z_{N0+j}(1)) ≤ Z_m ≤ 2 Z_{N0+j}(1)   and   c ≤ Z_{N0+j}(1).
  This keeps the ratio Z_m / Z_N(1) bounded, which the gap of ym/GapFixN needs: its error and clustering terms are
  homogeneous of degree three in Z_N(1).
    z_ratio   the statement above
  Lean 4 core only, no axioms.
-/
import ym.ZNGCauchy
import ym.GapWilsonZ
import ym.RatioGap

namespace ZRatio

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP ApproxCS

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **comparable bounds of the partition function** -/
theorem z_ratio (hN : 0 < G.N) (H : Nat) (β : Q) (hβ : ratPos.nn β) (N1 : Nat) (c δ : Q) (hc : ratO.le ratR.zero c)
    (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero)
    (hδc : ratO.le (ratR.add (ratR.add (ratR.add (ratR.add δ δ) (ratR.add δ δ)) (ratR.add (ratR.add δ δ) (ratR.add δ δ)))
      (ratR.add (ratR.add δ δ) (ratR.add δ δ))) c)
    (hlow : ∀ j, ratO.le c (ZNG G h H β (mpC ratR.one) (N1 + j))) :
    ∃ N0 Zm, ∀ j, ratO.le (ratR.neg Zm) (ZNG G h H β (mpC ratR.one) (N0 + j)) ∧
      ratO.le (ZNG G h H β (mpC ratR.one) (N0 + j)) Zm ∧
      ratO.le Zm (ratR.add (ZNG G h H β (mpC ratR.one) (N0 + j)) (ZNG G h H β (mpC ratR.one) (N0 + j))) ∧
      ratO.le c (ZNG G h H β (mpC ratR.one) (N0 + j)) := by
  obtain ⟨N2, hN2⟩ := ZNGCauchy.zng_cauchy G h hh hN H β hβ δ hδ hδ0
  have b1 : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one (mpC ratR.one) :=
    GapWilsonZ.bd_one G h hh (nLinks H)
  have hlowN : ∀ j, ratO.le c (ZNG G h H β (mpC ratR.one) (N1 + N2 + j)) := fun j => by
    have t := hlow (N2 + j)
    rw [show N1 + (N2 + j) = N1 + N2 + j by lib_nat] at t
    exact t
  refine ⟨N1 + N2, ratR.add (ZNG G h H β (mpC ratR.one) (N1 + N2 + 0)) (ratR.add (ratR.add δ δ) (ratR.add δ δ)),
    fun j => ?_⟩
  have near := hN2 (mpC ratR.one) ratR.one one_nn b1 (N1 + N2 + 0) (N1 + N2 + j)
    (Nat.le_trans (Nat.le_add_left N2 N1) (Nat.le_add_right _ 0))
    (Nat.le_trans (Nat.le_add_left N2 N1) (Nat.le_add_right _ j))
  have l0 := hlowN 0
  have lj := hlowN j
  generalize ZNG G h H β (mpC ratR.one) (N1 + N2 + 0) = A at near l0 ⊢
  generalize ZNG G h H β (mpC ratR.one) (N1 + N2 + j) = Zj at near lj ⊢
  obtain ⟨n1, n2⟩ := near
  have hδq : ratO.le ratR.zero δ := nn_of_eq (by unfold sub; lib_ring) hδ
  refine ⟨?_, ?_, ?_, lj⟩
  · -- −(A + 4δ) ≤ Zj since Zj ≥ c ≥ 0
    have hZ : ratO.le ratR.zero Zj := ratO.le_trans _ _ _ hc lj
    have hA : ratO.le ratR.zero A := ratO.le_trans _ _ _ hc l0
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring)
      (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ hZ hA)
        (TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ hδq hδq) (TMZ.nn_add ratR ratO _ _ hδq hδq))))
  · exact nn_of_eq (by unfold sub; lib_ring) n2
  · -- A + 4δ ≤ 2 Zj: Zj ≥ A − 4δ and A ≥ c ≥ 12δ
    have d := ratPos.nn_add _ _ (ratPos.nn_add _ _ n1 n1) (TMZ.nn_sub_of_le ratR ratO _ _ (ratO.le_trans _ _ _ hδc l0))
    exact nn_of_eq (by unfold sub; lib_ring) d

end

end ZRatio

#print axioms ZRatio.z_ratio

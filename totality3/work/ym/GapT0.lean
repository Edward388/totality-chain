/-
  ym/GapT0 — T45C-g5 step 8: the truncation tolerance t₀ of ym/GapNormN from the error E′.  With η = 1 (so that the
  bound M = (1 + η) + (1 + η)² = 6 is fixed before E′ is chosen) and 0 < E′ ≤ 1 there is t₀ > 0 with
      t₀ + t₀ ≤ 1   and   ((1 + 2t₀) + (1 + 2t₀))² t₀ ≤ E′,
  namely t₀ = E′/(16 + E′ + 1) (ym/GapPick).
    t0_pick   the choice of t₀
  Lean 4 core only, no axioms.
-/
import ym.GapPick

namespace GapT0

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing

theorem t0_pick (E : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hE1 : ratO.le E ratR.one) :
    ∃ t0, ratPos.nn t0 ∧ t0 ≠ ratR.zero ∧ ratO.le (ratR.add t0 t0) ratR.one ∧
      ratO.le (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one (ratR.add t0 t0)) (ratR.add ratR.one (ratR.add t0 t0)))
        (ratR.add (ratR.add ratR.one (ratR.add t0 t0)) (ratR.add ratR.one (ratR.add t0 t0)))) t0) E := by
  have h2 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := TMZ.nn_add ratR ratO _ _ one_nn one_nn
  have h4 : ratO.le ratR.zero (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) := TMZ.nn_add ratR ratO _ _ h2 h2
  have h16 : ratO.le ratR.zero (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) := ratO.mul_nonneg _ _ h4 h4
  obtain ⟨t, ht, ht0, _, hLt⟩ := GapPick.pick (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) E h16 hE hE0
  have htq : ratO.le ratR.zero t := nn_of_eq (by unfold sub; lib_ring) ht
  have h16t : ratO.le (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) t) ratR.one := ratO.le_trans _ _ _ hLt hE1
  have twoLe : ratO.le (ratR.add t t) (ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) t) := by
    have h7 : ratO.le ratR.zero (ratR.mul (ratR.add t t) (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))
        (ratR.add (ratR.add ratR.one ratR.one) ratR.one))) :=
      ratO.mul_nonneg _ _ (TMZ.nn_add ratR ratO _ _ htq htq) (TMZ.nn_add ratR ratO _ _ h4 (TMZ.nn_add ratR ratO _ _ h2 one_nn))
    exact RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ (by lib_ring) h7)
  have h2t : ratO.le (ratR.add t t) ratR.one := ratO.le_trans _ _ _ twoLe h16t
  refine ⟨t, ht, ht0, h2t, ?_⟩
  have a2 : ratO.le (ratR.add ratR.one (ratR.add t t)) (ratR.add ratR.one ratR.one) :=
    ratO.add_le_add _ _ _ _ (ratO.le_refl _) h2t
  have a0 : ratO.le ratR.zero (ratR.add ratR.one (ratR.add t t)) := TMZ.nn_add ratR ratO _ _ one_nn (TMZ.nn_add ratR ratO _ _ htq htq)
  have s4 := ratO.add_le_add _ _ _ _ a2 a2
  have s40 := TMZ.nn_add ratR ratO _ _ a0 a0
  have p16 := GapSmall.mul_mono _ _ _ _ s40 s4 s40 s4
  have p16t := ratO.mul_le_mul_right _ _ t p16 htq
  exact ratO.le_trans _ _ _ p16t hLt

end GapT0

#print axioms GapT0.t0_pick

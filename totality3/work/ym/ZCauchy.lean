/-
  ym/ZCauchy — T45C-g5 step c12 (g5-4, part 2): the tail of the exponential series is eventually small, uniformly
  in the length of the tail, so the integrals I(F · E_N(e(X))) of ym/ExpTailI are Cauchy in the truncation order
  with an index N1 that depends only on the bound B = e(b) and on δ (not on F).
    tail_le      2B ≤ M ⇒ Σ_{j<d} c_{M+1+j} B^{M+1+j} ≤ 2 B^{M+1}/(M+1)!
    tail_N1      for every δ > 0 there is N1 with Σ_{j<d} c_{N1+1+j} B^{N1+1+j} ≤ 2δ for every d
    I_cauchy     |I(F · E_{N1+d}) − I(F · E_{N1})| ≤ C · 2δ for every d and every F with |F| ≤ C
  Lean 4 core only, no axioms.
-/
import ym.ExpTailI
import ym.TruncErr

namespace ZCauchy

open DetChain LibRing LibCS LibGron LibCauchy LibRat LibIVTRoot LibExpCauchy LibGeomCauchy Open.YangMillsC.RatORing
  YMChain HaarE BoundE LinkIntegral ExpProdE

theorem tail_le (B : Q) (hB : ratPos.nn B) (M : Nat) (hM : le ratR ratPos (ratR.mul (two ratR) B) (castN ratR M)) (d : Nat) :
    le ratR ratPos (sumR ratR (fun j => ratR.mul (ExpRat.cfQ (j + (M + 1))) (pwR ratR B (j + (M + 1)))) d)
      (ratR.add (et ratR ratPos ratOF B (M + 1)) (et ratR ratPos ratOF B (M + 1))) := by
  have hr : ∀ j, ratO.le (ratR.add (et ratR ratPos ratOF B (M + 1 + j + 1)) (et ratR ratPos ratOF B (M + 1 + j + 1)))
      (et ratR ratPos ratOF B (M + 1 + j)) := fun j => by
    have hk : le ratR ratPos (ratR.mul (two ratR) B) (castN ratR (M + 1 + j)) := by
      have c := cast_mono ratR ratPos M (1 + j)
      rw [show M + (1 + j) = M + 1 + j by lib_nat] at c
      exact le_trans ratR ratPos hM c
    exact TruncErr.halve_et B hB (M + 1 + j) hk
  have ht : ∀ j, ratO.le ratR.zero (et ratR ratPos ratOF B (M + 1 + j)) := fun j =>
    nn_of_eq (by unfold sub; lib_ring) (ExpSmall.et_nn B hB (M + 1 + j))
  have g := ExpProdTail.geo_sum_le ratR ratO (fun k => et ratR ratPos ratOF B k) (M + 1) ht hr d
  have e : sumR ratR (fun j => ratR.mul (ExpRat.cfQ (j + (M + 1))) (pwR ratR B (j + (M + 1)))) d =
      sumR ratR (fun j => et ratR ratPos ratOF B (M + 1 + j)) d :=
    sumR_ext ratR _ _ (fun j => by rw [ExpRat.et_eq, show M + 1 + j = j + (M + 1) by lib_nat]) d
  rw [e]
  exact g

/-- **the tail is eventually small, uniformly in its length** -/
theorem tail_N1 (B δ : Q) (hB : ratPos.nn B) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N1, ∀ d, le ratR ratPos (sumR ratR (fun j => ratR.mul (ExpRat.cfQ (j + (N1 + 1))) (pwR ratR B (j + (N1 + 1)))) d)
      (ratR.add δ δ) := by
  obtain ⟨K0, hK0⟩ := LibRatArch.rat_arch (ratR.mul (two ratR) B)
  obtain ⟨N0, hN0⟩ := ExpSmall.tail_small B δ hB hδ hδ0
  refine ⟨K0 + N0, fun d => ?_⟩
  have hM : le ratR ratPos (ratR.mul (two ratR) B) (castN ratR (K0 + N0)) := le_trans ratR ratPos hK0 (cast_mono ratR ratPos K0 N0)
  have t := tail_le B hB (K0 + N0) hM d
  have s := (hN0 (K0 + 1)).2
  rw [show N0 + (K0 + 1) = K0 + N0 + 1 by lib_nat] at s
  refine le_trans ratR ratPos t ?_
  show ratPos.nn (sub ratR (ratR.add δ δ) (ratR.add (et ratR ratPos ratOF B (K0 + N0 + 1)) (et ratR ratPos ratOF B (K0 + N0 + 1))))
  have s' : ratPos.nn (sub ratR δ (et ratR ratPos ratOF B (K0 + N0 + 1))) := s
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ s' s')

variable {G : Type} {L : Nat} (H : HaarE ratR ratO G L)

/-- **Cauchy in the truncation order, uniformly in F** -/
theorem I_cauchy (b : Nat → Q) (X : Nat → H.A) (hb : ∀ i, Bd ratR ratO H (b i) (X i)) (e : PE Q) (he : PosC ratR ratO e)
    (hB : ratPos.nn (evR ratR b e)) (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N1, ∀ (F : H.A) (C : Q), ratO.le ratR.zero C → Bd ratR ratO H C F → ∀ d,
      ratO.le (ratR.neg (ratR.mul C (ratR.add δ δ)))
        (ratR.add (H.I (H.mul F (evA ratR ratO H X (expE ratR ExpRat.cfQ (N1 + d) e))))
          (ratR.neg (H.I (H.mul F (evA ratR ratO H X (expE ratR ExpRat.cfQ N1 e)))))) ∧
      ratO.le (ratR.add (H.I (H.mul F (evA ratR ratO H X (expE ratR ExpRat.cfQ (N1 + d) e))))
          (ratR.neg (H.I (H.mul F (evA ratR ratO H X (expE ratR ExpRat.cfQ N1 e))))))
        (ratR.mul C (ratR.add δ δ)) := by
  obtain ⟨N1, hN1⟩ := tail_N1 (evR ratR b e) δ hB hδ hδ0
  refine ⟨N1, fun F C hC hF d => ?_⟩
  have t := ExpTailI.I_tail ratR ratO ExpRat.cfQ H one_nn ExpRat.cfQ_nn F C hF b X hb e he N1 d
  have m := ExpProdTail.mul_le_l ratR ratO C hC (hN1 d)
  generalize sumR ratR (fun j => ratR.mul (ExpRat.cfQ (j + (N1 + 1))) (pwR ratR (evR ratR b e) (j + (N1 + 1)))) d = T at t m
  generalize ratR.add (H.I (H.mul F (evA ratR ratO H X (expE ratR ExpRat.cfQ (N1 + d) e))))
    (ratR.neg (H.I (H.mul F (evA ratR ratO H X (expE ratR ExpRat.cfQ N1 e))))) = D at t ⊢
  obtain ⟨t1, t2⟩ := t
  exact ⟨ratO.le_trans _ _ _ (nn_of_eq (by unfold sub; lib_ring) m) t1, ratO.le_trans _ _ _ t2 m⟩

end ZCauchy

#print axioms ZCauchy.tail_le
#print axioms ZCauchy.tail_N1
#print axioms ZCauchy.I_cauchy

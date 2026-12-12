/-
  ym/TruncErr — T45C-g1 step 51 (the identification error vanishes): over Q, for β ≥ 0 and P + 1 plaquettes the error
      T_N = Π_{p ≤ P} E_N(β) − E_N((P + 1) β)
  of ym/GapWilson.ident (E_N the exponential truncated at order N) satisfies: for every δ > 0 there is N0 with
  T_{N0+j} ≤ δ for all j.
    halve_et     2X ≤ k ⇒ 2 X^{k+1}/(k+1)! ≤ X^k/k!                  (lib/ExpCauchy.et_tail, one step)
    T_le         2X ≤ N + 1 ⇒ T_N ≤ 2 X^{N+1}/(N+1)!, X = (P + 1) β     (ym/ExpProdTail.prod_sum_tail)
    T_small      the statement above                                    (ym/ExpSmall.tail_small)
-/
import ym.ExpSmall
import ym.ExpProdTail

namespace TruncErr

open DetChain LibRing LibCS LibGron LibCauchy LibRat LibIVTRoot LibExpCauchy LibGeomCauchy Open.YangMillsC.RatORing

/-- one halving step of the exponential terms -/
theorem halve_et (X : Q) (hX : ratPos.nn X) (k : Nat) (hk : le ratR ratPos (ratR.mul (two ratR) X) (castN ratR k)) :
    le ratR ratPos (ratR.add (et ratR ratPos ratOF X (k + 1)) (et ratR ratPos ratOF X (k + 1))) (et ratR ratPos ratOF X k) := by
  have hT := ExpSmall.et_nn X hX k
  have s := et_tail ratR ratPos ratOF ExpRat.one_ne hX (ExpSmall.close_self X hX) k hk hT (ExpSmall.close_self _ hT) 1
  have u := ExpSmall.le_of_close _ _ s
  have h2 := hv_two ratR ratPos ratOF ExpRat.one_ne
  refine ExpSmall.le_of_nn _ _ _ (ratPos.nn_mul _ _ u (nn_two ratR ratPos)) ?_
  show ratR.mul (sub ratR (ratR.mul (et ratR ratPos ratOF X k) (ratR.mul ratR.one (hv ratR ratPos ratOF)))
      (et ratR ratPos ratOF X (k + 1))) (two ratR) = _
  unfold sub
  generalize et ratR ratPos ratOF X k = T
  generalize et ratR ratPos ratOF X (k + 1) = e
  generalize hv ratR ratPos ratOF = h at h2 ⊢
  unfold two at h2 ⊢
  lib_lc ratR [h2] [T]

/-- **the size of the identification error** -/
theorem T_le (β : Q) (hβ : ratPos.nn β) (N P : Nat)
    (hN : le ratR ratPos (ratR.mul (two ratR) (ExpProdE.sumR ratR (fun _ => β) (P + 1))) (castN ratR (N + 1))) :
    le ratR ratPos (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ N (fun _ => β) (P + 1))
        (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ N (ExpProdE.sumR ratR (fun _ => β) (P + 1)))))
      (ratR.add (et ratR ratPos ratOF (ExpProdE.sumR ratR (fun _ => β) (P + 1)) (N + 1))
        (et ratR ratPos ratOF (ExpProdE.sumR ratR (fun _ => β) (P + 1)) (N + 1))) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  have hX : ratPos.nn (ExpProdE.sumR ratR (fun _ => β) (P + 1)) :=
    nn_of_eq (by unfold sub; lib_ring) (ExpProdTail.sumR_nn ratR ratO (fun _ => β) (fun _ => hβ') (P + 1))
  have t := ExpProdTail.prod_sum_tail ratR ratO ExpRat.cfQ one_nn ExpRat.cfQ_nn rfl ExpRat.lawQ (fun _ => β)
    (fun _ => hβ') N P (fun j => by
      have hk := le_trans ratR ratPos hN (cast_mono ratR ratPos (N + 1) j)
      have hh := halve_et _ hX (N + 1 + j) hk
      rw [ExpRat.et_eq, ExpRat.et_eq] at hh
      exact hh)
  rw [ExpRat.et_eq]
  exact t

/-- **the identification error is eventually below any δ > 0** -/
theorem T_small (β δ : Q) (hβ : ratPos.nn β) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) (P : Nat) :
    ∃ N0, ∀ j, le ratR ratPos (ratR.add (ExpProdE.prodR ratR ExpRat.cfQ (N0 + j) (fun _ => β) (P + 1))
        (ratR.neg (ExpProdE.expR ratR ExpRat.cfQ (N0 + j) (ExpProdE.sumR ratR (fun _ => β) (P + 1))))) δ := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  have hX : ratPos.nn (ExpProdE.sumR ratR (fun _ => β) (P + 1)) :=
    nn_of_eq (by unfold sub; lib_ring) (ExpProdTail.sumR_nn ratR ratO (fun _ => β) (fun _ => hβ') (P + 1))
  obtain ⟨K1, hK1⟩ := LibRatArch.rat_arch (ratR.mul (two ratR) (ExpProdE.sumR ratR (fun _ => β) (P + 1)))
  have hh := hv_nn ratR ratPos ratOF ExpRat.one_ne
  have h2 := hv_two ratR ratPos ratOF ExpRat.one_ne
  have hd0 : ratR.mul δ (hv ratR ratPos ratOF) ≠ ratR.zero := fun e => by
    apply hδ0
    have q : δ = ratR.mul (ratR.mul δ (hv ratR ratPos ratOF)) (two ratR) := by
      generalize hv ratR ratPos ratOF = h at h2 ⊢
      lib_lc ratR [h2] [ratR.neg δ]
    rw [q, e]; lib_ring
  obtain ⟨N1, hN1⟩ := ExpSmall.tail_small (ExpProdE.sumR ratR (fun _ => β) (P + 1)) (ratR.mul δ (hv ratR ratPos ratOF))
    hX (ratPos.nn_mul _ _ hδ hh) hd0
  refine ⟨K1 + N1, fun j => ?_⟩
  have eN : K1 + N1 + j + 1 = N1 + (K1 + j + 1) := by
    rw [Nat.add_comm K1 N1, Nat.add_assoc N1 K1 j, Nat.add_assoc N1 (K1 + j) 1]
  have eK : K1 + N1 + j + 1 = K1 + (N1 + j + 1) := by
    rw [Nat.add_assoc K1 N1 j, Nat.add_assoc K1 (N1 + j) 1]
  have hk : le ratR ratPos (ratR.mul (two ratR) (ExpProdE.sumR ratR (fun _ => β) (P + 1))) (castN ratR (K1 + N1 + j + 1)) := by
    rw [eK]
    exact le_trans ratR ratPos hK1 (cast_mono ratR ratPos K1 (N1 + j + 1))
  have t := T_le β hβ (K1 + N1 + j) P hk
  have b := (hN1 (K1 + j + 1)).2
  rw [← eN] at b
  refine le_trans ratR ratPos t ?_
  refine ExpSmall.le_of_nn _ _ (ratR.mul (sub ratR (ratR.mul δ (hv ratR ratPos ratOF))
    (et ratR ratPos ratOF (ExpProdE.sumR ratR (fun _ => β) (P + 1)) (K1 + N1 + j + 1))) (two ratR))
    (ratPos.nn_mul _ _ b (nn_two ratR ratPos)) ?_
  unfold sub
  generalize et ratR ratPos ratOF (ExpProdE.sumR ratR (fun _ => β) (P + 1)) (K1 + N1 + j + 1) = e
  generalize hv ratR ratPos ratOF = h at h2 ⊢
  unfold two at h2 ⊢
  lib_lc ratR [h2] [δ]

end TruncErr

#print axioms TruncErr.halve_et
#print axioms TruncErr.T_le
#print axioms TruncErr.T_small

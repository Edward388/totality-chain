/-
  ym/ZNGBound — T45C-g5 step c15 (g5-4, part 4): the truncated Wilson integrals are bounded uniformly in the
  truncation order: there is M ≥ 0 (depending only on β and the box) with |Z_N(F)| ≤ C M for every N and every F
  with |F| ≤ C certified.  M = E_{N1}(B) + 2, B = 2β bA, from the monotonicity of the truncated exponential and the
  uniform tail bound of ym/ZCauchy.
    expR_mono     E_N(B) ≤ E_{N+d}(B) for B ≥ 0
    expR_unif     E_N(B) ≤ E_{N1}(B) + 2 for every N
    zng_bound     the statement above
  Lean 4 core only, no axioms.
-/
import ym.ZNGCauchy

namespace ZNGBound

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI LatBd LatLim ApproxCS Open.YangMillsC.RatORing
  ExpProdE

theorem tail_nn (B : Q) (hB : ratO.le ratR.zero B) (N d : Nat) :
    ratO.le ratR.zero (sumR ratR (fun j => ratR.mul (ExpRat.cfQ (j + (N + 1))) (LinkIntegral.pwR ratR B (j + (N + 1)))) d) :=
  ExpProdTail.sumR_nn ratR ratO _ (fun j => ratO.mul_nonneg _ _ (ExpRat.cfQ_nn _) (AreaLower.pw_nn ratR ratO B hB one_nn _)) d

theorem expR_mono (B : Q) (hB : ratO.le ratR.zero B) (N d : Nat) :
    ratO.le (expR ratR ExpRat.cfQ N B) (expR ratR ExpRat.cfQ (N + d) B) := by
  rw [ExpProdTail.tail_split ratR ExpRat.cfQ B N d]
  have t := tail_nn B hB N d
  have s := ratO.add_le_add _ _ _ _ (ratO.le_refl (expR ratR ExpRat.cfQ N B)) t
  rw [DetChain.add_zero'] at s
  exact s

/-- **the truncated exponential is bounded uniformly in the order** -/
theorem expR_unif (B : Q) (hB : ratO.le ratR.zero B) :
    ∃ N1, ∀ N, ratO.le (expR ratR ExpRat.cfQ N B)
      (ratR.add (expR ratR ExpRat.cfQ N1 B) (ratR.add ratR.one ratR.one)) := by
  have hBn : ratPos.nn B := nn_of_eq (by unfold sub; lib_ring) hB
  obtain ⟨N1, hN1⟩ := ZCauchy.tail_N1 B ratR.one hBn (LibOF.nn_one ratR ratPos) ExpRat.one_ne
  refine ⟨N1, fun N => ?_⟩
  have two_nn : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := by
    have s := ratO.add_le_add _ _ _ _ one_nn one_nn
    rw [DetChain.add_zero'] at s; exact s
  cases Nat.le_total N N1 with
  | inl h =>
    obtain ⟨d, hd⟩ := ZNGCauchy.le_dest h
    have m := expR_mono B hB N d
    rw [hd] at m
    have s := ratO.add_le_add _ _ _ _ m two_nn
    rw [DetChain.add_zero'] at s
    exact s
  | inr h =>
    obtain ⟨d, hd⟩ := ZNGCauchy.le_dest h
    rw [← hd, ExpProdTail.tail_split ratR ExpRat.cfQ B N1 d]
    exact ratO.add_le_add _ _ _ _ (ratO.le_refl _) (hN1 d)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **Z_N(F) is bounded uniformly in N and in F (relative to its certified bound)** -/
theorem zng_bound (hN : 0 < G.N) (H : Nat) (β : Q) (hβ : ratPos.nn β) :
    ∃ M, ratO.le ratR.zero M ∧ ∀ (F : MP) (C : Q), ratO.le ratR.zero C →
      BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) C F → ∀ N,
      Near (ratR.mul C M) (ZNG G h H β F N) ratR.zero := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  have hb : ratO.le ratR.zero (ratR.mul β (bA H)) := by
    have s := ExpProdTail.mul_le_l ratR ratO β hβ' (bA_nn H)
    rw [show ratR.mul β ratR.zero = ratR.zero by generalize β = x; lib_ring] at s
    exact s
  have hBv : ratO.le ratR.zero (evR ratR (fun _ => ratR.mul β (bA H)) (sumV ratR 2)) := by
    rw [sumV_ev]; exact ExpProdTail.sumR_nn ratR ratO _ (fun _ => hb) 2
  obtain ⟨N1, hN1⟩ := expR_unif _ hBv
  have hM : ratO.le ratR.zero (ratR.add (expR ratR ExpRat.cfQ N1 (evR ratR (fun _ => ratR.mul β (bA H)) (sumV ratR 2)))
      (ratR.add ratR.one ratR.one)) := by
    have e0 : ratO.le ratR.zero (expR ratR ExpRat.cfQ N1 (evR ratR (fun _ => ratR.mul β (bA H)) (sumV ratR 2))) :=
      ExpProdTail.sumR_nn ratR ratO _ (fun k => ratO.mul_nonneg _ _ (ExpRat.cfQ_nn k)
        (AreaLower.pw_nn ratR ratO _ hBv one_nn k)) (N1 + 1)
    have s := ratO.add_le_add _ _ _ _ e0 (by
      have s := ratO.add_le_add _ _ _ _ one_nn one_nn
      rw [DetChain.add_zero'] at s; exact s)
    rw [DetChain.add_zero'] at s; exact s
  refine ⟨_, hM, fun F C hC hF N => ?_⟩
  have t : ratO.le (ratR.neg (ratR.mul C (expR ratR ExpRat.cfQ N (evR ratR (fun _ => ratR.mul β (bA H)) (sumV ratR 2))))) (ZNG G h H β F N) ∧
      ratO.le (ZNG G h H β F N) (ratR.mul C (expR ratR ExpRat.cfQ N (evR ratR (fun _ => ratR.mul β (bA H)) (sumV ratR 2)))) := by
    rw [zng_rep G h hh H β F N]
    exact ExpTailI.I_bound ratR ratO ExpRat.cfQ (HaarGenE.haarGen G h hh (nLinks H)) one_nn ExpRat.cfQ_nn F C hF
      (fun _ => ratR.mul β (bA H)) (Xc G.N H β) (ZNGCauchy.bd_Xc G h hh hN H β hβ') (sumV ratR 2)
      (sumE_pos ratR ratO (fun p => ExpProdE.PE.v p) (fun _ => trivial) 2) N
  have u := ExpProdTail.mul_le_l ratR ratO C hC (hN1 N)
  obtain ⟨t1, t2⟩ := t
  generalize ZNG G h H β F N = z at t1 t2 ⊢
  generalize expR ratR ExpRat.cfQ N (evR ratR (fun _ => ratR.mul β (bA H)) (sumV ratR 2)) = x at t1 t2 u
  generalize ratR.add (expR ratR ExpRat.cfQ N1 (evR ratR (fun _ => ratR.mul β (bA H)) (sumV ratR 2)))
    (ratR.add ratR.one ratR.one) = M at u ⊢
  have t1' : ratPos.nn (sub ratR z (ratR.neg (ratR.mul C x))) := t1
  have t2' : ratPos.nn (sub ratR (ratR.mul C x) z) := t2
  have u' : ratPos.nn (sub ratR (ratR.mul C M) (ratR.mul C x)) := u
  exact ⟨nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ t2' u'),
    nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ t1' u')⟩

end

end ZNGBound

#print axioms ZNGBound.tail_nn
#print axioms ZNGBound.expR_mono
#print axioms ZNGBound.expR_unif
#print axioms ZNGBound.zng_bound

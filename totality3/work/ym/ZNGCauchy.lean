/-
  ym/ZNGCauchy — T45C-g5 step c13 (g5-4, part 3): the truncated Wilson integrals Z_N(F) of stmt/clay/WilsonG on the
  periodic box (every gauge group G with a Haar integral) are Cauchy in the truncation order N, with an index that
  depends only on β, the box and δ (not on the observable F, only on its certified bound C):
      for every δ > 0 there is N1 with |Z_m(F) − Z_n(F)| ≤ 4 C δ for all m, n ≥ N1 and all F with |F| ≤ C.
    bd_Xc        |X_p| ≤ β bA for the two half weights X₀ = βA, X₁ = β θA
    zng_step     |Z_{N1+d}(F) − Z_{N1}(F)| ≤ 2 C δ
    zng_cauchy   the statement above, in the Near form of ym/ApproxCS
  Lean 4 core only, no axioms.
-/
import ym.ZCauchy
import ym.ApproxCS

namespace ZNGCauchy

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI LatBd LatLim ApproxCS Open.YangMillsC.RatORing

/-- n ≤ m gives n + k = m (structural induction; core Nat.le.dest brings in propext) -/
theorem le_dest {n m : Nat} (h : n ≤ m) : ∃ k, n + k = m := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, congrArg Nat.succ hk⟩

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem bd_Xc (hN : 0 < G.N) (H : Nat) (β : Q) (hβ' : ratO.le ratR.zero β) (p : Nat) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (ratR.mul β (bA H)) (Xc G.N H β p) := by
  cases p with
  | zero => exact BoundE.bd_scale ratR ratO _ β (bA H) _ hβ' (bd_A2 G h hh H hN)
  | succ q => exact BoundE.bd_scale ratR ratO _ β (bA H) _ hβ' (bd_B2 G h hh H hN)

include hh in
theorem zng_step (hN : 0 < G.N) (H : Nat) (β : Q) (hβ : ratPos.nn β) (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N1, ∀ (F : MP) (C : Q), ratO.le ratR.zero C →
      BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) C F → ∀ d,
      ratO.le (ratR.neg (ratR.mul C (ratR.add δ δ))) (ratR.add (ZNG G h H β F (N1 + d)) (ratR.neg (ZNG G h H β F N1))) ∧
      ratO.le (ratR.add (ZNG G h H β F (N1 + d)) (ratR.neg (ZNG G h H β F N1))) (ratR.mul C (ratR.add δ δ)) := by
  have hβ' : ratO.le ratR.zero β := nn_of_eq (by unfold sub; lib_ring) hβ
  have hb : ratO.le ratR.zero (ratR.mul β (bA H)) := by
    have s := ExpProdTail.mul_le_l ratR ratO β hβ' (bA_nn H)
    rw [show ratR.mul β ratR.zero = ratR.zero by generalize β = x; lib_ring] at s
    exact s
  have hB : ratPos.nn (ExpProdE.evR ratR (fun _ => ratR.mul β (bA H)) (ExpProdE.sumV ratR 2)) := by
    rw [ExpProdE.sumV_ev]
    exact nn_of_eq (by unfold sub; lib_ring) (ExpProdTail.sumR_nn ratR ratO _ (fun _ => hb) 2)
  obtain ⟨N1, hN1⟩ := ZCauchy.I_cauchy (HaarGenE.haarGen G h hh (nLinks H)) (fun _ => ratR.mul β (bA H)) (Xc G.N H β)
    (bd_Xc G h hh hN H β hβ') (ExpProdE.sumV ratR 2) (ExpProdE.sumE_pos ratR ratO (fun p => ExpProdE.PE.v p) (fun _ => trivial) 2) hB δ hδ hδ0
  refine ⟨N1, fun F C hC hF d => ?_⟩
  rw [zng_rep G h hh H β F (N1 + d), zng_rep G h hh H β F N1]
  exact hN1 F C hC hF d

/-- **Z_N(F) is Cauchy in N, uniformly in F** -/
theorem zng_cauchy (hN : 0 < G.N) (H : Nat) (β : Q) (hβ : ratPos.nn β) (δ : Q) (hδ : ratPos.nn δ) (hδ0 : δ ≠ ratR.zero) :
    ∃ N1, ∀ (F : MP) (C : Q), ratO.le ratR.zero C →
      BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) C F → ∀ m n, N1 ≤ m → N1 ≤ n →
      Near (ratR.mul C (ratR.add (ratR.add δ δ) (ratR.add δ δ))) (ZNG G h H β F m) (ZNG G h H β F n) := by
  obtain ⟨N1, hN1⟩ := zng_step G h hh hN H β hβ δ hδ hδ0
  refine ⟨N1, fun F C hC hF m n hm hn => ?_⟩
  obtain ⟨a, ha⟩ := le_dest hm
  obtain ⟨b, hb⟩ := le_dest hn
  rw [← ha, ← hb]
  obtain ⟨a1, a2⟩ := hN1 F C hC hF a
  obtain ⟨b1, b2⟩ := hN1 F C hC hF b
  generalize ZNG G h H β F (N1 + a) = x at a1 a2 ⊢
  generalize ZNG G h H β F (N1 + b) = y at b1 b2 ⊢
  generalize ZNG G h H β F N1 = z at a1 a2 b1 b2
  have a1' : ratPos.nn (sub ratR (ratR.add x (ratR.neg z)) (ratR.neg (ratR.mul C (ratR.add δ δ)))) := a1
  have a2' : ratPos.nn (sub ratR (ratR.mul C (ratR.add δ δ)) (ratR.add x (ratR.neg z))) := a2
  have b1' : ratPos.nn (sub ratR (ratR.add y (ratR.neg z)) (ratR.neg (ratR.mul C (ratR.add δ δ)))) := b1
  have b2' : ratPos.nn (sub ratR (ratR.mul C (ratR.add δ δ)) (ratR.add y (ratR.neg z))) := b2
  exact ⟨nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ a2' b1'),
    nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ a1' b2')⟩

end

end ZNGCauchy

#print axioms ZNGCauchy.le_dest
#print axioms ZNGCauchy.bd_Xc
#print axioms ZNGCauchy.zng_step
#print axioms ZNGCauchy.zng_cauchy

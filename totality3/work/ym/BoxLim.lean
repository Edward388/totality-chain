/-
  ym/BoxLim — T45C-g5 step g5-9b, second half: the slack disappears when the box grows.  ym/FamLim.fam_lim gives, in a
  box that allows k doublings, the gap inequality with a slack e as soon as r B ≤ 2^{k+1} e.  Given e this holds for
  some k (ℚ is archimedean).  If the correlations A_K, B_K of the boxes converge to S, T (in the sense of ConvergesG of
  stmt/clay/YMClay: for every e, from some box on, eventually in the truncation) and the gap inequality r A_K + e ≥ B_K
  holds from some box on for every e > 0, then r S ≥ T without slack: the form of the clause MassGapG.
    choose_k    ∃ k, C ≤ (2^{k+1}) e
    Conv        convergence along the boxes
    gap_box     **r S − T ≥ 0 from the box inequalities with every slack**
  Lean 4 core only, no axioms.
-/
import ym.RnnEps
import ym.IrrList
import ym.CSGap

namespace BoxLim

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing CSGap

theorem natR_nn' (n : Nat) : ratPos.nn (Indep.natR ratR n) :=
  nn_of_eq (by unfold sub; lib_ring)
    (show ratPos.nn (sub ratR (Indep.natR ratR n) ratR.zero) from Geom.natR_nn ratR ratO IntBox.one_nn' n)

/-- **enough doublings beat every constant** -/
theorem choose_k (C e : Q) (he : qpos e) :
    ∃ k, ratO.le C (ratR.mul (Indep.natR ratR (ee k + ee k + 2)) e) := by
  obtain ⟨he0, hne⟩ := he
  have hi := ratOF.mul_inv e hne
  obtain ⟨n, hn⟩ := LibRatArch.rat_arch (ratR.mul C (ratOF.inv e))
  rw [IrrList.cast_natR n] at hn
  have hn' : ratPos.nn (sub ratR (Indep.natR ratR n) (ratR.mul C (ratOF.inv e))) := hn
  have hle : n ≤ ee n + ee n + 2 :=
    Nat.le_trans (ee_ge n) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have m : ratPos.nn (sub ratR (Indep.natR ratR (ee n + ee n + 2)) (Indep.natR ratR n)) :=
    Geom.natR_mono ratR ratO IntBox.one_nn' _ _ hle
  have s := ratPos.nn_mul _ _ (ratPos.nn_add _ _ m hn') he0
  refine ⟨n, ?_⟩
  show ratPos.nn (sub ratR (ratR.mul (Indep.natR ratR (ee n + ee n + 2)) e) C)
  refine nn_of_eq ?_ s
  generalize Indep.natR ratR (ee n + ee n + 2) = x
  generalize Indep.natR ratR n = y
  have c1 : ratR.mul (ratR.add (sub ratR x y) (sub ratR y (ratR.mul C (ratOF.inv e)))) e =
      sub ratR (ratR.mul x e) (ratR.mul C (ratR.mul e (ratOF.inv e))) := by
    generalize ratOF.inv e = j
    unfold sub
    lib_ring
  rw [c1, hi]
  unfold sub
  lib_ring

/-- the box sequences A k converge to S, as in ConvergesG -/
def Conv (A : Nat → RS) (S : RS) : Prop :=
  ∀ e, qpos e → ∃ K, ∀ k, K ≤ k → ∃ N0, ∀ N, N0 ≤ N → qclose e (A k N) (S N)

/-- **the gap inequality in the limit of the boxes, without slack** -/
theorem gap_box (A B : Nat → RS) (S T : RS) (r : Q) (hr0 : ratPos.nn r) (hr1 : ratPos.nn (sub ratR ratR.one r))
    (hA : Conv A S) (hB : Conv B T)
    (hgap : ∀ e, qpos e → ∃ K, ∀ k, K ≤ k →
      RNonneg (fun N => ratR.add (ratR.add (ratR.mul r (A k N)) e) (ratR.neg (B k N)))) :
    RNonneg (rSub (rScale r S) T) := by
  refine RnnEps.rnn_eps _ (fun e he => ?_)
  have hd := LibCauchy.half_pos ratR ratPos ratOF he
  have ed := LibCauchy.half_add ratR ratPos ratOF he
  have hq := LibCauchy.half_pos ratR ratPos ratOF hd
  have eq := LibCauchy.half_add ratR ratPos ratOF hd
  generalize LibCauchy.half ratR ratPos ratOF (LibCauchy.half ratR ratPos ratOF e) = q at hq eq
  generalize LibCauchy.half ratR ratPos ratOF e = d at hd ed eq
  obtain ⟨K1, h1⟩ := hA q hq
  obtain ⟨K2, h2⟩ := hB q hq
  obtain ⟨K3, h3⟩ := hgap d hd
  have l1 : K1 ≤ K1 + K2 + K3 := Nat.le_trans (Nat.le_add_right K1 K2) (Nat.le_add_right _ K3)
  have l2 : K2 ≤ K1 + K2 + K3 := Nat.le_trans (Nat.le_add_left K2 K1) (Nat.le_add_right _ K3)
  have l3 : K3 ≤ K1 + K2 + K3 := Nat.le_add_left K3 (K1 + K2)
  obtain ⟨N1, g1⟩ := h1 _ l1
  obtain ⟨N2, g2⟩ := h2 _ l2
  intro t ht
  obtain ⟨N3, g3⟩ := h3 _ l3 t ht
  refine ⟨N1 + N2 + N3, fun N hN => ?_⟩
  have c1 := g1 N (Nat.le_trans (Nat.le_trans (Nat.le_add_right N1 N2) (Nat.le_add_right _ N3)) hN)
  have c2 := g2 N (Nat.le_trans (Nat.le_trans (Nat.le_add_left N2 N1) (Nat.le_add_right _ N3)) hN)
  have c3 := g3 N (Nat.le_trans (Nat.le_add_left N3 (N1 + N2)) hN)
  -- A − S ≤ q, T − B ≤ q
  have p1 : ratPos.nn (sub ratR q (sub ratR (A (K1 + K2 + K3) N) (S N))) := c1.1
  have p2 : ratPos.nn (sub ratR q (sub ratR (T N) (B (K1 + K2 + K3) N))) := c2.2
  have p3 : ratPos.nn (sub ratR (ratR.add (ratR.add (ratR.mul r (A (K1 + K2 + K3) N)) d)
    (ratR.neg (B (K1 + K2 + K3) N))) (ratR.neg t)) := c3
  show ratPos.nn (sub ratR (ratR.add (ratR.add (ratR.mul r (S N)) (ratR.neg (T N))) e) (ratR.neg t))
  have m1 := ratPos.nn_mul _ _ hr0 p1
  have m2 := ratPos.nn_mul _ _ hr1 hq.1
  refine nn_of_eq ?_ (ratPos.nn_add _ _ (ratPos.nn_add _ _ m1 m2) (ratPos.nn_add _ _ p2 p3))
  rw [← ed, ← eq]
  generalize A (K1 + K2 + K3) N = a
  generalize B (K1 + K2 + K3) N = b
  generalize S N = s
  generalize T N = u
  unfold sub
  lib_ring

end BoxLim

#print axioms BoxLim.choose_k
#print axioms BoxLim.gap_box

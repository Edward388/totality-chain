/-
  ym/TimeClu — T45, CL3 (finite space box): clustering in the time direction at every coupling.
  The box has the space sides L (each at least 2) and 2n + 2 time steps, g ≥ 0 is any coupling and the signs σ lie in [−1, 1].
    loss_eps   for every ε in (0, 1] and all large T,  A(T)² ≤ (1 + ε) A(2T)
    time_clu   **for every δ in (0, 1] there is q0 such that for every q ≥ q0 the connected correlation of two products of plaquettes with
               2q + 2 free time steps between them on both sides is at most δ in absolute value**
  The products are any products of plaquettes in m + 1 and m' + 1 successive times, m + m' even, and q0 does not depend on them.
  No closed box is assumed.  q0 depends on the space box; the rate behind it (ym/TimeBox) is exponentially small in the volume of the slice.
  The inequalities are those of the limits of the truncation, multiplied by A(T)².  Lean 4 core only, no axioms.
-/
import ym.TimeBox
import ym.CorrBox

namespace TimeClu

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing BoxKer LimLe GSeq
open YMChain (Pos)
open RadMom (ab)
open BoxDbl (An)
open ClosedStep (cm sq cm_le cm_mono Nb)
open PairBox (t1 t2)
open ObsBox (Ob Ok)
open CorrBox (Dc corr_box)
open WedgeLoss (hf hf2)
open TimeGap (hf_nn)
open TimeBox (hf_pos)

theorem eps_a (h ε z : Q) (e : ratR.add h h = ratR.one) (h0 : ratO.le ratR.zero h) (ε0 : ratO.le ratR.zero ε) (ε1 : ratO.le ε ratR.one) (z0 : ratO.le ratR.zero z) :
    ratO.le z (ratR.mul (ratR.add ratR.one ε) (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul ε h))) z)) := by
  have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ε0 h0) (UVRec.to_sub ratR ratO _ _ ε1)) z0
  refine UVRec.of_cert ratR ratO _ _ _ a ?_
  have k : ratR.mul ε z = ratR.mul (ratR.add h h) (ratR.mul ε z) := by
    rw [e]
    exact (ratR.one_mul _).symm
  rw [show ratR.add (ratR.mul (ratR.add ratR.one ε) (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul ε h))) z)) (ratR.neg z) =
    ratR.add (ratR.mul ε z) (ratR.neg (ratR.mul (ratR.mul ε h) (ratR.mul (ratR.add ratR.one ε) z))) by lib_ring, k]
  lib_ring

theorem eps_b (h δ : Q) (e : ratR.add h h = ratR.one) (d0 : ratO.le ratR.zero δ) (ε1 : ratO.le (ratR.mul (ratR.mul h h) δ) ratR.one) (h0 : ratO.le ratR.zero h) :
    ratO.le (ratR.add (ratR.mul (ratR.mul (ratR.mul h h) δ) (ratR.add ratR.one (ratR.mul (ratR.mul h h) δ))) (ratR.mul (ratR.mul (ratR.mul h h) δ) (ratR.add ratR.one (ratR.mul (ratR.mul h h) δ)))) δ := by
  have p := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h0 h0) d0
  have k : δ = ratR.mul (ratR.mul (ratR.add h h) (ratR.add h h)) δ := by
    rw [e]
    lib_ring
  have a := ratO.mul_nonneg _ _ p (UVRec.to_sub ratR ratO _ _ ε1)
  refine ratO.le_trans _ _ _ ?_ (R2aAbs.leq ratR ratO _ _ k.symm)
  exact UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ a a) (by lib_ring)

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one)
include hg hσ

/-- **the loss of the time doubling tends to 1** -/
theorem loss_eps (ε : Q) (hε : Pos ratR ratO ε) (ε1 : ratO.le ε ratR.one) : ∃ n0, ∀ n, Le (sq (An L g σ (t1 (n0 + n)))) (cm (ratR.add ratR.one ε) (An L g σ (t2 (n0 + n)))) := by
  obtain ⟨n0, h⟩ := TimeBox.time_gap L g σ hg hσ (ratR.mul ε hf) (HomPos.pos_mul _ _ hε hf_pos)
  exact ⟨n0, fun n => le_tran _ _ _ (le_of _ _ (fun m => eps_a hf ε _ hf2 hf_nn hε.1 ε1 (SphPos.sq0 (An L g σ (t1 (n0 + n)) m)))) (cm_le _ (LimLe.add_nn _ _ one_nn hε.1) _ _ (h n))⟩

/-- **clustering in the time direction, at every coupling, over every space box** -/
theorem time_clu (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (δ : Q) (hδ : Pos ratR ratO δ) (δ1 : ratO.le δ ratR.one) : ∃ q0, ∀ k q, q = q0 + k → ∀ (m m' s : Nat), m + m' = s + s →
    ∀ l1 l2 : Ob, Ok L m l1 → Ok L m' l2 →
    Le (Dc L g σ m q (t1 (q + q + 2 + s)) l1 l2) (cm δ (sq (An L g σ (t1 (q + q + 2 + s))))) ∧
      Le (fun i => ratR.neg (Dc L g σ m q (t1 (q + q + 2 + s)) l1 l2 i)) (cm δ (sq (An L g σ (t1 (q + q + 2 + s))))) := by
  have p := HomPos.pos_mul _ _ (HomPos.pos_mul _ _ hf_pos hf_pos) hδ
  have h1 : ratO.le hf ratR.one := ClosedCyc.le_dec (.l 5000) .o (by decide +kernel)
  have e1 : ratO.le (ratR.mul (ratR.mul hf hf) δ) ratR.one := TimeBox.m1 _ _ hδ.1 (TimeBox.m1 _ _ hf_nn h1 h1) δ1
  have fb := eps_b hf δ hf2 hδ.1 e1 hf_nn
  generalize ratR.mul (ratR.mul hf hf) δ = ε at p e1 fb
  obtain ⟨q0, h⟩ := loss_eps L g σ hg hσ ε p e1
  refine ⟨q0, fun k q hq m m' s hs l1 l2 o1 o2 => ?_⟩
  have hA := h k
  rw [← hq] at hA
  have hn : t1 (q + q + 2 + s) = m + (q + q + 1) + 1 + (m' + (q + q + 1) + 1) + 1 := by
    show q + q + 2 + s + (q + q + 2 + s) + 1 = _
    rw [show q + q + 2 + s + (q + q + 2 + s) + 1 = (s + s) + (q + q + q + q + 5) by lib_nat, ← hs]
    lib_nat
  have c := corr_box L g σ hg hσ hL m m' q q (q + q + 2 + s) l1 l2 o1 o2 hn (m' + q + m + 3) (m + q + m' + 3) (by lib_nat) (by lib_nat) ε ε p.1 p.1 hA hA
  have nb : Nb (sq (An L g σ (t1 (q + q + 2 + s)))) := ⟨LimLe.bd_mul _ _ (BoxDbl.an_bd L g σ hg hσ _) (BoxDbl.an_bd L g σ hg hσ _), fun i => SphPos.sq0 _⟩
  exact ⟨le_tran _ _ _ c.1 (cm_mono _ _ fb _ nb), le_tran _ _ _ c.2 (cm_mono _ _ fb _ nb)⟩

end

end TimeClu

#print axioms TimeClu.loss_eps
#print axioms TimeClu.time_clu

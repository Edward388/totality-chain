/-
  ym/RingPos — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 4): the pivots of a closed chain with a phase
  over the rational numbers, without the hypothesis on the inverses.
    vv_up    for m ≥ 0 the minors have v_{k+1} ≥ v_k + 1, so all v_{k+1} ≥ 1
    exist    **for every m ≥ 0 there are numbers r_k with v_k r_k = 1**: the hypothesis of ym/RingDet
    pos      the pivots of the sites 1, …, N are ≥ 0 and their product is v_{N+1} ≥ 1
    det      **the form of the closed chain of N + 1 sites is Σ_{k} p_k |φ_k − …|² + P |φ_0|² with (∏ p_k) P = dt m (N+1) + 2 − 2 co**
  Lean 4 core only, no axioms.
-/
import ym.RingDet
import ym.LineGap
import ym.WilsonZdE

namespace RingPos

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open GaussLoss (tw dt)
open RingDet (vv pv wv sqs Pl pp fr)

/-- **the minors grow** -/
theorem vv_up (m : Q) (hm : ratO.le ratR.zero m) : ∀ k, ratO.le ratR.one (ratR.add (vv ratR (ratR.add (tw ratR) m) (k + 1)) (ratR.neg (vv ratR (ratR.add (tw ratR) m) k))) ∧
    ratO.le ratR.zero (vv ratR (ratR.add (tw ratR) m) k)
  | 0 => ⟨R2aAbs.leq ratR ratO _ _ (by
      show ratR.one = ratR.add ratR.one (ratR.neg ratR.zero)
      lib_ring), ratO.le_refl _⟩
  | k + 1 => by
    obtain ⟨a, b⟩ := vv_up m hm k
    have a' := to_sub ratR ratO _ _ a
    have c : ratO.le ratR.zero (vv ratR (ratR.add (tw ratR) m) (k + 1)) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a' b) IntBox.one_nn') (by
      generalize vv ratR (ratR.add (tw ratR) m) (k + 1) = x
      generalize vv ratR (ratR.add (tw ratR) m) k = y
      lib_ring)
    refine ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a' (ratO.mul_nonneg _ _ hm c)) ?_, c⟩
    show ratR.add (ratR.add (ratR.add (ratR.mul (ratR.add (tw ratR) m) (vv ratR (ratR.add (tw ratR) m) (k + 1))) (ratR.neg (vv ratR (ratR.add (tw ratR) m) k))) (ratR.neg (vv ratR (ratR.add (tw ratR) m) (k + 1)))) (ratR.neg ratR.one) = _
    generalize vv ratR (ratR.add (tw ratR) m) (k + 1) = x
    generalize vv ratR (ratR.add (tw ratR) m) k = y
    unfold GaussLoss.tw
    lib_ring

theorem vv_one (m : Q) (hm : ratO.le ratR.zero m) (k : Nat) : ratO.le ratR.one (vv ratR (ratR.add (tw ratR) m) (k + 1)) := by
  obtain ⟨a, b⟩ := vv_up m hm k
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) b) ?_
  generalize vv ratR (ratR.add (tw ratR) m) (k + 1) = x
  generalize vv ratR (ratR.add (tw ratR) m) k = y
  lib_ring

theorem ne0 (a : Q) (h : ratO.le ratR.one a) : a ≠ ratR.zero := fun e =>
  PlaqW.succ_ne (ratR.add a (ratR.neg ratR.one)) (to_sub ratR ratO _ _ h) (by
    rw [e]
    lib_ring)

/-- a number ≥ 1 has an inverse ≥ 0 -/
theorem inv_ex (a : Q) (h : ratO.le ratR.one a) : ∃ b, ratR.mul a b = ratR.one ∧ ratO.le ratR.zero b := by
  have a0 := ratO.le_trans _ _ _ IntBox.one_nn' h
  have ne := ne0 a h
  exact ⟨WilsonZdE.ratF.inv a, WilsonZdE.ratF.mul_inv a ne, WilsonZdE.ratF.inv_pos a a0 ne⟩

/-- **the inverses** -/
theorem exist (m : Q) (hm : ratO.le ratR.zero m) : ∃ r : Nat → Q, ∀ k, ratR.mul (vv ratR (ratR.add (tw ratR) m) (k + 1)) (r (k + 1)) = ratR.one ∧ ratO.le ratR.zero (r (k + 1)) := by
  refine ⟨fun k => WilsonZdE.ratF.inv (vv ratR (ratR.add (tw ratR) m) k), fun k => ?_⟩
  have h := vv_one m hm k
  have ne := ne0 _ h
  exact ⟨WilsonZdE.ratF.mul_inv _ ne, WilsonZdE.ratF.inv_pos _ (ratO.le_trans _ _ _ IntBox.one_nn' h) ne⟩

/-- the pivots are not negative -/
theorem pos (m : Q) (hm : ratO.le ratR.zero m) (r : Nat → Q) (r0 : ∀ k, ratO.le ratR.zero (r (k + 1))) (k : Nat) : ratO.le ratR.zero (pv ratR (ratR.add (tw ratR) m) r k) :=
  ratO.mul_nonneg _ _ (vv_up m hm (k + 2)).2 (r0 k)

/-- **the closed chain with a phase over the rational numbers** -/
theorem det (m : Q) (hm : ratO.le ratR.zero m) (co si : Q) (u : ratR.add (ratR.mul co co) (ratR.mul si si) = ratR.one) (N : Nat) :
    ∃ r : Nat → Q, (∀ k, ratO.le ratR.zero (pv ratR (ratR.add (tw ratR) m) r k)) ∧ ratO.le ratR.one (pp ratR (ratR.add (tw ratR) m) r N) ∧
      ratR.mul (pp ratR (ratR.add (tw ratR) m) r N) (Pl ratR (ratR.add (tw ratR) m) r co N) = ratR.add (dt ratR m (N + 1)) (ratR.add (tw ratR) (ratR.neg (ratR.mul (tw ratR) co))) ∧
      ∀ a b : Nat → Q, a (N + 1) = ratR.add (ratR.mul co (a 0)) (ratR.neg (ratR.mul si (b 0))) → b (N + 1) = ratR.add (ratR.mul si (a 0)) (ratR.mul co (b 0)) →
        ratR.add (fr ratR m a N) (fr ratR m b N) = ratR.add (ratR.add (sqs ratR (ratR.add (tw ratR) m) r a N) (sqs ratR (ratR.add (tw ratR) m) r b N))
          (ratR.mul (Pl ratR (ratR.add (tw ratR) m) r co N) (ratR.add (ratR.mul (a 0) (a 0)) (ratR.mul (b 0) (b 0)))) := by
  obtain ⟨r, h⟩ := exist m hm
  have hr := fun k => (h k).1
  refine ⟨r, pos m hm r (fun k => (h k).2), ?_, RingDet.pivots ratR m r hr co N, fun a b ea eb => RingDet.ring ratR m r hr a b co si u N ea eb⟩
  rw [RingDet.pp_v ratR (ratR.add (tw ratR) m) r hr N]
  exact vv_one m hm N

end RingPos
#print axioms RingPos.vv_up
#print axioms RingPos.vv_one
#print axioms RingPos.inv_ex
#print axioms RingPos.exist
#print axioms RingPos.pos
#print axioms RingPos.det
#print axioms RingPos.ne0

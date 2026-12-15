/-
  ym/ObsNormCen — T45C-g5 step g5-8: ym/GapNormCen.gap_cen_s (the gap step for the scaled centred correlations
  s Γ_a(t), s ≥ 0, box-uniform constants) for an abstract time-indexed observable O with the hypotheses of
  ym/ObsCenD.
    gap_cen_sO   the gap step for s Γ of O
  Lean 4 core only, no axioms.
-/
import ym.ObsCenD
import ym.GapNormCen

namespace ObsNormCen

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP WSplit LinkIntegral Indep
  CSCenD CSGap ThetaDep LatVars GapNormCen

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the gap step for the scaled centred chain of an abstract observable** -/
theorem gap_cen_sO (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (O : Nat → MP) (w : Nat)
    (hV : ∀ t, t + w < K + 1 → VarsIn (PL G.N (K + 1)) (O t))
    (hθ : ∀ a b, a + w < K + 1 → a + b + 1 = 2 * K + 2 → PEq (subst (LatLim.sθL G.N (K + 1)) (O a)) (O b))
    (hBd : ∀ t, t < 2 * (K + 1) → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (O t))
    (hsym : ∀ a1 a2 b1 b2 k, a1 + k = a2 → a2 + w < K + 1 → a1 + b1 + 1 = 2 * K + 2 → a2 + b2 + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O a1) (O b2)) N = ZNG G h (K + 1) β (mpMul (O a2) (O b1)) N)
    (hsh : ∀ s k j i, s + k + w < K + 1 → j + k + w < K + 1 → i + (j + k) + 1 = 2 * K + 2 →
      ZNG G h (K + 1) β (mpMul (O s) (O i)) N = ZNG G h (K + 1) β (mpMul (O (s + k)) (O (i + k))) N)
    (hZ : ∀ t, t + w < K + 1 → ZNG G h (K + 1) β (O t) N = ZNG G h (K + 1) β (O 0) N)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (st : Nat) (h0 : tm 0 + st = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + st * (ee j + 1) = tm j)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (O a) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (O a) N) μ)
    (s : Q) (hs : ratO.le ratR.zero s)
    (E M B r D e : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (CSCenD.Ecen K β N pz μ) E)
    (hM0 : ratO.le ratR.zero M)
    (hM : ∀ j, j < k + 1 → ratO.le (ratR.mul s (ObsCenD.GcO G h K β N O a (tm j))) M)
    (hj : ∀ j, j < k + 1 → a + st * (ee j + 1) + st * (ee j + 1) + w < K + 1)
    (hC0B : ratO.le (ratR.add (ratR.mul s (ObsCenD.GcO G h K β N O a b))
      (ratR.add (ratR.mul s E) (ratR.mul s E))) B)
    (haB : ∀ j, j ≤ k + 1 → ratO.le (ratR.add (ratR.mul s (ObsCenD.GcO G h K β N O a (tm j)))
      (ratR.add (ratR.mul s E) (ratR.mul s E))) B)
    (hδ1 : ratO.le (CSGapN.dE (ratR.mul s E) M) ratR.one) (hr : ratO.le ratR.zero r) (he : ratO.le ratR.zero e)
    (hcl : ratO.le (ratR.add (ratR.mul s (ObsCenD.GcO G h K β N O a (tm (k + 1))))
        (ratR.add (ratR.mul s E) (ratR.mul s E)))
      (ratR.add (ratR.mul D (pwR ratR r (ee (k + 1) + 1))) (CSGapN.dE (ratR.mul s E) M)))
    (hL : ratO.le (ratR.mul r D) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hc : ratO.le (ratR.add (ratR.mul r (ratR.add (ratR.mul s (ObsCenD.GcO G h K β N O a b))
        (ratR.add (ratR.mul s E) (ratR.mul s E)))) e)
      (ratR.add (ratR.mul s (ObsCenD.GcO G h K β N O a (tm 0))) (ratR.add (ratR.mul s E) (ratR.mul s E)))) :
    ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE (ratR.mul s E) M) (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1))))) := by
  have hone : ratO.le ratR.zero ratR.one := nn_of_eq (by unfold sub; lib_ring) (LibOF.nn_one ratR ratPos)
  have ha : a + w < K + 1 := Nat.lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right a (st * (ee 0 + 1))) (Nat.le_add_right _ (st * (ee 0 + 1)))) w)
    (hj 0 (Nat.succ_pos k))
  have hC0 := ObsCenD.c0_nn_cen G h hh hgrp hOX hN hB K β hβ N O w hV hθ hBd hsym hsh hZ a b ha eab
    pz μ hpz ez hm1 hm2 E hE hTE
  have hC0s : ratO.le ratR.zero (ratR.add (ratR.mul s (ObsCenD.GcO G h K β N O a b))
      (ratR.add (ratR.mul s E) (ratR.mul s E))) := by
    have t := ratO.mul_nonneg _ _ hs hC0
    refine TMZ.nn_eq ratR ratO _ _ ?_ t
    lib_ring
  have hEq : ratO.le ratR.zero E := nn_of_eq (by unfold sub; lib_ring) hE
  have hsE : ratO.le ratR.zero (ratR.mul s E) := ratO.mul_nonneg _ _ hs hEq
  have hsEn : ratPos.nn (ratR.mul s E) := nn_of_eq (by first | (unfold sub; lib_ring) | lib_ring) hsE
  have h4E : ratO.le ratR.zero (ratR.add (ratR.add (ratR.mul s E) (ratR.mul s E)) (ratR.add (ratR.mul s E) (ratR.mul s E))) :=
    TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ hsE hsE) (TMZ.nn_add ratR ratO _ _ hsE hsE)
  have hδ : ratO.le ratR.zero (CSGapN.dE (ratR.mul s E) M) :=
    TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h4E hM0) (ratO.mul_nonneg _ _ h4E hsE)
  have ha0 := ratO.le_trans _ _ _ (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hr hC0s) he) hc
  refine CSErr.gap_err ratR ratO hone
    (fun j => ratR.add (ratR.mul s (ObsCenD.GcO G h K β N O a (tm j))) (ratR.add (ratR.mul s E) (ratR.mul s E)))
    _ B (CSGapN.dE (ratR.mul s E) M) r D e k hC0s hC0B ha0 hδ hδ1 haB (fun j hjk => ?_) hr he hcl hL hc
  have hb := ObsCenD.u_mirrorT tm b st h0 (k + 1) htm j (Nat.le_of_lt hjk)
  have e2 : a + (tm (j + 1) + st * (ee j + 1) + st * (ee j + 1)) + 1 = 2 * K + 2 := by
    rw [htm j hjk, hb]; exact eab
  have cs := ObsCenD.cen_cs_err G h hh hgrp hOX hN hB K β hβ N O w hV hθ hBd hsym hsh hZ
    a (st * (ee j + 1)) (tm (j + 1)) (hj j hjk) e2 pz μ hpz ez hm1 hm2 E hE hE0 hTE
  rw [htm j hjk, hb] at cs
  exact CSChainD.shift_cs _ _ _ (ratR.mul s E) M hsEn (hM j hjk) (cs_mul _ _ _ E s cs)

end

end ObsNormCen

#print axioms ObsNormCen.gap_cen_sO

/-
  ym/GapNormCen — T45C-g5 step 7: the gap step of ym/CSCenD.gap_cen for the scaled centred correlations
  s Γ_a(t), s ≥ 0 (s = 1/Z_N(1)³ gives the normalised connected correlations ⟨U_a U_t⟩ − ⟨U_a⟩⟨U_t⟩, NormCen).
  Every input of the chain is homogeneous: the Cauchy–Schwarz step Γ² ≤ (Γ′ + 2E)(Γ″ + 2E) becomes
  (sΓ)² ≤ (sΓ′ + 2sE)(sΓ″ + 2sE), so the chain runs with the error E′ = sE and the bound M′ of sΓ, and its
  constants (B′, D′, e′) need no bound on Z_N(1) — the box-uniform form of the gap step.
    cs_mul        X² ≤ (Y + 2E)(Z + 2E) ⇒ (sX)² ≤ (sY + 2sE)(sZ + 2sE)
    gap_cen_s     the gap step for s Γ
  Lean 4 core only, no axioms.
-/
import ym.CSCenD

namespace GapNormCen

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP WSplit CSPlaq LinkIntegral Indep
  CSCenD CSGap

theorem cs_mul (X Y Z E s : Q)
    (h : ratO.le (ratR.mul X X) (ratR.mul (ratR.add Y (ratR.add E E)) (ratR.add Z (ratR.add E E)))) :
    ratO.le (ratR.mul (ratR.mul s X) (ratR.mul s X))
      (ratR.mul (ratR.add (ratR.mul s Y) (ratR.add (ratR.mul s E) (ratR.mul s E)))
        (ratR.add (ratR.mul s Z) (ratR.add (ratR.mul s E) (ratR.mul s E)))) := by
  have t := TMZ.nn_sub_of_le ratR ratO _ _ h
  have m := ratO.mul_nonneg _ _ (HaarGenS.sq_nn s) t
  refine RatioGap.le_of_sub ratR ratO _ _ (TMZ.nn_eq ratR ratO _ _ ?_ m)
  lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the gap step for the scaled centred plaquette chain** -/
theorem gap_cen_s (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (hB : 0 < 2 * G.N * G.N)
    (K : Nat) (β : Q) (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (h0 : tm 0 + 1 = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + (ee j + 1) = tm j)
    (pz μ : Q) (hpz : ratO.le ratR.zero pz)
    (ez : ZNG G h (K + 1) β (mpC oneQ) N = pz ∨ ZNG G h (K + 1) β (mpC oneQ) N = ratR.neg pz)
    (hm1 : ratO.le (ratR.neg μ) (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N))
    (hm2 : ratO.le (ZNG G h (K + 1) β (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) N) μ)
    (s : Q) (hs : ratO.le ratR.zero s)
    (E M B r D e : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (Ecen K β N pz μ) E)
    (hM0 : ratO.le ratR.zero M)
    (hM : ∀ j, j < k + 1 → ratO.le (ratR.mul s (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm j))) M)
    (hj : ∀ j, j < k + 1 → a + (ee j + 1) < K + 1)
    (hC0B : ratO.le (ratR.add (ratR.mul s (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a b))
      (ratR.add (ratR.mul s E) (ratR.mul s E))) B)
    (haB : ∀ j, j ≤ k + 1 → ratO.le (ratR.add (ratR.mul s (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm j)))
      (ratR.add (ratR.mul s E) (ratR.mul s E))) B)
    (hδ1 : ratO.le (CSGapN.dE (ratR.mul s E) M) ratR.one) (hr : ratO.le ratR.zero r) (he : ratO.le ratR.zero e)
    (hcl : ratO.le (ratR.add (ratR.mul s (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm (k + 1))))
        (ratR.add (ratR.mul s E) (ratR.mul s E)))
      (ratR.add (ratR.mul D (pwR ratR r (ee (k + 1) + 1))) (CSGapN.dE (ratR.mul s E) M)))
    (hL : ratO.le (ratR.mul r D) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hc : ratO.le (ratR.add (ratR.mul r (ratR.add (ratR.mul s (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a b))
        (ratR.add (ratR.mul s E) (ratR.mul s E)))) e)
      (ratR.add (ratR.mul s (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm 0))) (ratR.add (ratR.mul s E) (ratR.mul s E)))) :
    ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (CSGapN.dE (ratR.mul s E) M) (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1))))) := by
  have hone : ratO.le ratR.zero ratR.one := nn_of_eq (by unfold sub; lib_ring) (LibOF.nn_one ratR ratPos)
  have ha : a < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hj 0 (Nat.succ_pos k))
  have hC0 := c0_nn_cen G h hh hgrp hOX hN hB K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν a b ha eab
    pz μ hpz ez hm1 hm2 E hE hTE
  have hC0s : ratO.le ratR.zero (ratR.add (ratR.mul s (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a b))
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
    (fun j => ratR.add (ratR.mul s (Gc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm j))) (ratR.add (ratR.mul s E) (ratR.mul s E)))
    _ B (CSGapN.dE (ratR.mul s E) M) r D e k hC0s hC0B ha0 hδ hδ1 haB (fun j hjk => ?_) hr he hcl hL hc
  have hb := CSChainD.u_mirror tm b h0 (k + 1) htm j (Nat.le_of_lt hjk)
  have e2 : a + (tm (j + 1) + (ee j + 1) + (ee j + 1)) + 1 = 2 * K + 2 := by
    rw [htm j hjk, hb]; exact eab
  have cs := cen_cs_err G h hh hgrp hOX hN hB K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν
    a (ee j + 1) (tm (j + 1)) (hj j hjk) e2 pz μ hpz ez hm1 hm2 E hE hE0 hTE
  rw [htm j hjk, hb] at cs
  exact CSChainD.shift_cs _ _ _ (ratR.mul s E) M hsEn (hM j hjk) (cs_mul _ _ _ E s cs)

end

end GapNormCen

#print axioms GapNormCen.cs_mul
#print axioms GapNormCen.gap_cen_s

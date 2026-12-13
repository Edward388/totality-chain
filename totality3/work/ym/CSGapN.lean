/-
  ym/CSGapN — T45C-g5 step 6d, assembly at a fixed truncation order N: the iterated Cauchy–Schwarz chain of the
  plaquette correlations (ym/CSChainD) fed into the gap step with clustering (CSErr.gap_err).
  With cc(t) = Z_N(w_a · w_t), the mirror b of a, upper times u j = b − 2ʲ, an error E ≥ T_N (E > 0), a bound
  cc(u j) ≤ M (M ≥ 0), Aⱼ = cc(u j) + 2E, C₀ = cc(b) + 2E and δ = 4EM + 4E² ≤ 1:
  if C₀, Aⱼ ≤ B (j ≤ k+1), a + 2ʲ < H (j ≤ k), the clustering A_{k+1} ≤ D r^{2^{k+1}} + δ, the margin
  r D ≤ (2^{k+1}) e and the assumption A₀ ≥ r C₀ + e hold, then  e^{2^{k+1}} ≤ δ (W_{k+1} + B^{2^{k+1}−1}).
    cc, dE        the correlation and the error δ
    c0_nn         C₀ ≥ 0 (the reflection form at (1, 0))
    gap_plaq      the statement above
  Lean 4 core only, no axioms.
-/
import ym.CSChainD
import ym.CSErr

namespace CSGapN

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP CSPlaq
  CSGap LinkIntegral Indep

/-- the plaquette correlation Z_N(w_a · w_t) -/
def cc (G : GG) (h : MP → Q) (K : Nat) (β : Q) (N c1 c2 c3 ν d1 d2 d3 a t : Nat) : Q :=
  ZNG G h (K + 1) β (mpMul (wT G.N (K + 1) a c1 c2 c3 ν d1 d2 d3) (wT G.N (K + 1) t c1 c2 c3 ν d1 d2 d3)) N

/-- the chain error δ = 4EM + 4E² -/
def dE (E M : Q) : Q :=
  ratR.add (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) M) (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) E)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- C₀ = cc(b) + 2E ≥ 0 -/
theorem c0_nn (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a b : Nat) (ha : a < K + 1) (eab : a + b + 1 = 2 * K + 2)
    (E : Q) (hE : ratPos.nn E) (hTE : ratO.le (LatLimU.TN (K + 1) β N) E) :
    ratO.le ratR.zero (ratR.add (cc G h K β N c1 c2 c3 ν d1 d2 d3 a b) (ratR.add E E)) := by
  have e : a + (b + 0 + 0) + 1 = 2 * K + 2 := eab
  have f := CSPlaqD.plaq_formErr G h hh hgrp hOX hN K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν
    a 0 b ha e
  have p : ratPos.nn (ratR.add (cc G h K β N c1 c2 c3 ν d1 d2 d3 a b) E) :=
    CSErrQ.p_lower _ _ _ _ (CSErrQ.formErr_mono _ _ _ _ _ hTE f)
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ p hE)

include hh in
/-- **the gap step for the plaquette chain at a fixed truncation order** -/
theorem gap_plaq (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N : Nat) (c1 c2 c3 ν d1 d2 d3 : Nat)
    (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1)) (k1 : d1 < 2 * (K + 1))
    (k2 : d2 < 2 * (K + 1)) (k3 : d3 < 2 * (K + 1)) (hν0 : ν ≠ 0) (hν : ν < 4)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (tm : Nat → Nat) (h0 : tm 0 + 1 = b)
    (k : Nat) (htm : ∀ j, j < k + 1 → tm (j + 1) + (ee j + 1) = tm j)
    (E M B r D e : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (LatLimU.TN (K + 1) β N) E)
    (hM0 : ratO.le ratR.zero M)
    (hM : ∀ j, j < k + 1 → ratO.le (cc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm j)) M)
    (hj : ∀ j, j < k + 1 → a + (ee j + 1) < K + 1)
    (hC0B : ratO.le (ratR.add (cc G h K β N c1 c2 c3 ν d1 d2 d3 a b) (ratR.add E E)) B)
    (haB : ∀ j, j ≤ k + 1 → ratO.le (ratR.add (cc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm j)) (ratR.add E E)) B)
    (hδ1 : ratO.le (dE E M) ratR.one) (hr : ratO.le ratR.zero r) (he : ratO.le ratR.zero e)
    (hcl : ratO.le (ratR.add (cc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm (k + 1))) (ratR.add E E))
      (ratR.add (ratR.mul D (pwR ratR r (ee (k + 1) + 1))) (dE E M)))
    (hL : ratO.le (ratR.mul r D) (ratR.mul (natR ratR (ee k + ee k + 2)) e))
    (hc : ratO.le (ratR.add (ratR.mul r (ratR.add (cc G h K β N c1 c2 c3 ν d1 d2 d3 a b) (ratR.add E E))) e)
      (ratR.add (cc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm 0)) (ratR.add E E))) :
    ratO.le (pwR ratR e (ee k + ee k + 2))
      (ratR.mul (dE E M) (ratR.add (CSErr.wErr ratR B (k + 1)) (pwR ratR B (ee (k + 1))))) := by
  have hone : ratO.le ratR.zero ratR.one := nn_of_eq (by unfold sub; lib_ring) (LibOF.nn_one ratR ratPos)
  have ha : a < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hj 0 (Nat.succ_pos k))
  have hC0 := c0_nn G h hh hgrp hOX hN K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν a b ha eab E hE hTE
  have hEq : ratO.le ratR.zero E := nn_of_eq (by unfold sub; lib_ring) hE
  have h4E : ratO.le ratR.zero (ratR.add (ratR.add E E) (ratR.add E E)) :=
    TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ hEq hEq) (TMZ.nn_add ratR ratO _ _ hEq hEq)
  have hδ : ratO.le ratR.zero (dE E M) :=
    TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h4E hM0) (ratO.mul_nonneg _ _ h4E hEq)
  have ha0 := ratO.le_trans _ _ _ (TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ hr hC0) he) hc
  exact CSErr.gap_err ratR ratO hone (fun j => ratR.add (cc G h K β N c1 c2 c3 ν d1 d2 d3 a (tm j)) (ratR.add E E))
    _ B (dE E M) r D e k hC0 hC0B ha0 hδ hδ1 haB
    (fun j hjk => CSChainD.chain_cs G h hh hgrp hOX hN K β hβ N c1 c2 c3 ν d1 d2 d3 h1 h2 h3 k1 k2 k3 hν0 hν
      a b eab tm h0 (k + 1) htm E M hE hE0 hTE hM j hjk (hj j hjk))
    hr he hcl hL hc

end

end CSGapN

#print axioms CSGapN.c0_nn
#print axioms CSGapN.gap_plaq

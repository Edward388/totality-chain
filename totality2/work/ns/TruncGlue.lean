/-
  ns/TruncGlue.lean — T37 cycle 1866 (goal G859c, conditional gluing): a finite-time truncation estimate on [0, t₂]
  and the time-uniform estimate after t₂ (TruncUniform0.trunc_uniform0_from) combine to an estimate on [0, ∞):
    glue_alg    V·X ≤ V·Y + K, P·Y ≤ Rr  ⇒  P·(V·X) ≤ V·Rr + P·K   (P, V ≥ 0)
    trunc_glue  if ν^{t₂}·Q_d(t₂) ≤ Rr (any finite-time estimate, e.g. TruncRate3.trunc_rate3 at T = t₂) and the
                smallness hypotheses of trunc_uniform0_from hold at t₂, then for every n
                ν^{t₂}·ν²·Q_d(t₂ + n) ≤ ν²·Rr + ν^{t₂}·iR·κ·2Q₂(A, t₂).
  The finite-time bound Rr is a hypothesis: for large data it needs H² bounds on [0, t₂] uniform in the fine
  truncation, which is not proved here.
  Lean 4 core plus ns/TruncUniform0.
-/
import ns.TruncUniform0

namespace TruncGlue
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3 SchemeTele TruncDampSum TruncUniform TruncUniform0

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem glue_alg (P V X Y Kc Rr : R) (hP : O.nn P) (hV : O.nn V) (u : Le K O.toCone (K.mul V X) (K.add (K.mul V Y) Kc))
    (r : Le K O.toCone (K.mul P Y) Rr) : Le K O.toCone (K.mul P (K.mul V X)) (K.add (K.mul V Rr) (K.mul P Kc)) := by
  refine le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone P _ _ hP u) (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone V _ _ hV r) (le_refl' K O.toCone _)))
  lib_ring

include mul_inv h10 in
theorem trunc_glue (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R) (t2 : Nat)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (hQA : Le K O.toCone (QH K ν h kz l (fun t => A (t2 + t)) 0) (K.mul ν Aa))
    (smallB : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz (l.filter (lowB Rc kz)) (fun t => B (t2 + t)) 0)) (K.mul ν (K.mul ν ν)))
    (hQB : Le K O.toCone (QH K ν h kz (l.filter (lowB Rc kz)) (fun t => B (t2 + t)) 0) (K.mul ν Aa))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν)) (n : Nat)
    (small2 : Le K O.toCone (K.mul (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) (QH K ν h kz l (fun t => A (t2 + t)) 0))
      (K.mul ν (K.mul ν ν)))
    (Rr : R) (hfin : Le K O.toCone (K.mul (pwr K ν t2) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) t2)) Rr) :
    Le K O.toCone (K.mul (pwr K ν t2) (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t)))) n)))
      (K.add (K.mul (K.mul ν ν) Rr) (K.mul (pwr K ν t2) (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l (fun t => A (t2 + t)) 0))))) :=
  glue_alg K O (pwr K ν t2) (K.mul ν ν) _ _ _ Rr (EnstGronwall.pwr_nn K O ν hν t2) (O.nn_sq ν)
    (trunc_uniform0_from K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa iR hh hν hν0 hAa hiRn hiR A B t2
      hA hB hQA smallB hQB hsm n small2) hfin

end Gen
end TruncGlue

#print axioms TruncGlue.glue_alg
#print axioms TruncGlue.trunc_glue

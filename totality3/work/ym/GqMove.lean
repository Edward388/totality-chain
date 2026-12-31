/-
  ym/GqMove — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-7e): the polynomial weight of the small fields at a
  moved configuration.
    q_mono    q of ym/PolyCut is monotone in u
    q_shift   for 1 + u ≤ 2 u' + ε:  (1 − (M ε)^M') q(u) ≤ q(u')  (either u ≤ u', or u' ≥ 1 − ε and q(u') is close to 1)
    gq_move   **(1 − (M ε)^M') g_{4ρ}(z) ≤ g_ρ(z γ)** for a displacement γ of size t in every link, ε = 2 ρ |P| 20 t²
  Here g_ρ = q(1 − ρ E) is the weight of ym/PolySg and E(z γ) ≤ 2 E(z) + 20 |P| t² is ShiftCut.en_move.  This is the hypothesis on the
  weights of HolCut.shiftc up to the constant factor; the indicator of ym/SliceCut has no such comparison with a polynomial on the right.
  The one-variable part over every ordered commutative ring, the rest over the rationals.  Lean 4 core only, no axioms.
-/
import ym.PolySg

namespace GqMove

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert to_sub nn_add)
open TwistGap SheetSum GaussSum CellLoss PlaqMove FlatStep SliceGp
open SU2Char (cN)
open PolyCut (q)
open PolySg (uq gq)

section
open YMChain
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (h1 : O.le K.zero K.one) (M M' : Nat)

include h1 in
/-- q is monotone -/
theorem q_mono (u u' : R) (u0 : O.le K.zero u) (uu : O.le u u') (u1 : O.le u' K.one) : O.le (q K u M M') (q K u' M M') := by
  have pu := PolyCut.pw_mo K O h1 u u' u0 uu M
  have a0 := PolyCut.v_nn K O h1 u' (O.le_trans _ _ _ u0 uu) u1 M
  have ab : O.le (K.add K.one (K.neg (PolyCut.pw K u' M))) (K.add K.one (K.neg (PolyCut.pw K u M))) := by
    refine of_cert K O _ _ _ (to_sub K O _ _ pu) ?_
    generalize PolyCut.pw K u M = x
    generalize PolyCut.pw K u' M = y
    lib_ring
  have pm := PolyCut.pw_mo K O h1 _ _ a0 ab M'
  refine of_cert K O _ _ _ (to_sub K O _ _ pm) ?_
  unfold PolyCut.q
  generalize PolyCut.pw K (K.add K.one (K.neg (PolyCut.pw K u M))) M' = x
  generalize PolyCut.pw K (K.add K.one (K.neg (PolyCut.pw K u' M))) M' = y
  lib_ring

include h1 in
/-- **the weight at a point which is not much smaller** -/
theorem q_shift (u u' ε : R) (u0 : O.le K.zero u) (u1 : O.le u K.one) (u0' : O.le K.zero u') (u1' : O.le u' K.one) (ε0 : O.le K.zero ε)
    (h : O.le (K.add K.one u) (K.add (K.add u' u') ε)) :
    O.le (K.mul (K.add K.one (K.neg (PolyCut.pw K (K.mul (cN K M) ε) M'))) (q K u M M')) (q K u' M M') := by
  have cM := SU2CharExp.cN_nn K O h1 M
  have c0 : O.le K.zero (PolyCut.pw K (K.mul (cN K M) ε) M') := PolyCut.pw_nn K O h1 _ (O.mul_nonneg _ _ cM ε0) M'
  have q0 := PolyCut.q_nn K O h1 u u0 u1 M M'
  have q1 := PolyCut.q_le1 K O h1 u u0 u1 M M'
  have q0' := PolyCut.q_nn K O h1 u' u0' u1' M M'
  cases O.le_total u u' with
  | inl a =>
    have m := q_mono K O h1 M M' u u' u0 a u1'
    refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ m) (O.mul_nonneg _ _ c0 q0)) ?_
    generalize PolyCut.pw K (K.mul (cN K M) ε) M' = c
    generalize q K u M M' = x
    generalize q K u' M M' = y
    lib_ring
  | inr a =>
    have e : O.le (K.add K.one (K.neg u')) ε := by
      refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h) (to_sub K O _ _ a)) ?_
      lib_ring
    have me := ExpProdTail.mul_le_l K O (cN K M) cM e
    have pm := PolyCut.pw_mo K O h1 _ _ (O.mul_nonneg _ _ cM (to_sub K O _ _ u1')) me M'
    have ql := PolyCut.q_low K O h1 u' u0' u1' M M'
    have A := to_sub K O _ _ (O.le_trans _ _ _ ql pm)
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ q0 A) (O.mul_nonneg _ _ q0' (to_sub K O _ _ q1))) ?_
    generalize PolyCut.pw K (K.mul (cN K M) ε) M' = c
    generalize q K u M M' = x
    generalize q K u' M M' = y
    lib_ring
end

section
variable (n : Nat) (P : List (Nat × Nat × Nat × Nat)) (ρ : Q) (ρ0 : ratO.le ratR.zero ρ) (hρ : ratO.le (ratR.mul (ratR.add (ratR.add ρ ρ) (ratR.add ρ ρ)) (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one)
  (M M' : Nat) (t : Q) (t0 : ratO.le ratR.zero t)

include ρ0 hρ t0 in
/-- **the polynomial weight of a moved configuration** -/
theorem gq_move (z g : Cf ratR n) (dg : ∀ l, Dp ratR ratO t (vl ratR n g l)) :
    ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (PolyCut.pw ratR (ratR.mul (cN ratR M) (ratR.mul (ratR.add ρ ρ) (ratR.mul (cN ratR P.length) (ratR.mul (cN ratR 20) (ratR.mul t t))))) M'))) (gq n P (ratR.add (ratR.add ρ ρ) (ratR.add ρ ρ)) M M' z))
      (gq n P ρ M M' ((cfG ratR n).mu z g)) := by
  have r2 := nn_add ratR ratO _ _ ρ0 ρ0
  have r4 := nn_add ratR ratO _ _ r2 r2
  have cP := SU2CharExp.cN_nn ratR ratO one_nn P.length
  have C0 := nn_add ratR ratO _ _ cP cP
  have hρ' : ratO.le (ratR.mul ρ (ratR.add (cN ratR P.length) (cN ratR P.length))) ratR.one := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hρ) (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ r2 ρ0) C0)) ?_
    generalize (ratR.add (cN ratR P.length) (cN ratR P.length)) = c
    lib_ring
  have ε0 : ratO.le ratR.zero (ratR.mul (ratR.add ρ ρ) (ratR.mul (cN ratR P.length) (ratR.mul (cN ratR 20) (ratR.mul t t)))) :=
    ratO.mul_nonneg _ _ r2 (ratO.mul_nonneg _ _ cP (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO one_nn 20) (ratO.mul_nonneg _ _ t0 t0)))
  have em := ShiftCut.en_move t t0 P (vl ratR n z) (vl ratR n g) (vl_un ratR n z) dg
  have cg : ratO.le (sm ratR (pl ratR (mv ratR (vl ratR n z) (vl ratR n g))) P) (sm ratR (pl ratR (vl ratR n ((cfG ratR n).mu z g))) P) := sm_mo ratR ratO _ _ P (fun p _ => R2aAbs.leq ratR ratO _ _ (by
    unfold FlatStep.pl FlatStep.mv
    rw [vl_mu, vl_mu, vl_mu, vl_mu]))
  refine q_shift ratR ratO one_nn M M' (uq n P (ratR.add (ratR.add ρ ρ) (ratR.add ρ ρ)) z) (uq n P ρ ((cfG ratR n).mu z g)) (ratR.mul (ratR.add ρ ρ) (ratR.mul (cN ratR P.length) (ratR.mul (cN ratR 20) (ratR.mul t t))))
    (PolySg.uq_nn n P _ r4 hρ z) (PolySg.uq_le1 n P _ r4 z) (PolySg.uq_nn n P ρ ρ0 hρ' _) (PolySg.uq_le1 n P ρ ρ0 _) ε0 ?_
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ r2 (to_sub ratR ratO _ _ em)) (ratO.mul_nonneg _ _ r2 (to_sub ratR ratO _ _ cg))) ?_
  unfold PolySg.uq SliceCut.df
  generalize (sm ratR (pl ratR (vl ratR n ((cfG ratR n).mu z g))) P) = S'
  generalize (sm ratR (pl ratR (mv ratR (vl ratR n z) (vl ratR n g))) P) = Sm
  generalize (sm ratR (pl ratR (vl ratR n z)) P) = S
  generalize (cN ratR P.length) = n0
  generalize (ratR.mul (cN ratR 20) (ratR.mul t t)) = c
  lib_ring
end

end GqMove

#print axioms GqMove.q_mono
#print axioms GqMove.q_shift
#print axioms GqMove.gq_move

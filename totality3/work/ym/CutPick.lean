/-
  ym/CutPick — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 9): the degree of the cut-off is chosen
  before the grid.
    pe       a power of a power is a power
    cM_1     the constant cM M of ym/CutMass is at least 1
    pick     **for 0 ≤ r < 1, K > 0 and every n, p, M' there are M and W₀ > 0 with (M' + 1) r^M ≤ K W₀^p, such that W₀ is below every number I
             with 1/2 ≤ (cM M)^n I**
  With r = 1 − ρ e₂, I the weight of the cut-off (CutMass.cut_mass), p = 2 m + 2 and K from the constant of MixExp.mx_ex the error outside the
  small set is below the allowed error.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CutMass

namespace CutPick

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open SU2Char (cN)
open BallMass (cn0 cn1 pw_nn pw_ad)
open PolyGeo (pw1 pwp geo)
open CutMass (cM yy cM_pw)

theorem pe (a : Nat) : ∀ n, ∃ e, ∀ x : Q, PolyCut.pw ratR (PolyCut.pw ratR x a) n = PolyCut.pw ratR x e
  | 0 => ⟨0, fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨e, h⟩ := pe a n
    exact ⟨a + e, fun x => by
      show ratR.mul (PolyCut.pw ratR x a) (PolyCut.pw ratR (PolyCut.pw ratR x a) n) = _
      rw [h x, pw_ad x e a]⟩

theorem mu1 (a b : Q) (ha : ratO.le ratR.one a) (hb : ratO.le ratR.one b) : ratO.le ratR.one (ratR.mul a b) :=
  of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ one_nn ha) (to_sub ratR ratO _ _ hb)) (to_sub ratR ratO _ _ ha)) (by lib_ring)

theorem pw_1 (a : Q) (ha : ratO.le ratR.one a) : ∀ n, ratO.le ratR.one (PolyCut.pw ratR a n)
  | 0 => ratO.le_refl _
  | n + 1 => mu1 _ _ ha (pw_1 a ha n)

theorem cn_1 (n : Nat) : ratO.le ratR.one (cN ratR (n + 1)) := of_cert ratR ratO _ _ _ (cn0 n) (by
  show ratR.add (ratR.add ratR.one (cN ratR n)) (ratR.neg ratR.one) = _
  lib_ring)

theorem cM_1 (M : Nat) : ratO.le ratR.one (cM M) := by
  have y1 : ratO.le ratR.one (yy M) := by
    refine mu1 _ _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (cn0 256) (cn0 256)) ?_) (mu1 _ _ (cn_1 M) (cn_1 M))
    generalize cN ratR 256 = c
    lib_ring
  exact mu1 _ _ (cn_1 3) (mu1 _ _ y1 (mu1 _ _ y1 y1))

/-- the last step -/
theorem fin (a G s j K u : Q) (j0 : ratO.le ratR.zero j) (hj : ratR.mul G j = ratR.one) (h : ratO.le (ratR.mul (ratR.mul a G) s) (ratR.mul K u)) :
    ratO.le (ratR.mul a s) (ratR.mul K (ratR.mul u j)) := by
  have c := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) j0
  have e : ratR.mul a s = ratR.mul (ratR.mul a s) (ratR.mul G j) := by
    rw [hj]
    lib_ring
  rw [e]
  exact of_cert ratR ratO _ _ _ c (by lib_ring)

/-- **the degree and the weight** -/
theorem pick (r : Q) (r0 : ratO.le ratR.zero r) (r1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg r))) (n p M' : Nat) (K h : Q) (hK : Pos ratR ratO K)
    (h0 : Pos ratR ratO h) (h1 : ratO.le h ratR.one) :
    ∃ (M : Nat) (W0 : Q), Pos ratR ratO W0 ∧ ratO.le W0 ratR.one ∧ ratO.le (ratR.mul (cN ratR (M' + 1)) (PolyCut.pw ratR r M)) (ratR.mul K (PolyCut.pw ratR W0 p)) ∧
      ∀ I : Q, ratO.le h (ratR.mul (PolyCut.pw ratR (cM M) n) I) → ratO.le W0 I := by
  obtain ⟨e1, he1⟩ := pe 6 n
  obtain ⟨e, he⟩ := pe e1 p
  have c1 : Pos ratR ratO (PolyCut.pw ratR (PolyCut.pw ratR (cM 0) n) p) := pwp _ (pwp _ (BallMass.pos_up _ _ LimLe.one_pos (cM_1 0)) n) p
  have D := B2Box.pos_mul ratR ratO _ _ (cn1 M') c1
  have i0 := SphPos.inv_pos _ D
  have i1 := LibRat.mul_invQ _ D.2
  have hp := pwp h h0 p
  obtain ⟨M, hM⟩ := geo r r0 r1 e _ (B2Box.pos_mul ratR ratO _ _ (B2Box.pos_mul ratR ratO _ _ hK hp) i0)
  have B1 := pw_1 _ (cM_1 M) n
  have B0 := BallMass.pos_up _ _ LimLe.one_pos B1
  have j0 := SphPos.inv_pos _ B0
  have j1 : ratR.mul (PolyCut.pw ratR (cM M) n) (invQ (PolyCut.pw ratR (cM M) n)) = ratR.one := LibRat.mul_invQ _ B0.2
  have G : PolyCut.pw ratR (PolyCut.pw ratR (cM M) n) p = ratR.mul (PolyCut.pw ratR (PolyCut.pw ratR (cM 0) n) p) (PolyCut.pw ratR (cN ratR (M + 1)) e) := by
    rw [cM_pw M, SmallVol.pw_mu, SmallVol.pw_mu, he1, he]
  have J : ratR.mul (PolyCut.pw ratR (PolyCut.pw ratR (cM M) n) p) (PolyCut.pw ratR (invQ (PolyCut.pw ratR (cM M) n)) p) = ratR.one := by
    rw [← SmallVol.pw_mu, j1, pw1]
  refine ⟨M, ratR.mul h (invQ (PolyCut.pw ratR (cM M) n)), B2Box.pos_mul ratR ratO _ _ h0 j0, ?_, ?_, fun I hI => ?_⟩
  · -- h j ≤ h j B = h ≤ 1
    have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h0.1 j0.1) (to_sub ratR ratO _ _ B1)
    generalize invQ (PolyCut.pw ratR (cM M) n) = j at j1 a ⊢
    generalize PolyCut.pw ratR (cM M) n = B at j1 a
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ a (by lib_ring)) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (?_ : ratR.mul h (ratR.mul B j) = h)) h1)
    rw [j1]
    lib_ring
  · rw [SmallVol.pw_mu]
    refine fin _ _ _ _ K _ (pw_nn _ j0.1 p) J ?_
    rw [G]
    have a := ratO.mul_nonneg _ _ D.1 (to_sub ratR ratO _ _ hM)
    generalize PolyCut.pw ratR (PolyCut.pw ratR (cM 0) n) p = k0 at i1 a ⊢
    generalize cN ratR (M' + 1) = m' at i1 a ⊢
    generalize invQ (ratR.mul m' k0) = i at i1 a
    generalize PolyCut.pw ratR (cN ratR (M + 1)) e = x at a ⊢
    generalize PolyCut.pw ratR r M = s at a ⊢
    generalize PolyCut.pw ratR h p = u at a ⊢
    have i1' : ratR.mul (ratR.mul m' k0) i = ratR.one := i1
    have e2 : ratR.mul (ratR.mul m' k0) (ratR.add (ratR.mul (ratR.mul K u) i) (ratR.neg (ratR.mul x s))) =
        ratR.add (ratR.mul (ratR.mul K u) (ratR.mul (ratR.mul m' k0) i)) (ratR.neg (ratR.mul (ratR.mul m' (ratR.mul k0 x)) s)) := by lib_ring
    rw [e2, i1'] at a
    exact of_cert ratR ratO _ _ _ a (by lib_ring)
  · have a := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ hI) j0.1
    generalize invQ (PolyCut.pw ratR (cM M) n) = j at j1 a ⊢
    generalize PolyCut.pw ratR (cM M) n = B at j1 a
    have e2 : ratR.mul (ratR.add (ratR.mul B I) (ratR.neg h)) j = ratR.add (ratR.mul I (ratR.mul B j)) (ratR.neg (ratR.mul h j)) := by lib_ring
    rw [e2, j1] at a
    exact of_cert ratR ratO _ _ _ a (by lib_ring)

end CutPick
#print axioms CutPick.pe
#print axioms CutPick.mu1
#print axioms CutPick.pw_1
#print axioms CutPick.cn_1
#print axioms CutPick.cM_1
#print axioms CutPick.fin
#print axioms CutPick.pick

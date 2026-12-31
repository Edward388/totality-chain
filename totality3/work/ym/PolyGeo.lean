/-
  ym/PolyGeo — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route c2, part 6): a geometric sequence is smaller than
  every negative power.
    bern     (1 − r) (N + 1) r^N ≤ 1 for 0 ≤ r ≤ 1
    geo      **for 0 ≤ r < 1, every p and every δ > 0 there is M with (M + 1)^p r^M ≤ δ**
  It is made for the choice of the degree M of the cut-off in ym/MixGrid.mx_gr: the error outside the small set is M' (1 − ρ e₂)^M, and it has to
  be small compared with a power of the weight of the cut-off, which decreases like a power of 1/M.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FibCut
import ym.SmallVol

namespace PolyGeo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open SU2Char (cN)
open BallMass (pw_ad pw_nn cn0 cn1)

theorem pw1 : ∀ p, PolyCut.pw ratR ratR.one p = ratR.one
  | 0 => rfl
  | p + 1 => (ratR.one_mul _).trans (pw1 p)

theorem pwp (x : Q) (h : Pos ratR ratO x) : ∀ p, Pos ratR ratO (PolyCut.pw ratR x p)
  | 0 => LimLe.one_pos
  | p + 1 => B2Box.pos_mul ratR ratO _ _ h (pwp x h p)

section
variable (r : Q) (r0 : ratO.le ratR.zero r) (r1 : ratO.le r ratR.one)

include r0 r1 in
/-- Bernoulli -/
theorem ber : ∀ N, ratO.le (ratR.mul (ratR.add ratR.one (ratR.mul (cN ratR N) (ratR.add ratR.one (ratR.neg r)))) (PolyCut.pw ratR r N)) ratR.one
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul (ratR.add ratR.one (ratR.mul ratR.zero (ratR.add ratR.one (ratR.neg r)))) ratR.one = ratR.one
    lib_ring)
  | N + 1 => by
    have i := to_sub ratR ratO _ _ (ber N)
    have d := to_sub ratR ratO _ _ r1
    have a := ratO.mul_nonneg _ _ r0 i
    have b := ratO.mul_nonneg _ _ d (ratO.mul_nonneg _ _ d (pw_nn r r0 N))
    have c := ratO.mul_nonneg _ _ d (to_sub ratR ratO _ _ (BallMass.pw_l1 r r0 r1 N))
    show ratO.le (ratR.mul (ratR.add ratR.one (ratR.mul (ratR.add ratR.one (cN ratR N)) (ratR.add ratR.one (ratR.neg r)))) (ratR.mul r (PolyCut.pw ratR r N))) ratR.one
    generalize PolyCut.pw ratR r N = s at a b c ⊢
    generalize cN ratR N = n at a ⊢
    -- with d = 1 − r:  1 − (1 + (n + 1) d) r s = r (1 − (1 + n d) s) + d (1 − s) + d d s
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a (nn_add ratR ratO _ _ c b)) (by lib_ring)

include r0 r1 in
theorem bern (N : Nat) : ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg r)) (ratR.mul (cN ratR (N + 1)) (PolyCut.pw ratR r N))) ratR.one := by
  have a := ratO.mul_nonneg _ _ r0 (pw_nn r r0 N)
  refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ a ?_) (ber r r0 r1 N)
  show ratR.add (ratR.mul (ratR.add ratR.one (ratR.mul (cN ratR N) (ratR.add ratR.one (ratR.neg r)))) (PolyCut.pw ratR r N))
    (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.neg r)) (ratR.mul (ratR.add ratR.one (cN ratR N)) (PolyCut.pw ratR r N)))) = ratR.mul r (PolyCut.pw ratR r N)
  generalize PolyCut.pw ratR r N = s
  generalize cN ratR N = n
  lib_ring
end

/-- (p + 1) N -/
def mm (N : Nat) : Nat → Nat
  | 0 => N
  | p + 1 => N + mm N p

theorem mm_pw (r : Q) (N : Nat) : ∀ p, PolyCut.pw ratR r (mm N p) = ratR.mul (PolyCut.pw ratR (PolyCut.pw ratR r N) p) (PolyCut.pw ratR r N)
  | 0 => (ratR.one_mul _).symm
  | p + 1 => by
    show PolyCut.pw ratR r (N + mm N p) = ratR.mul (ratR.mul (PolyCut.pw ratR r N) (PolyCut.pw ratR (PolyCut.pw ratR r N) p)) (PolyCut.pw ratR r N)
    rw [pw_ad r (mm N p) N, mm_pw r N p, ratR.mul_assoc]

theorem mm_le (N : Nat) : ∀ p, ratO.le (cN ratR (mm N p + 1)) (ratR.mul (cN ratR (p + 1)) (cN ratR (N + 1)))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show cN ratR (N + 1) = ratR.mul (ratR.add ratR.one ratR.zero) (cN ratR (N + 1))
    generalize cN ratR (N + 1) = n
    lib_ring)
  | p + 1 => by
    have i := to_sub ratR ratO _ _ (mm_le N p)
    have e : cN ratR (mm N (p + 1) + 1) = ratR.add (cN ratR N) (cN ratR (mm N p + 1)) := SU2Char.cN_add ratR N (mm N p + 1)
    rw [e]
    show ratO.le _ (ratR.mul (ratR.add ratR.one (cN ratR (p + 1))) (ratR.add ratR.one (cN ratR N)))
    change ratO.le ratR.zero (ratR.add (ratR.mul (cN ratR (p + 1)) (ratR.add ratR.one (cN ratR N))) (ratR.neg (cN ratR (mm N p + 1)))) at i
    generalize cN ratR (mm N p + 1) = u at i ⊢
    generalize cN ratR (p + 1) = c at i ⊢
    generalize cN ratR N = n at i ⊢
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ i LimLe.one_pos.1) (by lib_ring)

/-- **a geometric sequence beats every power** -/
theorem geo (r : Q) (r0 : ratO.le ratR.zero r) (r1 : Pos ratR ratO (ratR.add ratR.one (ratR.neg r))) (p : Nat) (δ : Q) (d0 : Pos ratR ratO δ) :
    ∃ M, ratO.le (ratR.mul (PolyCut.pw ratR (cN ratR (M + 1)) p) (PolyCut.pw ratR r M)) δ := by
  have r1' : ratO.le r ratR.one := of_cert ratR ratO _ _ _ r1.1 (by lib_ring)
  have c0 := pwp _ (cn1 p) p
  have g0 := pwp _ r1 p
  obtain ⟨N, hN⟩ := FibCut.pws r (ratR.mul (ratR.mul δ (PolyCut.pw ratR (ratR.add ratR.one (ratR.neg r)) p)) (invQ (PolyCut.pw ratR (cN ratR (p + 1)) p))) r0 r1
    (B2Box.pos_mul ratR ratO _ _ (B2Box.pos_mul ratR ratO _ _ d0 g0) (SphPos.inv_pos _ c0))
  refine ⟨mm N p, B3Box.cancelN ratR ratO _ _ _ g0 ?_⟩
  have s0 := pw_nn r r0 N
  have h1 := PolyCut.pw_mo ratR ratO one_nn _ _ (cn0 (mm N p + 1)) (mm_le N p) p
  rw [SmallVol.pw_mu] at h1
  have h2 := PolyCut.pw_mo ratR ratO one_nn _ _ (ratO.mul_nonneg _ _ r1.1 (ratO.mul_nonneg _ _ (cn0 (N + 1)) s0)) (bern r r0 r1' N) p
  rw [SmallVol.pw_mu, SmallVol.pw_mu] at h2
  rw [pw1] at h2
  have i1 := LibRat.mul_invQ _ c0.2
  have h3 := ratO.mul_nonneg _ _ c0.1 (to_sub ratR ratO _ _ hN)
  have q0 := pw_nn _ s0 p
  rw [mm_pw]
  generalize invQ (PolyCut.pw ratR (cN ratR (p + 1)) p) = i at i1 h3
  generalize PolyCut.pw ratR (cN ratR (p + 1)) p = c at c0 i1 h1 h3
  generalize PolyCut.pw ratR (PolyCut.pw ratR r N) p = u at h2 q0 ⊢
  generalize PolyCut.pw ratR r N = s at s0 h3 ⊢
  generalize PolyCut.pw ratR (ratR.add ratR.one (ratR.neg r)) p = g at g0 h2 h3 ⊢
  generalize PolyCut.pw ratR (cN ratR (N + 1)) p = n at h1 h2
  generalize PolyCut.pw ratR (cN ratR (mm N p + 1)) p = z at h1 ⊢
  have i1' : ratR.mul c i = ratR.one := i1
  have a1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ g0.1 (ratO.mul_nonneg _ _ q0 s0)) (to_sub ratR ratO _ _ h1)
  have a2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ c0.1 s0) (to_sub ratR ratO _ _ h2)
  have e : ratR.mul c (ratR.add (ratR.mul (ratR.mul δ g) i) (ratR.neg s)) = ratR.add (ratR.mul (ratR.mul δ g) (ratR.mul c i)) (ratR.neg (ratR.mul c s)) := by lib_ring
  rw [e, i1'] at h3
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a1 (nn_add ratR ratO _ _ a2 h3)) (by lib_ring)

end PolyGeo
#print axioms PolyGeo.pw1
#print axioms PolyGeo.pwp
#print axioms PolyGeo.ber
#print axioms PolyGeo.bern
#print axioms PolyGeo.mm_pw
#print axioms PolyGeo.mm_le
#print axioms PolyGeo.geo

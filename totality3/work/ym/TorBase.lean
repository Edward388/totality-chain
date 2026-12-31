/-
  ym/TorBase — T45, CL1-b3 (Band0, region of BandP, step 47m-15cl): **nearly commuting holonomies are near one torus, up to one rational rotation**.
    circ0 circ  a point (w, z) of the plane with w² + z² ≥ 1/2 has a rational point of the circle near its direction
    near        **a unit quaternion within p (squared) of the third axis is within Bd p h (squared) of a rational element of the torus**, Bd = p + 2 h² + 2 (p + h)²
    base        **if the commutators of H m with all H μ have size at most k and the vector part of H m has square length at least ρ, there is one rotation au U i with
                every au U i (H μ) within Bd p h of the torus**, as soon as k + 4 h² ≤ 2 (ρ − h²) p and 2 p ≤ 1
  So p is of size k / ρ: this is for configurations with one holonomy away from the center.  The configurations with all holonomies near the center are not treated here, and the
  cells of the box are not built here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.AxisTurn
import ym.TorCurl
import ym.GaugeTwo

namespace TorBase

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain (Pos)
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 V3 qn nr)
open GaugeNear (di)
open TorCurl (tt n2)
open AxisNear (ps cm)
open AxisTurn (au)

theorem o1 : ratO.le ratR.zero ratR.one := GaussPos.one_nn ratR ratO
theorem sq (x : Q) : ratO.le ratR.zero (ratR.mul x x) := TwistGap.sq0 ratR ratO x

theorem circ0 (w z r h E D i : Q) (hE : E = ratR.add (ratR.add (ratR.mul w w) (ratR.mul z z)) (ratR.neg (ratR.mul r r))) (hD : D = ratR.add (ratR.mul (ratR.add w r) (ratR.add w r)) (ratR.mul z z))
    (w0 : ratO.le ratR.zero w) (r0 : ratO.le ratR.zero r) (h0 : ratO.le ratR.zero h) (E0 : ratO.le ratR.zero E) (hEr : ratO.le E (ratR.mul h r)) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i D = ratR.one) :
    ∃ c s, ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one ∧
      ratO.le (ratR.add (ratR.mul (ratR.add (ratR.mul c r) (ratR.neg w)) (ratR.add (ratR.mul c r) (ratR.neg w))) (ratR.mul (ratR.add (ratR.mul s r) (ratR.neg z)) (ratR.add (ratR.mul s r) (ratR.neg z)))) (ratR.mul h h) := by
  refine ⟨ratR.mul i (ratR.add (ratR.mul (ratR.add w r) (ratR.add w r)) (ratR.neg (ratR.mul z z))), ratR.mul i (ratR.add (ratR.mul (ratR.add w r) z) (ratR.mul (ratR.add w r) z)), ?_, ?_⟩
  · refine Eq.trans (b := ratR.mul (ratR.mul i D) (ratR.mul i D)) (by rw [hD]; lib_ring) ?_
    rw [hi]
    lib_ring
  · have a : ratR.add (ratR.mul (ratR.mul i (ratR.add (ratR.mul (ratR.add w r) (ratR.add w r)) (ratR.neg (ratR.mul z z)))) r) (ratR.neg w) = ratR.neg (ratR.mul i (ratR.mul (ratR.add w r) E)) := by
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul i (ratR.add (ratR.mul (ratR.add w r) (ratR.add w r)) (ratR.neg (ratR.mul z z)))) r) (ratR.neg (ratR.mul (ratR.mul i D) w))) ?_ ?_
      · rw [hi, ratR.one_mul]
      · rw [hD, hE]
        lib_ring
    have b : ratR.add (ratR.mul (ratR.mul i (ratR.add (ratR.mul (ratR.add w r) z) (ratR.mul (ratR.add w r) z))) r) (ratR.neg z) = ratR.neg (ratR.mul i (ratR.mul z E)) := by
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul i (ratR.add (ratR.mul (ratR.add w r) z) (ratR.mul (ratR.add w r) z))) r) (ratR.neg (ratR.mul (ratR.mul i D) z))) ?_ ?_
      · rw [hi, ratR.one_mul]
      · rw [hD, hE]
        lib_ring
    rw [a, b]
    have t : ratR.add (ratR.mul (ratR.neg (ratR.mul i (ratR.mul (ratR.add w r) E))) (ratR.neg (ratR.mul i (ratR.mul (ratR.add w r) E)))) (ratR.mul (ratR.neg (ratR.mul i (ratR.mul z E))) (ratR.neg (ratR.mul i (ratR.mul z E)))) = ratR.mul i (ratR.mul E E) := by
      refine Eq.trans (b := ratR.mul (ratR.mul i D) (ratR.mul i (ratR.mul E E))) (by rw [hD]; lib_ring) ?_
      rw [hi, ratR.one_mul]
    rw [t]
    have d2 : ratO.le (ratR.mul r r) D := by
      have q := ratO.mul_nonneg _ _ w0 r0
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (sq w) (sq z)) (nn_add ratR ratO _ _ q q)) ?_
      rw [hD]
      lib_ring
    have e2 := GaugeTwo.sq_le E (ratR.mul h r) E0 (ratO.mul_nonneg _ _ h0 r0) hEr
    have a2 := ratO.mul_nonneg _ _ i0 (to_sub ratR ratO _ _ e2)
    have a3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ i0 (sq h)) (to_sub ratR ratO _ _ d2)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a2 a3) ?_
    have k2 : ratR.mul (ratR.mul i (ratR.mul h h)) D = ratR.mul h h := by
      refine Eq.trans (b := ratR.mul (ratR.mul i D) (ratR.mul h h)) (by lib_ring) ?_
      rw [hi, ratR.one_mul]
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul i (ratR.mul h h)) D) (ratR.neg (ratR.mul i (ratR.mul E E)))) ?_ (by lib_ring)
    rw [k2]

/-- the squared distance to the torus -/
def Bd (p h : Q) : Q := ratR.add (ratR.add p (ratR.add (ratR.mul h h) (ratR.mul h h))) (ratR.add (ratR.mul (ratR.add p h) (ratR.add p h)) (ratR.mul (ratR.add p h) (ratR.add p h)))

theorem fin (w x y z c s r p h : Q) (hq : ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z)) = ratR.one)
    (hp : ratO.le (ratR.add (ratR.mul x x) (ratR.mul y y)) p) (r0 : ratO.le ratR.zero r) (h0 : ratO.le ratR.zero h) (r1 : ratO.le (ratR.mul r r) (ratR.add (ratR.mul w w) (ratR.mul z z)))
    (r2 : ratO.le (ratR.add (ratR.add (ratR.mul w w) (ratR.mul z z)) (ratR.neg (ratR.mul r r))) (ratR.mul h r)) (cs : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one)
    (hu : ratO.le (ratR.add (ratR.mul (ratR.add (ratR.mul c r) (ratR.neg w)) (ratR.add (ratR.mul c r) (ratR.neg w))) (ratR.mul (ratR.add (ratR.mul s r) (ratR.neg z)) (ratR.add (ratR.mul s r) (ratR.neg z)))) (ratR.mul h h)) :
    ratO.le (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.add (ratR.mul (ratR.add w (ratR.neg c)) (ratR.add w (ratR.neg c))) (ratR.mul (ratR.add z (ratR.neg s)) (ratR.add z (ratR.neg s))))) (Bd p h) := by
  have xy0 := nn_add ratR ratO _ _ (sq x) (sq y)
  have rl : ratO.le r ratR.one := PolyLoss.rtQ _ _ o1 (by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ r1) xy0) ?_
    refine Eq.trans (b := ratR.add (ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z))) (ratR.neg (ratR.mul r r))) ?_ (by lib_ring)
    rw [hq]
    lib_ring)
  have e0 := to_sub ratR ratO _ _ rl
  have ep : ratO.le (ratR.add ratR.one (ratR.neg r)) (ratR.add p h) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ r0 e0) (ratO.mul_nonneg _ _ h0 e0)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hp) (to_sub ratR ratO _ _ r2))) ?_
    refine Eq.trans (b := ratR.add (ratR.add (ratR.add p h) r) (ratR.neg (ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z))))) ?_ (by lib_ring)
    rw [hq]
    lib_ring
  have p0 := ratO.le_trans _ _ _ xy0 hp
  have es := to_sub ratR ratO _ _ (GaugeTwo.sq_le _ _ e0 (nn_add ratR ratO _ _ p0 h0) ep)
  have hu' := to_sub ratR ratO _ _ hu
  have q1 := sq (ratR.add (ratR.add (ratR.mul c r) (ratR.neg w)) (ratR.neg (ratR.mul c (ratR.add ratR.one (ratR.neg r)))))
  have q2 := sq (ratR.add (ratR.add (ratR.mul s r) (ratR.neg z)) (ratR.neg (ratR.mul s (ratR.add ratR.one (ratR.neg r)))))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hp) (nn_add ratR ratO _ _ hu' hu')) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ es es) (nn_add ratR ratO _ _ q1 q2))) ?_
  unfold Bd
  -- the only use of c² + s² = 1
  have k : ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg r)) (ratR.add ratR.one (ratR.neg r))) (ratR.add (ratR.mul c c) (ratR.mul s s)) = ratR.mul (ratR.add ratR.one (ratR.neg r)) (ratR.add ratR.one (ratR.neg r)) := by
    rw [cs]
    lib_ring
  refine Eq.trans (b := ratR.add (ratR.add (ratR.add (ratR.add p (ratR.add (ratR.mul h h) (ratR.mul h h))) (ratR.add (ratR.mul (ratR.add p h) (ratR.add p h)) (ratR.mul (ratR.add p h) (ratR.add p h))))
      (ratR.neg (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.add (ratR.mul (ratR.add w (ratR.neg c)) (ratR.add w (ratR.neg c))) (ratR.mul (ratR.add z (ratR.neg s)) (ratR.add z (ratR.neg s)))))))
    (ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg r)) (ratR.add ratR.one (ratR.neg r))) (ratR.add (ratR.mul c c) (ratR.mul s s))) (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg r)) (ratR.add ratR.one (ratR.neg r))) (ratR.add (ratR.mul c c) (ratR.mul s s))))
      (ratR.neg (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg r)) (ratR.add ratR.one (ratR.neg r))) (ratR.mul (ratR.add ratR.one (ratR.neg r)) (ratR.add ratR.one (ratR.neg r))))))) ?_ (by lib_ring)
  rw [k]
  lib_ring

theorem pos_mono (a b : Q) (ha : Pos ratR ratO a) (h : ratO.le a b) : Pos ratR ratO b :=
  ⟨ratO.le_trans _ _ _ ha.1 h, fun e => ha.2 (by
    rw [e] at h
    exact ratO.le_antisymm _ _ h ha.1)⟩

theorem circ (w x y z p h : Q) (w0 : ratO.le ratR.zero w) (hq : ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z)) = ratR.one)
    (hp : ratO.le (ratR.add (ratR.mul x x) (ratR.mul y y)) p) (p1 : ratO.le (ratR.add p p) ratR.one) (hh : Pos ratR ratO h) :
    ∃ c s, ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one ∧
      ratO.le (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.add (ratR.mul (ratR.add w (ratR.neg c)) (ratR.add w (ratR.neg c))) (ratR.mul (ratR.add z (ratR.neg s)) (ratR.add z (ratR.neg s))))) (Bd p h) := by
  have pN : Pos ratR ratO (ratR.add (ratR.mul w w) (ratR.mul z z)) := by
    refine ⟨nn_add ratR ratO _ _ (sq w) (sq z), fun e => HaarGenS.one_ne (ratO.le_antisymm _ _ ?_ o1)⟩
    have a := to_sub ratR ratO _ _ hp
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a a) (to_sub ratR ratO _ _ p1)) ?_
    refine Eq.trans (b := ratR.add (ratR.add (ratR.add (ratR.mul w w) (ratR.mul z z)) (ratR.add (ratR.mul w w) (ratR.mul z z))) (ratR.neg ratR.one)) ?_ ?_
    · rw [e]
      lib_ring
    · refine Eq.trans (b := ratR.add (ratR.add (ratR.add (ratR.mul w w) (ratR.mul z z)) (ratR.add (ratR.mul w w) (ratR.mul z z))) (ratR.add ratR.one (ratR.neg (ratR.add (ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z)))
        (ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z))))))) ?_ (by lib_ring)
      rw [hq]
      lib_ring
  obtain ⟨r, hr, r1, r2⟩ := SphPos.sqrt_near _ h pN hh
  have pD : Pos ratR ratO (ratR.add (ratR.mul (ratR.add w r) (ratR.add w r)) (ratR.mul z z)) := by
    refine pos_mono _ _ (HomPos.pos_mul _ _ hr hr) ?_
    have q := ratO.mul_nonneg _ _ w0 hr.1
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (sq w) (sq z)) (nn_add ratR ratO _ _ q q)) ?_
    lib_ring
  obtain ⟨c, s, cs, hu⟩ := circ0 w z r h _ _ _ rfl rfl w0 hr.1 hh.1 (to_sub ratR ratO _ _ r1) r2 (SphPos.inv_pos _ pD).1 ((ratR.mul_comm _ _).trans (mul_invQ _ pD.2))
  exact ⟨c, s, cs, fin w x y z c s r p h hq hp hr.1 hh.1 r1 r2 cs hu⟩

/-- **an element near the torus** -/
theorem near (b : H4 Q) (hb : qn ratR b = ratR.one) (p h : Q) (hp : ratO.le (ps ratR b) p) (p1 : ratO.le (ratR.add p p) ratR.one) (hh : Pos ratR ratO h) :
    ∃ v : Q × Q, n2 ratR v = ratR.one ∧ ratO.le (qn ratR (di ratR b (tt ratR v))) (Bd p h) := by
  cases b with | mk w b =>
  cases b with | mk x y z =>
  have hq : ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z)) = ratR.one := hb
  have e : ∀ c s, qn ratR (di ratR ⟨w, ⟨x, y, z⟩⟩ (tt ratR (c, s))) = ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.add (ratR.mul (ratR.add w (ratR.neg c)) (ratR.add w (ratR.neg c))) (ratR.mul (ratR.add z (ratR.neg s)) (ratR.add z (ratR.neg s)))) := fun c s => by
    dsimp only [di, tt, SheetSum.qa, SheetSum.qg, qn, nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring
  cases ratO.le_total ratR.zero w with
  | inl w0 =>
    obtain ⟨c, s, cs, k⟩ := circ w x y z p h w0 hq hp p1 hh
    refine ⟨(c, s), cs, ?_⟩
    rw [e]
    exact k
  | inr w0 =>
    have w0' : ratO.le ratR.zero (ratR.neg w) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ w0) (by lib_ring)
    obtain ⟨c, s, cs, k⟩ := circ (ratR.neg w) x y z p h w0' (by rw [← hq]; lib_ring) hp p1 hh
    refine ⟨(ratR.neg c, s), ?_, ?_⟩
    · rw [← cs]
      show ratR.add (ratR.mul (ratR.neg c) (ratR.neg c)) (ratR.mul s s) = _
      lib_ring
    · rw [e]
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) k
      lib_ring

/-- the vector part keeps its length -/
theorem au_v (U : H4 Q) (i : Q) (hi : ratR.mul i (qn ratR U) = ratR.one) (a : H4 Q) : nr ratR (au ratR U i a).v = nr ratR a.v := by
  have q := AxisTurn.au_n ratR U i hi a
  have w : (au ratR U i a).w = a.w := by
    refine Eq.trans (b := ratR.mul (ratR.mul i (qn ratR U)) a.w) ?_ (by rw [hi, ratR.one_mul])
    cases U with | mk a0 v =>
    cases v
    cases a with | mk b0 u =>
    cases u
    dsimp only [au, FormBase.qs, TwistGap.qm, TwistGap.qc, qn, nr, TwistGap.dot, TwistGap.cr, TwistGap.sc, TwistGap.ad, TwistGap.ng]
    lib_ring
  have q' : ratR.add (ratR.mul (au ratR U i a).w (au ratR U i a).w) (nr ratR (au ratR U i a).v) = ratR.add (ratR.mul a.w a.w) (nr ratR a.v) := q
  rw [w] at q'
  generalize nr ratR (au ratR U i a).v = s at q' ⊢
  generalize nr ratR a.v = t at q' ⊢
  refine Eq.trans (b := ratR.add (ratR.add (ratR.mul a.w a.w) s) (ratR.neg (ratR.mul a.w a.w))) (by lib_ring) ?_
  rw [q']
  lib_ring

/-- **one rotation for all holonomies** -/
theorem base (H : Nat → H4 Q) (hH : ∀ μ, qn ratR (H μ) = ratR.one) (m : Nat) (k ρ p h : Q) (hk : ∀ μ, ratO.le (cm ratR (H m) (H μ)) k) (hρ : ratO.le ρ (nr ratR (H m).v))
    (hh : Pos ratR ratO h) (hg : Pos ratR ratO (ratR.add ρ (ratR.neg (ratR.mul h h)))) (p1 : ratO.le (ratR.add p p) ratR.one)
    (hp : ratO.le (ratR.add k (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul h h))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ρ (ratR.neg (ratR.mul h h))) p))) :
    ∃ (U : H4 Q) (i : Q), ratR.mul i (qn ratR U) = ratR.one ∧ U.w = ratR.zero ∧ U.v.z ≠ ratR.zero ∧
      ∀ μ, ∃ v : Q × Q, n2 ratR v = ratR.one ∧ ratO.le (qn ratR (di ratR (au ratR U i (H μ)) (tt ratR v))) (Bd p h) := by
  have pv : Pos ratR ratO (nr ratR (H m).v) := pos_mono _ _ hg (ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (sq h) (by lib_ring)) hρ)
  obtain ⟨U, i, hi, uw, uz, t⟩ := AxisTurn.turn (H m) pv h hh
  refine ⟨U, i, hi, uw, uz, fun μ => ?_⟩
  have un : ∀ ν, qn ratR (au ratR U i (H ν)) = ratR.one := fun ν => (AxisTurn.au_n ratR U i hi _).trans (hH ν)
  refine near _ (un μ) p h ?_ p1 hh
  have az : ratO.le (ratR.add ρ (ratR.neg (ratR.mul h h))) (ratR.mul (au ratR U i (H m)).v.z (au ratR U i (H m)).v.z) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hρ) (to_sub ratR ratO _ _ t)) ?_
    rw [← au_v U i hi (H m)]
    unfold ps
    dsimp only [nr, TwistGap.dot]
    lib_ring
  have c := AxisNear.perp_r ratR ratO (au ratR U i (H m)) (au ratR U i (H μ)) (un m) (un μ) k (ratR.mul h h) _ (by rw [AxisTurn.au_cm ratR U i hi]; exact hk μ) t az
  have c' := to_sub ratR ratO _ _ (ratO.le_trans _ _ _ c hp)
  generalize ps ratR (au ratR U i (H μ)) = x at c' ⊢
  generalize ratR.add ρ (ratR.neg (ratR.mul h h)) = g at c' hg
  have pg : Pos ratR ratO (ratR.mul (ratR.add ratR.one ratR.one) g) := pos_mono _ _ hg (of_cert ratR ratO _ _ _ hg.1 (by lib_ring))
  have j : ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) g) (invQ (ratR.mul (ratR.add ratR.one ratR.one) g)) = ratR.one := mul_invQ _ pg.2
  have j0 := (SphPos.inv_pos _ pg).1
  generalize invQ (ratR.mul (ratR.add ratR.one ratR.one) g) = q at j j0
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ j0 c') ?_
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) g) q) (ratR.add p (ratR.neg x))) ?_ (by lib_ring)
  rw [j]
  lib_ring

end TorBase
#print axioms TorBase.o1
#print axioms TorBase.sq
#print axioms TorBase.circ0
#print axioms TorBase.fin
#print axioms TorBase.pos_mono
#print axioms TorBase.circ
#print axioms TorBase.near
#print axioms TorBase.au_v
#print axioms TorBase.base

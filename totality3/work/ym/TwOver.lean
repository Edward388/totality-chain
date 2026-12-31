/-
  ym/TwOver — T45, CL1-b3 (Band, large boxes, step 47m-16i): **the overlap of the gaining polarisation at neighbouring sites**.
  a and a' = a + e are the numbers of a mode at two neighbouring sites, m = |a|², m' = |a'|², X = m |e|² − (a·e)², and p = m e − (a·e) a,
  p' = m' e − (a'·e) a' the polarisations of ym/TwPola at the two sites.
    same     X is the same number for a and for a'
    pp       **p·p' = X (a·a')**
    aa       (a·a')² = m m' − X
    over     **m m' (p·p')² = |p|² |p'|² (m m' − X)**: the squared overlap of the unit vectors is exactly 1 − X/(m m')
    link     **with m w = 1, m' w' = 1, δ = w w' X: (p·p')² = (1 − δ) |p|² |p'|²**, the links of ym/TwGain and ym/TwNet with equality
    cplx     for the fields u = i φ p, u' = i φ' p', φ' = φ (C − i D): conj(u) u' = (C − i D) p p'
    repl     s x² ≤ (s + s²) y² + (1 + s) z² for x = y + z: the exact change e in place of the number ε of ym/TwLift
  The number δ = w w' X is that of the lowering in ym/TwAnti (w of the old, m' of the new site), so gain and links fit together exactly in
  the real numbers.  For the complex fields the factors C − i D, 1 − C of second order in the change, and the difference of e and −ε, also of
  second order, are errors; they are given here but not summed along the chain.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwLift

namespace TwOver

open YMChain QBinom UVRec
open GaussLoss hiding dt
open TwMode (Cx cm ca cn cc cq re cxe dv ma)
open TwFour (rs rs_1)
open TwAng (ip sq3)
open TwPola (dt pc xx)
open TwLift (nw)

variable {R : Type} (K : DetChain.CRing R)

section
variable (a1 a2 a3 e1 e2 e3 : R)

theorem same : xx K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3 = xx K a1 a2 a3 e1 e2 e3 := by
  unfold xx ip sq3
  lib_ring

/-- the polarisation at a -/
def p1 : R := pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e1 a1
def p2 : R := pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e2 a2
def p3 : R := pc K (sq3 K a1 a2 a3) (dt K a1 a2 a3 e1 e2 e3) e3 a3

/-- p in the form a × (e × a), one component -/
theorem crs1 : p1 K a1 a2 a3 e1 e2 e3 = K.add (K.mul a2 (K.add (K.mul e1 a2) (K.neg (K.mul e2 a1)))) (K.neg (K.mul a3 (K.add (K.mul e3 a1) (K.neg (K.mul e1 a3))))) := by
  unfold p1 pc dt sq3
  lib_ring
theorem crs2 : p2 K a1 a2 a3 e1 e2 e3 = K.add (K.mul a3 (K.add (K.mul e2 a3) (K.neg (K.mul e3 a2)))) (K.neg (K.mul a1 (K.add (K.mul e1 a2) (K.neg (K.mul e2 a1))))) := by
  unfold p2 pc dt sq3
  lib_ring
theorem crs3 : p3 K a1 a2 a3 e1 e2 e3 = K.add (K.mul a1 (K.add (K.mul e3 a1) (K.neg (K.mul e1 a3)))) (K.neg (K.mul a2 (K.add (K.mul e2 a3) (K.neg (K.mul e3 a2))))) := by
  unfold p3 pc dt sq3
  lib_ring

/-- (a × n)·(b × n) for n across a -/
theorem bin (b1 b2 b3 n1 n2 n3 : R) (h : dt K a1 a2 a3 n1 n2 n3 = K.zero) :
    dt K (K.add (K.mul a2 n3) (K.neg (K.mul a3 n2))) (K.add (K.mul a3 n1) (K.neg (K.mul a1 n3))) (K.add (K.mul a1 n2) (K.neg (K.mul a2 n1)))
      (K.add (K.mul b2 n3) (K.neg (K.mul b3 n2))) (K.add (K.mul b3 n1) (K.neg (K.mul b1 n3))) (K.add (K.mul b1 n2) (K.neg (K.mul b2 n1))) =
    K.mul (sq3 K n1 n2 n3) (dt K a1 a2 a3 b1 b2 b3) := by
  have e : dt K (K.add (K.mul a2 n3) (K.neg (K.mul a3 n2))) (K.add (K.mul a3 n1) (K.neg (K.mul a1 n3))) (K.add (K.mul a1 n2) (K.neg (K.mul a2 n1)))
      (K.add (K.mul b2 n3) (K.neg (K.mul b3 n2))) (K.add (K.mul b3 n1) (K.neg (K.mul b1 n3))) (K.add (K.mul b1 n2) (K.neg (K.mul b2 n1))) =
    K.add (K.mul (sq3 K n1 n2 n3) (dt K a1 a2 a3 b1 b2 b3)) (K.neg (K.mul (dt K a1 a2 a3 n1 n2 n3) (dt K b1 b2 b3 n1 n2 n3))) := by
    unfold dt sq3
    lib_ring
  rw [e, h]
  lib_ring

/-- **the product of neighbouring polarisations** -/
theorem pp : dt K (p1 K a1 a2 a3 e1 e2 e3) (p2 K a1 a2 a3 e1 e2 e3) (p3 K a1 a2 a3 e1 e2 e3)
      (p1 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p2 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) =
    K.mul (xx K a1 a2 a3 e1 e2 e3) (dt K a1 a2 a3 (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) := by
  have s1 : ∀ x y u v : R, K.add (K.mul u (K.add y v)) (K.neg (K.mul v (K.add x u))) = K.add (K.mul u y) (K.neg (K.mul v x)) := fun x y u v => by lib_ring
  rw [crs1, crs2, crs3, crs1, crs2, crs3, s1 a1 a2 e1 e2, s1 a3 a1 e3 e1, s1 a2 a3 e2 e3]
  have h : dt K a1 a2 a3 (K.add (K.mul e2 a3) (K.neg (K.mul e3 a2))) (K.add (K.mul e3 a1) (K.neg (K.mul e1 a3))) (K.add (K.mul e1 a2) (K.neg (K.mul e2 a1))) = K.zero := by
    unfold dt
    lib_ring
  have q := bin K a1 a2 a3 (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) _ _ _ h
  have x : sq3 K (K.add (K.mul e2 a3) (K.neg (K.mul e3 a2))) (K.add (K.mul e3 a1) (K.neg (K.mul e1 a3))) (K.add (K.mul e1 a2) (K.neg (K.mul e2 a1))) = xx K a1 a2 a3 e1 e2 e3 := by
    unfold xx ip sq3
    lib_ring
  rw [x] at q
  exact q

theorem aa : K.mul (dt K a1 a2 a3 (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) (dt K a1 a2 a3 (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) =
    K.add (K.mul (sq3 K a1 a2 a3) (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3))) (K.neg (xx K a1 a2 a3 e1 e2 e3)) := by
  unfold xx ip sq3 dt
  lib_ring

/-- **the squared overlap** -/
theorem over (P : R) (hP : P = dt K (p1 K a1 a2 a3 e1 e2 e3) (p2 K a1 a2 a3 e1 e2 e3) (p3 K a1 a2 a3 e1 e2 e3)
      (p1 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p2 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3)) :
    K.mul (K.mul (sq3 K a1 a2 a3) (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3))) (K.mul P P) =
    K.mul (K.mul (sq3 K (p1 K a1 a2 a3 e1 e2 e3) (p2 K a1 a2 a3 e1 e2 e3) (p3 K a1 a2 a3 e1 e2 e3))
        (sq3 K (p1 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p2 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3)))
      (K.add (K.mul (sq3 K a1 a2 a3) (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3))) (K.neg (xx K a1 a2 a3 e1 e2 e3))) := by
  have l := TwPola.leng K a1 a2 a3 e1 e2 e3
  have l' := TwPola.leng K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3
  rw [same] at l'
  have q := aa K a1 a2 a3 e1 e2 e3
  have r : K.mul P P = K.mul (K.mul (xx K a1 a2 a3 e1 e2 e3) (xx K a1 a2 a3 e1 e2 e3))
      (K.mul (dt K a1 a2 a3 (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) (dt K a1 a2 a3 (K.add a1 e1) (K.add a2 e2) (K.add a3 e3))) := by
    rw [hP, pp]
    generalize xx K a1 a2 a3 e1 e2 e3 = X
    generalize dt K a1 a2 a3 (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) = y
    lib_ring
  rw [q] at r
  rw [r]
  unfold p1 p2 p3
  rw [l, l']
  generalize xx K a1 a2 a3 e1 e2 e3 = X
  generalize sq3 K a1 a2 a3 = m
  generalize sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) = m'
  lib_ring

/-- **the link of the chain** -/
theorem link (P w w' : R) (hP : P = dt K (p1 K a1 a2 a3 e1 e2 e3) (p2 K a1 a2 a3 e1 e2 e3) (p3 K a1 a2 a3 e1 e2 e3)
      (p1 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p2 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3))
    (hw : K.mul (sq3 K a1 a2 a3) w = K.one) (hw' : K.mul (sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3)) w' = K.one) :
    K.mul P P = K.mul (K.add K.one (K.neg (K.mul (K.mul w w') (xx K a1 a2 a3 e1 e2 e3))))
      (K.mul (sq3 K (p1 K a1 a2 a3 e1 e2 e3) (p2 K a1 a2 a3 e1 e2 e3) (p3 K a1 a2 a3 e1 e2 e3))
        (sq3 K (p1 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p2 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3))) := by
  have o := over K a1 a2 a3 e1 e2 e3 P hP
  revert o hw hw'
  generalize sq3 K (p1 K a1 a2 a3 e1 e2 e3) (p2 K a1 a2 a3 e1 e2 e3) (p3 K a1 a2 a3 e1 e2 e3) = N
  generalize sq3 K (p1 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p2 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) (p3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) e1 e2 e3) = N'
  generalize xx K a1 a2 a3 e1 e2 e3 = X
  generalize sq3 K a1 a2 a3 = m
  generalize sq3 K (K.add a1 e1) (K.add a2 e2) (K.add a3 e3) = m'
  intro hw hw' o
  have e1 : K.mul P P = K.mul (K.mul K.one K.one) (K.mul P P) := by lib_ring
  have e2 : K.mul (K.mul (K.mul m w) (K.mul m' w')) (K.mul P P) = K.mul (K.mul w w') (K.mul (K.mul m m') (K.mul P P)) := by lib_ring
  have e3 : K.mul (K.mul w w') (K.mul (K.mul N N') (K.add (K.mul m m') (K.neg X))) = K.mul (K.add (K.mul (K.mul m w) (K.mul m' w')) (K.neg (K.mul (K.mul w w') X))) (K.mul N N') := by lib_ring
  have e4 : K.mul (K.mul K.one K.one) (K.mul P P) = K.mul (K.mul (K.mul m w) (K.mul m' w')) (K.mul P P) := by rw [hw, hw']
  rw [e1, e4, e2, o, e3, hw, hw', K.one_mul]
end

/-- **the fields at neighbouring sites** -/
theorem cplx (φ : Cx R) (C D p p' : R) (h : cq K φ = K.one) :
    cm K (cc K (cm K ⟨K.zero, K.one⟩ (rs K p φ))) (cm K ⟨K.zero, K.one⟩ (rs K p' (nw K φ C D))) = ⟨K.mul C (K.mul p p'), K.neg (K.mul D (K.mul p p'))⟩ := by
  have a : cm K (cc K (cm K ⟨K.zero, K.one⟩ (rs K p φ))) (cm K ⟨K.zero, K.one⟩ (rs K p' (nw K φ C D))) = rs K (cq K φ) ⟨K.mul C (K.mul p p'), K.neg (K.mul D (K.mul p p'))⟩ := by
    cases φ
    apply cxe <;> dsimp only [nw, cm, cc, rs, cq] <;> lib_ring
  rw [a, h, rs_1]

/-- one number in place of another -/
theorem repl (O : ORing K) (s y z : R) : O.le (K.mul s (K.mul (K.add y z) (K.add y z))) (K.add (K.mul (K.add s (K.mul s s)) (K.mul y y)) (K.mul (K.add K.one s) (K.mul z z))) := by
  refine of_cert K O _ _ _ (TwistGap.sq0 K O (K.add (K.mul s y) (K.neg z))) ?_
  lib_ring

end TwOver
#print axioms TwOver.same
#print axioms TwOver.crs1
#print axioms TwOver.crs2
#print axioms TwOver.crs3
#print axioms TwOver.bin
#print axioms TwOver.pp
#print axioms TwOver.aa
#print axioms TwOver.over
#print axioms TwOver.link
#print axioms TwOver.cplx
#print axioms TwOver.repl

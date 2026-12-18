/-
  ym/VTailPos — T45, W-pos, pair route, step e9 (assembly, conditional): the pair tail bracket 2·Alt_m + bd is
  nonnegative as soon as the explicit head polynomial gP dominates the two error terms of VTailG.tail_g:
    nn_of_err   h + r ≤ g, |H| ≤ h, |D| ≤ r  ⇒  0 ≤ (g − s_m·H) + s_8·D
    tail_pos    h + r ≤ gP, |hsum(G; m)| ≤ h (far head), |Alt_m(Δ⁸G)| ≤ r (Boole remainder)  ⇒  0 ≤ 2·Alt_m + bd
  (VPairRem.rem_P gives r = c₀R₀ + (c₁R₁ + c₂R₂).)  The bounds h, r and the margin h + r ≤ gP are hypotheses here; they are separate steps.
  Lean 4 core only, no axioms.
-/
import ym.VTailG
import ym.VThetaErr
import ym.VPairRem
import ym.R2aPos
import ym.B2Box

namespace VTailPos

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nn_of_err (g H D h r : R) (m : Nat) (hg : O.le (K.add h r) g)
    (hH : O.le (K.neg h) H ∧ O.le H h) (hD : O.le (K.neg r) D ∧ O.le D r) :
    O.le K.zero (K.add (K.add g (K.neg (K.mul (AltSplit.sgn K m) H))) (K.mul (AltSplit.sgn K 8) D)) := by
  have t1 := (VThetaErr.sgn_term K O m H h hH.1 hH.2).2
  have t2 := (VThetaErr.sgn_term K O 8 D r hD.1 hD.2).1
  generalize K.mul (AltSplit.sgn K m) H = u at t1 ⊢
  generalize K.mul (AltSplit.sgn K 8) D = v at t2 ⊢
  have s1 := VHPart.le_sub K O _ _ t1
  have s2 := VHPart.le_sub K O _ _ t2
  have s3 := VHPart.le_sub K O _ _ hg
  have s := O.add_le_add _ _ _ _ s3 (O.add_le_add _ _ _ _ s1 s2)
  have e0 : K.add K.zero (K.add K.zero K.zero) = K.zero := by lib_ring
  have e1 : K.add (K.add g (K.neg (K.add h r))) (K.add (K.add h (K.neg u)) (K.add v (K.neg (K.neg r))))
      = K.add (K.add g (K.neg u)) v := by lib_ring
  rw [e0, e1] at s
  exact s

theorem two_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) : Pos K O (K.add K.one K.one) := by
  have p := B2Box.pos_succ K O h1 h10 1
  have e : cN K (1 + 1) = K.add K.one K.one := by
    show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
    lib_ring
  rw [e] at p
  exact p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **the pair tail bracket is nonnegative when gP dominates the far head and the Boole remainder** -/
theorem tail_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Z : R) (hZ : Pos K O Z) (a xo m : Nat) (h r : R)
    (hg : O.le (K.add h r) (VH8Poly.gP K Z a xo))
    (hH : O.le (K.neg h) (VHead8.hsum K (VPairBoole.Gq K Z (VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))) a) m)
      ∧ O.le (VHead8.hsum K (VPairBoole.Gq K Z (VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))) a) m) h)
    (hD : O.le (K.neg r) (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K Z (VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))) a) 8) m)
      ∧ O.le (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K Z (VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))) a) 8) m) r) :
    O.le K.zero
      (K.add (K.mul (K.add K.one K.one) (BooleAlt.alt K (fun k => VThetaAB.hAB K Z (VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)) (VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))) (a + k)) m))
          (K.add (K.add (K.add (K.add (K.neg (VPairTheta.Ff K Z (a + xo) a))
        (K.mul (K.add (K.add (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (2 * (a + xo) + 1))) (pwR K Z (2 * (a + xo) + 1)))
          (VPairTheta.Ff K Z ((a + xo) + 1) a)))
        (K.neg (K.mul (pwR K Z (2 * (a + xo) + 1)) (VPairTheta.Ff K Z ((a + xo) + 1) (a + 1)))))
        (K.neg (K.mul (K.add (pwR K Z (4 * (a + xo) + 4)) (pwR K Z (4 * (a + xo) + 4))) (VPairTheta.Ff K Z ((a + xo) + 2) a))))
        (K.mul (pwR K Z (4 * (a + xo) + 4)) (VPairTheta.Ff K Z ((a + xo) + 2) (a + 1))))) := by
  have n := nn_of_err K O _ _ _ h r m hg hH hD
  have p2 := two_pos K O h1 h10
  have q := O.mul_nonneg _ _ (R2aPos.pw_pos K O h1 h10 Z hZ (a * a)).1 (O.mul_nonneg _ _ p2.1 n)
  rw [← VTailG.tail_g K Z a xo m] at q
  exact B2Box.nn_cancel K O _ _ (R2aPos.pw_pos K O h1 h10 _ p2 8) q

end VTailPos

#print axioms VTailPos.nn_of_err
#print axioms VTailPos.two_pos
#print axioms VTailPos.tail_pos

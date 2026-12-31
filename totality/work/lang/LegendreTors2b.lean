/-
  lang/LegendreTors2b — LGL Shimura step E10 (the rest of the Klein four group E[2] of the Legendre curve). On
  y^2 = x (x − 1)(x − λ) with the chord–tangent group law of lang/ChordGroup over a field datum:
      (0, 0) + (λ, 0) = (1, 0)       when λ ≠ 0                                               (sum0l)
      (1, 0) + (1, 0) = O,   (λ, 0) + (λ, 0) = O                                              (one_O, l_O)
  completing lang/LegendreTors2: every point of order 2 doubles to O and the sum of any two is the third.
    sum0l, one_O, l_O
  Lean 4 core plus lang/ChordGroup and lang/ChordRat; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordGroup
import lang.ChordRat

namespace LegendreTors2b

open DetChain LibRing ChordThird ChordPoint ChordRat ChordGroup

section
variable {R : Type} (K : CRing R)

/-- **(0, 0) + (λ, 0) = (1, 0) when λ ≠ 0.** -/
theorem sum0l (F : FD K) (l : R) (hl : F.isz (K.add K.zero (K.neg l)) = false) :
    padd K F (K.neg (K.add K.one l)) l (Pt.A K.zero K.zero) (Pt.A l K.zero) = Pt.A K.one K.zero := by
  show addA K F (K.neg (K.add K.one l)) l K.zero K.zero l K.zero = Pt.A K.one K.zero
  unfold addA
  rw [hl]
  show Pt.A (x3 K (pp K (K.neg (K.add K.one l)) (slope K K.zero K.zero (F.inv (K.add K.zero (K.neg l))))) K.zero l)
      (ySum K (K.neg (K.add K.one l)) K.zero K.zero l K.zero (F.inv (K.add K.zero (K.neg l)))) = Pt.A K.one K.zero
  have hx : x3 K (pp K (K.neg (K.add K.one l)) (slope K K.zero K.zero (F.inv (K.add K.zero (K.neg l))))) K.zero l = K.one := by
    unfold x3 pp slope
    lib_ring
  have hy : ySum K (K.neg (K.add K.one l)) K.zero K.zero l K.zero (F.inv (K.add K.zero (K.neg l))) = K.zero := by
    unfold ySum x3 pp slope cs
    lib_ring
  rw [hx, hy]

/-- **(1, 0) + (1, 0) = O.** -/
theorem one_O (F : FD K) (l : R) : padd K F (K.neg (K.add K.one l)) l (Pt.A K.one K.zero) (Pt.A K.one K.zero) = Pt.O := by
  have h1 : F.isz (K.add K.one (K.neg K.one)) = true := isz_of_zero K F _ (by lib_ring)
  have h2 : F.isz (K.add K.zero K.zero) = true := isz_of_zero K F _ (by lib_ring)
  show addA K F (K.neg (K.add K.one l)) l K.one K.zero K.one K.zero = Pt.O
  unfold addA
  rw [h1, h2]

/-- **(λ, 0) + (λ, 0) = O.** -/
theorem l_O (F : FD K) (l : R) : padd K F (K.neg (K.add K.one l)) l (Pt.A l K.zero) (Pt.A l K.zero) = Pt.O := by
  have h1 : F.isz (K.add l (K.neg l)) = true := isz_of_zero K F _ (by lib_ring)
  have h2 : F.isz (K.add K.zero K.zero) = true := isz_of_zero K F _ (by lib_ring)
  show addA K F (K.neg (K.add K.one l)) l l K.zero l K.zero = Pt.O
  unfold addA
  rw [h1, h2]

end

end LegendreTors2b

#print axioms LegendreTors2b.sum0l
#print axioms LegendreTors2b.one_O
#print axioms LegendreTors2b.l_O

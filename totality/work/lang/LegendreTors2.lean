/-
  lang/LegendreTors2 — LGL Shimura step E10 (level 2 structure of the Legendre curve in the group law). On
  y^2 = x (x − 1)(x − λ) = x^3 − (1 + λ) x^2 + λ x (a_2 = −(1 + λ), a_4 = λ, a_6 = 0) over a field datum, with the
  chord–tangent group law of lang/ChordGroup:
      (0, 0) + (0, 0) = O                                                                     (two_O)
      (0, 0) + (1, 0) = (λ, 0)                                                                (sum01)
      (1, 0) + (λ, 0) = (0, 0)       when λ ≠ 1                                               (sum1l)
  so the three points of order 2 with O form the Klein four group E[2] — the level 2 structure that the Legendre
  parameter λ records (lang/LegendreNormal, lang/LegendreRigid).
    one_ne, two_O, sum01, sum1l
  Lean 4 core plus lang/ChordGroup and lang/ChordRat; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordGroup
import lang.ChordRat

namespace LegendreTors2

open DetChain LibRing ChordThird ChordPoint ChordRat ChordGroup

section
variable {R : Type} (K : CRing R)

theorem one_ne (F : FD K) : F.isz (K.add K.zero (K.neg K.one)) = false := by
  cases hb : F.isz (K.add K.zero (K.neg K.one)) with
  | false => rfl
  | true =>
    have k := F.hz _ hb
    have e : K.one = K.neg (K.add K.zero (K.neg K.one)) := by lib_ring
    rw [k] at e
    have e2 : K.neg K.zero = K.zero := by lib_ring
    rw [e2] at e
    exact (F.nt e).elim

/-- **(0, 0) + (0, 0) = O.** -/
theorem two_O (F : FD K) (l : R) :
    padd K F (K.neg (K.add K.one l)) l (Pt.A K.zero K.zero) (Pt.A K.zero K.zero) = Pt.O := by
  have h1 : F.isz (K.add K.zero (K.neg K.zero)) = true := isz_of_zero K F _ (by lib_ring)
  have h2 : F.isz (K.add K.zero K.zero) = true := isz_of_zero K F _ (by lib_ring)
  show addA K F (K.neg (K.add K.one l)) l K.zero K.zero K.zero K.zero = Pt.O
  unfold addA
  rw [h1, h2]

/-- **(0, 0) + (1, 0) = (λ, 0).** -/
theorem sum01 (F : FD K) (l : R) :
    padd K F (K.neg (K.add K.one l)) l (Pt.A K.zero K.zero) (Pt.A K.one K.zero) = Pt.A l K.zero := by
  show addA K F (K.neg (K.add K.one l)) l K.zero K.zero K.one K.zero = Pt.A l K.zero
  unfold addA
  rw [one_ne K F]
  show Pt.A (x3 K (pp K (K.neg (K.add K.one l)) (slope K K.zero K.zero (F.inv (K.add K.zero (K.neg K.one))))) K.zero K.one)
      (ySum K (K.neg (K.add K.one l)) K.zero K.zero K.one K.zero (F.inv (K.add K.zero (K.neg K.one)))) = Pt.A l K.zero
  have hx : x3 K (pp K (K.neg (K.add K.one l)) (slope K K.zero K.zero (F.inv (K.add K.zero (K.neg K.one))))) K.zero K.one = l := by
    unfold x3 pp slope
    lib_ring
  have hy : ySum K (K.neg (K.add K.one l)) K.zero K.zero K.one K.zero (F.inv (K.add K.zero (K.neg K.one))) = K.zero := by
    unfold ySum x3 pp slope cs
    lib_ring
  rw [hx, hy]

/-- **(1, 0) + (λ, 0) = (0, 0) when λ ≠ 1.** -/
theorem sum1l (F : FD K) (l : R) (hl : F.isz (K.add K.one (K.neg l)) = false) :
    padd K F (K.neg (K.add K.one l)) l (Pt.A K.one K.zero) (Pt.A l K.zero) = Pt.A K.zero K.zero := by
  show addA K F (K.neg (K.add K.one l)) l K.one K.zero l K.zero = Pt.A K.zero K.zero
  unfold addA
  rw [hl]
  show Pt.A (x3 K (pp K (K.neg (K.add K.one l)) (slope K K.zero K.zero (F.inv (K.add K.one (K.neg l))))) K.one l)
      (ySum K (K.neg (K.add K.one l)) K.one K.zero l K.zero (F.inv (K.add K.one (K.neg l)))) = Pt.A K.zero K.zero
  have hx : x3 K (pp K (K.neg (K.add K.one l)) (slope K K.zero K.zero (F.inv (K.add K.one (K.neg l))))) K.one l = K.zero := by
    unfold x3 pp slope
    lib_ring
  have hy : ySum K (K.neg (K.add K.one l)) K.one K.zero l K.zero (F.inv (K.add K.one (K.neg l))) = K.zero := by
    unfold ySum x3 pp slope cs
    lib_ring
  rw [hx, hy]

end

end LegendreTors2

#print axioms LegendreTors2.one_ne
#print axioms LegendreTors2.two_O
#print axioms LegendreTors2.sum01
#print axioms LegendreTors2.sum1l

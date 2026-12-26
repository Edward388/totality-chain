/-
  lang/LegendreLevel2 — LGL Shimura step, piece E10 (the level-2 structure of the Legendre family). On the Legendre
  curve y^2 = x (x − 1)(x − λ), i.e. a_2 = −(1 + λ), a_4 = λ, a_6 = 0 in the group law lang/ChordGroup, the points
  T_0 = (0, 0), T_1 = (1, 0), T_λ = (λ, 0) lie on the curve, have order two, and
      T_0 + T_1 = T_λ,   T_0 + T_λ = T_1,   T_1 + T_λ = T_0                                         (sum01, sum0l, sum1l)
  when the x-differences are nonzero (1 ≠ 0 always; λ ≠ 0, λ ≠ 1 as for a smooth Legendre curve, lang/LegendreSmooth);
  so {O, T_0, T_1, T_λ} is a subgroup isomorphic to (Z/2)^2 with an ordered basis (T_0, T_1): the level-2 structure
  that the λ-line parametrizes (lang/LegendreJ, the S_3 action changes the basis).
    on0, on1, onl, h01, sum01, sum0l, sum1l, tors0, tors1, torsl
  Lean 4 core plus lang/AssocGP, lang/CancelSame, lang/ChordTwoTors; proofs by hand (lib_ring), no axioms.
-/
import lang.AssocGP
import lang.CancelSame
import lang.ChordTwoTors

namespace LegendreLevel2

open DetChain LibRing ChordThird ChordPoint ChordRat ChordGroup

section
variable {R : Type} (K : CRing R)

theorem on0 (l : R) : OnC K (K.neg (K.add K.one l)) l K.zero (Pt.A K.zero K.zero) := by
  show K.mul K.zero K.zero = gc K (K.neg (K.add K.one l)) l K.zero K.zero
  unfold gc
  lib_ring

theorem on1 (l : R) : OnC K (K.neg (K.add K.one l)) l K.zero (Pt.A K.one K.zero) := by
  show K.mul K.zero K.zero = gc K (K.neg (K.add K.one l)) l K.zero K.one
  unfold gc
  lib_ring

theorem onl (l : R) : OnC K (K.neg (K.add K.one l)) l K.zero (Pt.A l K.zero) := by
  show K.mul K.zero K.zero = gc K (K.neg (K.add K.one l)) l K.zero l
  unfold gc
  lib_ring

/-- 0 − 1 is nonzero over a field datum. -/
theorem h01 (F : FD K) : F.isz (K.add K.zero (K.neg K.one)) = false := by
  cases h : F.isz (K.add K.zero (K.neg K.one)) with
  | false => rfl
  | true =>
    have z := F.hz _ h
    have e : K.one = K.neg (K.add K.zero (K.neg K.one)) := by lib_ring
    rw [z] at e
    have e2 : K.one = K.zero := by
      rw [e]
      lib_ring
    exact (F.nt e2).elim

/-- **T_0 + T_1 = T_λ.** -/
theorem sum01 (F : FD K) (l : R) (h : F.isz (K.add K.zero (K.neg K.one)) = false) :
    padd K F (K.neg (K.add K.one l)) l (Pt.A K.zero K.zero) (Pt.A K.one K.zero) = Pt.A l K.zero := by
  rw [AssocGP.sum_chord K F (K.neg (K.add K.one l)) l K.zero K.zero K.one K.zero h]
  unfold chordP
  exact CancelSame.ptA_eq' _ _ _ _ (by unfold x3 pp slope; lib_ring) (by unfold ySum x3 pp slope cs; lib_ring)

/-- **T_0 + T_λ = T_1.** -/
theorem sum0l (F : FD K) (l : R) (h : F.isz (K.add K.zero (K.neg l)) = false) :
    padd K F (K.neg (K.add K.one l)) l (Pt.A K.zero K.zero) (Pt.A l K.zero) = Pt.A K.one K.zero := by
  rw [AssocGP.sum_chord K F (K.neg (K.add K.one l)) l K.zero K.zero l K.zero h]
  unfold chordP
  exact CancelSame.ptA_eq' _ _ _ _ (by unfold x3 pp slope; lib_ring) (by unfold ySum x3 pp slope cs; lib_ring)

/-- **T_1 + T_λ = T_0.** -/
theorem sum1l (F : FD K) (l : R) (h : F.isz (K.add K.one (K.neg l)) = false) :
    padd K F (K.neg (K.add K.one l)) l (Pt.A K.one K.zero) (Pt.A l K.zero) = Pt.A K.zero K.zero := by
  rw [AssocGP.sum_chord K F (K.neg (K.add K.one l)) l K.one K.zero l K.zero h]
  unfold chordP
  exact CancelSame.ptA_eq' _ _ _ _ (by unfold x3 pp slope; lib_ring) (by unfold ySum x3 pp slope cs; lib_ring)

theorem tors0 (F : FD K) (l : R) : padd K F (K.neg (K.add K.one l)) l (Pt.A K.zero K.zero) (Pt.A K.zero K.zero) = Pt.O :=
  ChordTwoTors.dbl_zero K F (K.neg (K.add K.one l)) l K.zero K.zero (by lib_ring)

theorem tors1 (F : FD K) (l : R) : padd K F (K.neg (K.add K.one l)) l (Pt.A K.one K.zero) (Pt.A K.one K.zero) = Pt.O :=
  ChordTwoTors.dbl_zero K F (K.neg (K.add K.one l)) l K.one K.zero (by lib_ring)

theorem torsl (F : FD K) (l : R) : padd K F (K.neg (K.add K.one l)) l (Pt.A l K.zero) (Pt.A l K.zero) = Pt.O :=
  ChordTwoTors.dbl_zero K F (K.neg (K.add K.one l)) l l K.zero (by lib_ring)

end

end LegendreLevel2

#print axioms LegendreLevel2.on0
#print axioms LegendreLevel2.on1
#print axioms LegendreLevel2.onl
#print axioms LegendreLevel2.h01
#print axioms LegendreLevel2.sum01
#print axioms LegendreLevel2.sum0l
#print axioms LegendreLevel2.sum1l
#print axioms LegendreLevel2.tors0
#print axioms LegendreLevel2.tors1
#print axioms LegendreLevel2.torsl

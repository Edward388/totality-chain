/-
  lang/LegendreJ0Count — LGL Shimura step E10 (the elliptic points above j = 0 on Y(2)). With Q(λ) = λ^2 − λ + 1
  (j(λ) = 256 Q(λ)^3 / (λ^2 (λ − 1)^2), lang/LegendreJ; the cover X(2) → X(1) is ramified of index 3 at the roots of
  Q, lang/LegendreJ1728), for every prime p = 2 m + 3:
      λ (1 − λ) = 1  ⇔  Q(λ) = 0                                                         (q_of_root, root_of_q)
      #{λ ∈ F_p : Q(λ) = 0} = 1 + χ(−3)                                                    (j0_count)
  via the root count #{a : a (t − a) = d} = 1 + χ(t^2 − 4 d) of lang/OrbRootCnt at t = d = 1: the curve with CM by a
  cube root of unity has a level-2 Legendre parameter over F_p exactly when −3 is a square (or p = 3).
    q_of_root, root_of_q, j0_count
  Lean 4 core plus lang/OrbRootCnt; proofs by hand (lib_ring), no axioms.
-/
import lang.OrbRootCnt

namespace LegendreJ0Count

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum

variable (m : Nat)

/-- **λ (1 − λ) = 1 ⇒ λ^2 − λ + 1 = 0.** -/
theorem q_of_root (a : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg a)) = (ring (2 * m + 1 + 1)).one) : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a a) ((ring (2 * m + 1 + 1)).neg a)) (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).zero := by
  have e : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a a) ((ring (2 * m + 1 + 1)).neg a)) (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg a)))) (ring (2 * m + 1 + 1)).one := by lib_ring
  rw [e, h]
  lib_ring

/-- **λ^2 − λ + 1 = 0 ⇒ λ (1 − λ) = 1.** -/
theorem root_of_q (a : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a a) ((ring (2 * m + 1 + 1)).neg a)) (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg a)) = (ring (2 * m + 1 + 1)).one := by
  have e : (ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg a)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a a) ((ring (2 * m + 1 + 1)).neg a)) (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
  rw [e, h]
  lib_ring

/-- **#{λ : λ (1 − λ) = 1} = #{λ : Q(λ) = 0} = 1 + χ(−3).** -/
theorem j0_count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) :
    sumK LibInt.intR (fun a => delta LibInt.intR ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg a))) (ring (2 * m + 1 + 1)).one) (L m) = 1 + chi m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one)) := by
  have h := OrbRootCnt.root_count m hpr (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one
  have e : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one))
      = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) := by lib_ring
  rw [e] at h
  exact h

end LegendreJ0Count

#print axioms LegendreJ0Count.q_of_root
#print axioms LegendreJ0Count.root_of_q
#print axioms LegendreJ0Count.j0_count

/-
  bsd/RedCurve.lean — T39 goal G906a4-3d2f-2a: the reduced model of a rational point given by any fractions. If
  (W/Q, Y/S) (Q, S > 0) lies on y² = x³ − n²x, then W = g·p, Q = g·d² with d > 0, gcd(p, d) = 1 (Bézout) and
  r² = p(p² − n²d⁴) for an integer r, nonzero when Y ≠ 0 (RedFrac.red_int twice, DenCurve.den_sq). So the reduced
  numerator and denominator are bounded by |W| and Q.
    red_curve
  Lean 4 core plus bsd/RedFrac, bsd/DenCurve, bsd/RedPt, bsd/SqClass.
-/
import bsd.RedFrac
import bsd.DenCurve
import bsd.RedPt
import bsd.SqClass

namespace RedCurve
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge

theorem red_curve (n W Y : Int) (Q S : Nat) (hQ : 0 < Q) (hS : 0 < S)
    (heq : Y * Y * (Int.ofNat Q * Int.ofNat Q * Int.ofNat Q)
      = Int.ofNat S * Int.ofNat S * (W * W * W - n * n * W * Int.ofNat Q * Int.ofNat Q)) :
    ∃ (p r : Int) (d g : Nat), 0 < d ∧ 0 < g ∧ W = Int.ofNat g * p ∧ Q = g * (d * d) ∧
      (∃ s t : Int, s * p + t * Int.ofNat d = 1) ∧
      r * r = p * (p * p - n * n * (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d))) ∧ (Y ≠ 0 → r ≠ 0) := by
  obtain ⟨g, p, q, hg, hW, hQq, hq, a, b, hab⟩ := RedFrac.red_int W Q hQ
  obtain ⟨h, r, s, hh, hY, hSs, hs, c, e, hce⟩ := RedFrac.red_int Y S hS
  have hQc : Int.ofNat Q = Int.ofNat g * Int.ofNat q := by rw [hQq]; rfl
  have hSc : Int.ofNat S = Int.ofNat h * Int.ofNat s := by rw [hSs]; rfl
  rw [hQc, hSc, hW, hY] at heq
  have hG : Int.ofNat h * Int.ofNat h * (Int.ofNat g * Int.ofNat g * Int.ofNat g) ≠ 0 :=
    SqClass.mul_ne_zero' (SqClass.mul_ne_zero' (RedPt.ne_of_pos hh) (RedPt.ne_of_pos hh))
      (SqClass.mul_ne_zero' (SqClass.mul_ne_zero' (RedPt.ne_of_pos hg) (RedPt.ne_of_pos hg)) (RedPt.ne_of_pos hg))
  have heq2 : r * r * (Int.ofNat q * Int.ofNat q * Int.ofNat q)
      = Int.ofNat s * Int.ofNat s * (p * p * p - n * n * p * Int.ofNat q * Int.ofNat q) := by
    apply CopReduce.int_cancel hG
    calc Int.ofNat h * Int.ofNat h * (Int.ofNat g * Int.ofNat g * Int.ofNat g) * (r * r * (Int.ofNat q * Int.ofNat q * Int.ofNat q))
        = Int.ofNat h * r * (Int.ofNat h * r) * (Int.ofNat g * Int.ofNat q * (Int.ofNat g * Int.ofNat q) * (Int.ofNat g * Int.ofNat q)) := by
          lib_int
      _ = Int.ofNat h * Int.ofNat s * (Int.ofNat h * Int.ofNat s) * (Int.ofNat g * p * (Int.ofNat g * p) * (Int.ofNat g * p)
          - n * n * (Int.ofNat g * p) * (Int.ofNat g * Int.ofNat q) * (Int.ofNat g * Int.ofNat q)) := heq
      _ = Int.ofNat h * Int.ofNat h * (Int.ofNat g * Int.ofNat g * Int.ofNat g)
          * (Int.ofNat s * Int.ofNat s * (p * p * p - n * n * p * Int.ofNat q * Int.ofNat q)) := by lib_int
  obtain ⟨d, hqd, hsd⟩ := DenCurve.den_sq q s hq hs p r n a b c e hab hce heq2
  have hd : 0 < d := by
    cases d with
    | zero => rw [hqd] at hq; exact absurd hq (Nat.lt_irrefl 0)
    | succ k => exact Nat.succ_pos k
  have hdc : Int.ofNat d ≠ 0 := RedPt.ne_of_pos hd
  have hqc : Int.ofNat q = Int.ofNat d * Int.ofNat d := by rw [hqd]; rfl
  have hsc : Int.ofNat s = Int.ofNat d * Int.ofNat d * Int.ofNat d := by rw [hsd]; rfl
  rw [hqc, hsc] at heq2
  have hD6 : Int.ofNat d * Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d * Int.ofNat d) ≠ 0 :=
    SqClass.mul_ne_zero' (SqClass.mul_ne_zero' (SqClass.mul_ne_zero' hdc hdc) hdc)
      (SqClass.mul_ne_zero' (SqClass.mul_ne_zero' hdc hdc) hdc)
  have hcur : r * r = p * (p * p - n * n * (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d))) := by
    apply CopReduce.int_cancel hD6
    calc Int.ofNat d * Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d * Int.ofNat d) * (r * r)
        = r * r * (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d) * (Int.ofNat d * Int.ofNat d)) := by lib_int
      _ = Int.ofNat d * Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d * Int.ofNat d)
          * (p * p * p - n * n * p * (Int.ofNat d * Int.ofNat d) * (Int.ofNat d * Int.ofNat d)) := by
          rw [heq2]
      _ = Int.ofNat d * Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d * Int.ofNat d)
          * (p * (p * p - n * n * (Int.ofNat d * Int.ofNat d * (Int.ofNat d * Int.ofNat d)))) := by lib_int
  refine ⟨p, r, d, g, hd, hg, hW, by rw [hQq, hqd], ⟨b, a * Int.ofNat d, ?_⟩, hcur, ?_⟩
  · rw [hqc] at hab
    rw [← hab]; lib_int
  · intro hY0 hr
    apply hY0
    rw [hY, hr]
    lib_int

end RedCurve

#print axioms RedCurve.red_curve

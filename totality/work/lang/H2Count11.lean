/-
  lang/H2Count11 — T51 / G4 (b2), (E1b uniform) row 2, back to r_A: **counts of the class A in the coordinates of
  H₂ = Hi(2, θ, 2) are the theta coefficients r_A of qA4** (isometry lang/TypeCnt11.Mf), p = 2m + 3:
    h2_sc      H₂(p y) = p² H₂(y)
    h2_count   Σ_{box4 B} [H₂ x = M] = r_A(M)       (B ≥ 120 M; bijection Mf, box bound lang/H2Bound11)
    ind_sa     Σ_{box4 B(N)} [H₂ x = p N] = r_A(p N)
    d2_scale   Σ_{box4 B(pM)} [p | x ∧ H₂ x = p · pM] = r_A(M)   (x = p Mi(v))
    d2_zero    N ≠ p K for all integers K ⇒ Σ_{box4 B} [p | x ∧ H₂ x = p N] = 0
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.InertRow11b
import lang.ScaleRow11
import lib.IntRing

namespace H2Count11

open FTAChain YMChain FiniteRecChain BijCount
open ScaleCnt11 (dv4 sc qt4)
open TypeCnt11 (Mf Mi mf_mi mi_mf iso_A)

variable (m : Nat)

theorem h2_sc (q : Int) (y : P4) : IdealCnt11b.h2 (sc q y) = q * q * IdealCnt11b.h2 y := by
  obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩ := y
  show IdealCnt11b.h2 ((q * v1, q * v2), (q * v3, q * v4)) = q * q * IdealCnt11b.h2 ((v1, v2), (v3, v4))
  rw [H2Bound11.h2_poly, H2Bound11.h2_poly]
  lib_int

/-- H₂ = qA4 ∘ Mf. -/
theorem h2_mf (x : P4) : Iso11T2h.qA4 (Mf x) = IdealCnt11b.h2 x := iso_A x

theorem h2_mi (v : P4) : IdealCnt11b.h2 (Mi v) = Iso11T2h.qA4 v := by
  rw [← h2_mf, mf_mi]

/-- **the H₂-count is r_A.** -/
theorem h2_count (M B : Nat) (hB : 120 * M ≤ B) :
    sumK ZZ (fun x => if IdealCnt11b.h2 x = (M : Int) then (1 : Int) else ZZ.zero) (box4 B) = Iso11T2z.SA M := by
  refine (bij_count B (192 * M) (fun x => if IdealCnt11b.h2 x = (M : Int) then (1 : Int) else ZZ.zero)
    (Iso11E1a.RA M) Mf Mi ?_ ?_).trans rfl
  · intro x hx
    have hq : IdealCnt11b.h2 x = (M : Int) := by
      by_cases k : IdealCnt11b.h2 x = (M : Int)
      · exact k
      · exact absurd (show (if IdealCnt11b.h2 x = (M : Int) then (1 : Int) else ZZ.zero) = ZZ.zero by rw [ite_neg' _ _ k]) hx
    have hv : Iso11T2h.qA4 (Mf x) = Int.ofNat M := (h2_mf x).trans hq
    refine ⟨TypeCnt11.box120 M _ hv, mi_mf x, ?_⟩
    show (if Iso11T2h.qA4 (Mf x) = Int.ofNat M then (1 : Int) else ZZ.zero)
      = (if IdealCnt11b.h2 x = (M : Int) then (1 : Int) else ZZ.zero)
    rw [ite_pos' _ _ hv, ite_pos' _ _ hq]
  · intro v hv
    have hq : Iso11T2h.qA4 v = Int.ofNat M := by
      by_cases k : Iso11T2h.qA4 v = Int.ofNat M
      · exact k
      · exact absurd (show Iso11E1a.RA M v = ZZ.zero by unfold Iso11E1a.RA; rw [ite_neg' _ _ k]) hv
    have hx : IdealCnt11b.h2 (Mi v) = (M : Int) := (h2_mi v).trans hq
    refine ⟨Iso11T2z.inB_mono (120 * M) B _ (H2Bound11.h2_inB M _ hx) hB, mf_mi v, ?_⟩
    show (if IdealCnt11b.h2 (Mi v) = (M : Int) then (1 : Int) else ZZ.zero) = Iso11E1a.RA M v
    unfold Iso11E1a.RA
    rw [ite_pos' _ _ hx, ite_pos' _ _ hq]

/-- **the first term of row 2 is r_A(p N).** -/
theorem ind_sa (N : Nat) :
    sumK ZZ (DoubleCnt11b.ind m N) (box4 (InertRow11b.B m N)) = Iso11T2z.SA ((2 * m + 1 + 1 + 1) * N) :=
  (sumK_ext ZZ _ (fun x => if IdealCnt11b.h2 x = (((2 * m + 1 + 1 + 1) * N : Nat) : Int) then (1 : Int) else ZZ.zero)
    (fun _ => rfl) _).trans
    (h2_count ((2 * m + 1 + 1 + 1) * N) (InertRow11b.B m N) (Iso11T2z.le_mul 120 192 _ (Iso11T2z.cle _ _ rfl)))

/-- **N = p M: the divisible vectors of A count r_A(M).** -/
theorem d2_scale (M : Nat) :
    sumK ZZ (InertSum11b.D m ((2 * m + 1 + 1 + 1) * M)) (box4 (InertRow11b.B m ((2 * m + 1 + 1 + 1) * M)))
      = Iso11T2z.SA M := by
  have ep : ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1) * M : Nat) : Int)
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) * Int.ofNat M :=
    show Int.ofNat ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M)) = Int.ofNat ((2 * m + 1 + 1 + 1) * (2 * m + 1 + 1 + 1) * M) by
      rw [show (2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M) = (2 * m + 1 + 1 + 1) * (2 * m + 1 + 1 + 1) * M by lib_nat]
  refine (bij_count _ (192 * M) (InertSum11b.D m ((2 * m + 1 + 1 + 1) * M)) (Iso11E1a.RA M)
    (fun x => Mf (qt4 (2 * m + 1 + 1) x)) (fun v => sc ((2 * m + 1 + 1 + 1 : Nat) : Int) (Mi v)) ?_ ?_).trans rfl
  · intro x hx
    have hc : dv4 (2 * m + 1 + 1) x ∧ IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1) * M : Nat) : Int) := by
      by_cases k : dv4 (2 * m + 1 + 1) x ∧ IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1) * M : Nat) : Int)
      · exact k
      · exact absurd (by unfold InertSum11b.D; rw [ite_neg' _ _ k]; rfl) hx
    obtain ⟨⟨d1, d2, d3, d4⟩, hq⟩ := hc
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
    have back : sc ((2 * m + 1 + 1 + 1 : Nat) : Int) (qt4 (2 * m + 1 + 1) ((x1, x2), (x3, x4))) = ((x1, x2), (x3, x4)) :=
      Prod.ext (Prod.ext (ScaleCnt11.of_rs _ x1 d1).symm (ScaleCnt11.of_rs _ x2 d2).symm)
        (Prod.ext (ScaleCnt11.of_rs _ x3 d3).symm (ScaleCnt11.of_rs _ x4 d4).symm)
    have hy : IdealCnt11b.h2 (qt4 (2 * m + 1 + 1) ((x1, x2), (x3, x4))) = Int.ofNat M := by
      apply ScaleCnt11.cancel2 (2 * m + 1 + 1)
      rw [← h2_sc, back, hq, ep]
    have hv : Iso11T2h.qA4 (Mf (qt4 (2 * m + 1 + 1) ((x1, x2), (x3, x4)))) = Int.ofNat M := (h2_mf _).trans hy
    refine ⟨TypeCnt11.box120 M _ hv, ?_, ?_⟩
    · show sc ((2 * m + 1 + 1 + 1 : Nat) : Int) (Mi (Mf (qt4 (2 * m + 1 + 1) ((x1, x2), (x3, x4))))) = ((x1, x2), (x3, x4))
      rw [mi_mf, back]
    · show Iso11E1a.RA M (Mf (qt4 (2 * m + 1 + 1) ((x1, x2), (x3, x4)))) = InertSum11b.D m ((2 * m + 1 + 1 + 1) * M) ((x1, x2), (x3, x4))
      unfold Iso11E1a.RA InertSum11b.D
      rw [ite_pos' _ _ hv, ite_pos' _ _ ⟨⟨d1, d2, d3, d4⟩, hq⟩]
  · intro v hv
    have hq : Iso11T2h.qA4 v = Int.ofNat M := by
      by_cases k : Iso11T2h.qA4 v = Int.ofNat M
      · exact k
      · exact absurd (show Iso11E1a.RA M v = ZZ.zero by unfold Iso11E1a.RA; rw [ite_neg' _ _ k]) hv
    have hx : IdealCnt11b.h2 (sc ((2 * m + 1 + 1 + 1 : Nat) : Int) (Mi v))
        = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1) * M : Nat) : Int) := by
      rw [h2_sc, h2_mi, hq, ep]
    have hd : dv4 (2 * m + 1 + 1) (sc ((2 * m + 1 + 1 + 1 : Nat) : Int) (Mi v)) := by
      generalize Mi v = u
      obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := u
      exact ⟨ScaleCnt11.rs_mul _ u1, ScaleCnt11.rs_mul _ u2, ScaleCnt11.rs_mul _ u3, ScaleCnt11.rs_mul _ u4⟩
    have hqt : qt4 (2 * m + 1 + 1) (sc ((2 * m + 1 + 1 + 1 : Nat) : Int) (Mi v)) = Mi v := by
      generalize Mi v = u
      obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩⟩ := u
      exact Prod.ext (Prod.ext (ScaleCnt11.qt_mul _ u1) (ScaleCnt11.qt_mul _ u2))
        (Prod.ext (ScaleCnt11.qt_mul _ u3) (ScaleCnt11.qt_mul _ u4))
    have hB : 120 * ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M)) ≤ InertRow11b.B m ((2 * m + 1 + 1 + 1) * M) :=
      Iso11T2z.le_mul 120 192 _ (Iso11T2z.cle _ _ rfl)
    refine ⟨Iso11T2z.inB_mono _ _ _ (H2Bound11.h2_inB ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M)) _ hx) hB, ?_, ?_⟩
    · show Mf (qt4 (2 * m + 1 + 1) (sc ((2 * m + 1 + 1 + 1 : Nat) : Int) (Mi v))) = v
      rw [hqt, mf_mi]
    · show InertSum11b.D m ((2 * m + 1 + 1 + 1) * M) (sc ((2 * m + 1 + 1 + 1 : Nat) : Int) (Mi v)) = Iso11E1a.RA M v
      unfold InertSum11b.D Iso11E1a.RA
      rw [ite_pos' _ _ ⟨hd, hx⟩, ite_pos' _ _ hq]

/-- **p ∤ N: no divisible vector of A has H₂ = p N.** -/
theorem d2_zero (N B : Nat) (hN : ∀ K : Int, (N : Int) ≠ ((2 * m + 1 + 1 + 1 : Nat) : Int) * K) :
    sumK ZZ (InertSum11b.D m N) (box4 B) = ZZ.zero := by
  refine zsumZ _ (fun x => ?_) _
  unfold InertSum11b.D
  by_cases hc : dv4 (2 * m + 1 + 1) x ∧ IdealCnt11b.h2 x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)
  · exfalso
    obtain ⟨⟨d1, d2, d3, d4⟩, hq⟩ := hc
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
    have back : sc ((2 * m + 1 + 1 + 1 : Nat) : Int) (qt4 (2 * m + 1 + 1) ((x1, x2), (x3, x4))) = ((x1, x2), (x3, x4)) :=
      Prod.ext (Prod.ext (ScaleCnt11.of_rs _ x1 d1).symm (ScaleCnt11.of_rs _ x2 d2).symm)
        (Prod.ext (ScaleCnt11.of_rs _ x3 d3).symm (ScaleCnt11.of_rs _ x4 d4).symm)
    generalize hy : qt4 (2 * m + 1 + 1) ((x1, x2), (x3, x4)) = y at back
    have h1 : ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1 : Nat) : Int) * IdealCnt11b.h2 y)
        = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int) := by
      rw [← hq, ← back, h2_sc]
      generalize ((2 * m + 1 + 1 + 1 : Nat) : Int) = q
      generalize IdealCnt11b.h2 y = t
      lib_int
    exact hN (IdealCnt11b.h2 y) (ScaleCnt11.cancel (2 * m + 1 + 1) _ _ h1).symm
  · exact ite_neg' _ _ hc

end H2Count11

#print axioms H2Count11.h2_sc
#print axioms H2Count11.h2_mf
#print axioms H2Count11.h2_mi
#print axioms H2Count11.h2_count
#print axioms H2Count11.ind_sa
#print axioms H2Count11.d2_scale
#print axioms H2Count11.d2_zero

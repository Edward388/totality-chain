/-
  lang/ScaleRow11 — T51 / G4 (b2), (E1b uniform) row 1, the term p · #{x : p | x, N x = p N}: **it is p r₁(M) when
  N = p M, and 0 when p ∤ N** (p = 2m + 3):
    d_scale   Σ_{box4 B(pM)} [p | x ∧ N x = p · pM] = r₁(M)          (lang/ScaleCnt11.scale_count, x = p y)
    d_zero    N ≠ p K for all integers K ⇒ Σ_{box4 B} [p | x ∧ N x = p N] = 0  (x = p y gives N = p N(y))
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.InertRow11
import lib.IntRing

namespace ScaleRow11

open FTAChain YMChain FiniteRecChain BijCount
open ScaleCnt11 (qn dv4 sc qt4)

variable (m : Nat)

/-- p · (p M) = (p p) M inside the indicator. -/
theorem d_eq (M : Nat) (x : P4) :
    InertSum11.D m ((2 * m + 1 + 1 + 1) * M) x = ScaleCnt11.P (2 * m + 1 + 1) M x := by
  have e : ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1) * M : Nat) : Int)
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) * ((2 * m + 1 + 1 + 1 : Nat) : Int) * (M : Int) :=
    show Int.ofNat ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M)) = Int.ofNat ((2 * m + 1 + 1 + 1) * (2 * m + 1 + 1 + 1) * M) by
      rw [show (2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M) = (2 * m + 1 + 1 + 1) * (2 * m + 1 + 1 + 1) * M by lib_nat]
  unfold InertSum11.D ScaleCnt11.P
  rw [e]

/-- **N = p M: the divisible vectors count r₁(M).** -/
theorem d_scale (M : Nat) :
    sumK ZZ (InertSum11.D m ((2 * m + 1 + 1 + 1) * M)) (box4 (InertRow11.B m ((2 * m + 1 + 1 + 1) * M))) = Iso11T2z.S1 M := by
  rw [sumK_ext ZZ _ _ (d_eq m M) _]
  rw [ScaleCnt11.scale_count (2 * m + 1 + 1) M (192 * M) (InertRow11.B m ((2 * m + 1 + 1 + 1) * M))
    (fun y h => TypeCnt11.box12 M y h)
    (fun x h => Iso11T2z.inB_mono (12 * ((2 * m + 1 + 1 + 1) * (2 * m + 1 + 1 + 1) * M)) _ x
      (Iso11T2z.qn_inB ((2 * m + 1 + 1 + 1) * (2 * m + 1 + 1 + 1) * M) x h)
      (Nat.le_trans (Iso11T2z.le_mul 12 192 _ (Iso11T2z.cle _ _ rfl))
        (Nat.le_of_eq (show 192 * ((2 * m + 1 + 1 + 1) * (2 * m + 1 + 1 + 1) * M)
          = 192 * ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * M)) by lib_nat))))]
  exact sumK_ext ZZ _ _ (fun _ => rfl) _

/-- 1 ≠ p K for every integer K. -/
theorem one_ne (K : Int) : ((1 : Nat) : Int) ≠ ((2 * m + 1 + 1 + 1 : Nat) : Int) * K := by
  cases K with
  | ofNat k =>
    cases k with
    | zero => exact fun h => Nat.noConfusion (Int.ofNat.inj h)
    | succ k => exact fun h => Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj h))
  | negSucc k => exact fun h => Int.noConfusion h

/-- **p ∤ N: no divisible vector has norm p N.** -/
theorem d_zero (N B : Nat) (hN : ∀ K : Int, (N : Int) ≠ ((2 * m + 1 + 1 + 1 : Nat) : Int) * K) :
    sumK ZZ (InertSum11.D m N) (box4 B) = ZZ.zero := by
  refine zsumZ _ (fun x => ?_) _
  unfold InertSum11.D
  by_cases hc : dv4 (2 * m + 1 + 1) x ∧ qn x = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int)
  · exfalso
    obtain ⟨⟨d1, d2, d3, d4⟩, hq⟩ := hc
    obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
    have back : sc ((2 * m + 1 + 1 + 1 : Nat) : Int) (qt4 (2 * m + 1 + 1) ((x1, x2), (x3, x4))) = ((x1, x2), (x3, x4)) :=
      Prod.ext (Prod.ext (ScaleCnt11.of_rs _ x1 d1).symm (ScaleCnt11.of_rs _ x2 d2).symm)
        (Prod.ext (ScaleCnt11.of_rs _ x3 d3).symm (ScaleCnt11.of_rs _ x4 d4).symm)
    generalize hy : qt4 (2 * m + 1 + 1) ((x1, x2), (x3, x4)) = y at back
    have h1 : ((2 * m + 1 + 1 + 1 : Nat) : Int) * (((2 * m + 1 + 1 + 1 : Nat) : Int) * qn y)
        = ((2 * m + 1 + 1 + 1 : Nat) : Int) * (N : Int) := by
      rw [← hq, ← back, ScaleCnt11.qn_sc]
      generalize ((2 * m + 1 + 1 + 1 : Nat) : Int) = q
      generalize qn y = t
      lib_int
    have h2 := ScaleCnt11.cancel (2 * m + 1 + 1) _ _ h1
    exact hN (qn y) h2.symm
  · exact ite_neg' _ _ hc

end ScaleRow11

#print axioms ScaleRow11.d_eq
#print axioms ScaleRow11.d_scale
#print axioms ScaleRow11.one_ne
#print axioms ScaleRow11.d_zero

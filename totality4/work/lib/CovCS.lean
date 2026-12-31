/-
  lib/CovCS.lean — T46 shared library: Cauchy–Schwarz for the covariance of a list of pairs.

    diffs        the list of difference pairs (x_i − x_j, y_i − y_j), i < j
    sA/sB/sC_diffs   Σ over diffs = pairSq of the x's, pairSq of the y's, covPair
    cov_cs       covPair² ≤ pairSq(x) · pairSq(y)
                 (n Σxy − ΣxΣy)² ≤ (n Σx² − (Σx)²)(n Σy² − (Σy)²) via CovId and PsumVar)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CovId
import lib.PsumVar
import lib.ORingCS

namespace LibCovCS
open DetChain LibRing LibCovId LibPsumVar

variable {R : Type} (K : CRing R)

def dRow (a : R × R) (l : List (R × R)) : List (R × R) :=
  l.map (fun b => (sub K a.1 b.1, sub K a.2 b.2))

def diffs : List (R × R) → List (R × R)
  | [] => []
  | a :: l => dRow K a l ++ diffs l

theorem sA_app (l2 : List (R × R)) : ∀ l1 : List (R × R), LibCS.sA K (l1 ++ l2) = K.add (LibCS.sA K l1) (LibCS.sA K l2)
  | [] => by show LibCS.sA K l2 = K.add K.zero (LibCS.sA K l2); lib_ring
  | p :: l1 => by
    show K.add (K.mul p.1 p.1) (LibCS.sA K (l1 ++ l2)) = K.add (K.add (K.mul p.1 p.1) (LibCS.sA K l1)) (LibCS.sA K l2)
    rw [sA_app l2 l1]; lib_ring

theorem sB_app (l2 : List (R × R)) : ∀ l1 : List (R × R), LibCS.sB K (l1 ++ l2) = K.add (LibCS.sB K l1) (LibCS.sB K l2)
  | [] => by show LibCS.sB K l2 = K.add K.zero (LibCS.sB K l2); lib_ring
  | p :: l1 => by
    show K.add (K.mul p.2 p.2) (LibCS.sB K (l1 ++ l2)) = K.add (K.add (K.mul p.2 p.2) (LibCS.sB K l1)) (LibCS.sB K l2)
    rw [sB_app l2 l1]; lib_ring

theorem sC_app (l2 : List (R × R)) : ∀ l1 : List (R × R), LibCS.sC K (l1 ++ l2) = K.add (LibCS.sC K l1) (LibCS.sC K l2)
  | [] => by show LibCS.sC K l2 = K.add K.zero (LibCS.sC K l2); lib_ring
  | p :: l1 => by
    show K.add (K.mul p.1 p.2) (LibCS.sC K (l1 ++ l2)) = K.add (K.add (K.mul p.1 p.2) (LibCS.sC K l1)) (LibCS.sC K l2)
    rw [sC_app l2 l1]; lib_ring

theorem sA_dRow (a : R × R) : ∀ l : List (R × R), LibCS.sA K (dRow K a l) = rowSq K a.1 (l.map Prod.fst)
  | [] => rfl
  | b :: l => by
    show K.add (K.mul (sub K a.1 b.1) (sub K a.1 b.1)) (LibCS.sA K (dRow K a l)) =
      K.add (K.mul (sub K a.1 b.1) (sub K a.1 b.1)) (rowSq K a.1 (l.map Prod.fst))
    rw [sA_dRow a l]

theorem sB_dRow (a : R × R) : ∀ l : List (R × R), LibCS.sB K (dRow K a l) = rowSq K a.2 (l.map Prod.snd)
  | [] => rfl
  | b :: l => by
    show K.add (K.mul (sub K a.2 b.2) (sub K a.2 b.2)) (LibCS.sB K (dRow K a l)) =
      K.add (K.mul (sub K a.2 b.2) (sub K a.2 b.2)) (rowSq K a.2 (l.map Prod.snd))
    rw [sB_dRow a l]

theorem sC_dRow (a : R × R) : ∀ l : List (R × R), LibCS.sC K (dRow K a l) = covRow K a l
  | [] => rfl
  | b :: l => by
    show K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (LibCS.sC K (dRow K a l)) =
      K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l)
    rw [sC_dRow a l]

theorem sA_diffs : ∀ l : List (R × R), LibCS.sA K (diffs K l) = pairSq K (l.map Prod.fst)
  | [] => rfl
  | a :: l => by
    show LibCS.sA K (dRow K a l ++ diffs K l) = K.add (rowSq K a.1 (l.map Prod.fst)) (pairSq K (l.map Prod.fst))
    rw [sA_app K, sA_dRow K a l, sA_diffs l]

theorem sB_diffs : ∀ l : List (R × R), LibCS.sB K (diffs K l) = pairSq K (l.map Prod.snd)
  | [] => rfl
  | a :: l => by
    show LibCS.sB K (dRow K a l ++ diffs K l) = K.add (rowSq K a.2 (l.map Prod.snd)) (pairSq K (l.map Prod.snd))
    rw [sB_app K, sB_dRow K a l, sB_diffs l]

theorem sC_diffs : ∀ l : List (R × R), LibCS.sC K (diffs K l) = covPair K l
  | [] => rfl
  | a :: l => by
    show LibCS.sC K (dRow K a l ++ diffs K l) = K.add (covRow K a l) (covPair K l)
    rw [sC_app K, sC_dRow K a l, sC_diffs l]

theorem cov_cs (O : YMChain.ORing K) (l : List (R × R)) :
    O.le (K.mul (covPair K l) (covPair K l)) (K.mul (pairSq K (l.map Prod.fst)) (pairSq K (l.map Prod.snd))) := by
  have h := LibORCS.cs_O K O (diffs K l)
  rw [sC_diffs K l, sA_diffs K l, sB_diffs K l] at h
  exact h

end LibCovCS

#print axioms LibCovCS.sA_diffs
#print axioms LibCovCS.sC_diffs
#print axioms LibCovCS.cov_cs

#print axioms LibCovCS.sA_app
#print axioms LibCovCS.sB_app
#print axioms LibCovCS.sC_app
#print axioms LibCovCS.sA_dRow
#print axioms LibCovCS.sB_dRow
#print axioms LibCovCS.sC_dRow
#print axioms LibCovCS.sB_diffs

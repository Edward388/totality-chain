/-
  lib/Gruss.lean — T46 shared library: Grüss' covariance inequality in squared form (ordered ring, no division).

    mem_map_fst / mem_map_snd   bounds on the pairs pass to the coordinate lists
    gruss   x_i ∈ [m, M], y_i ∈ [m', M']:
            16 · covPair² ≤ (n² (M − m)²) · (n² (M' − m')²)
            (|Cov| ≤ (M − m)(M' − m')/4)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CovCS
import lib.Popoviciu
import lib.PsumPowMeanJ

namespace LibGruss
open DetChain LibRing YMChain LibPascalLC LibCovId LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem mem_map_fst (P : R → Prop) : ∀ l : List (R × R), (∀ p, List.Mem p l → P p.1) →
    ∀ x, List.Mem x (l.map Prod.fst) → P x
  | [], _, _, h => nomatch h
  | a :: l, hp, x, h => by
    cases h with
    | head => exact hp a (List.Mem.head l)
    | tail _ hm => exact mem_map_fst P l (fun p hq => hp p (List.Mem.tail a hq)) x hm

theorem mem_map_snd (P : R → Prop) : ∀ l : List (R × R), (∀ p, List.Mem p l → P p.2) →
    ∀ x, List.Mem x (l.map Prod.snd) → P x
  | [], _, _, h => nomatch h
  | a :: l, hp, x, h => by
    cases h with
    | head => exact hp a (List.Mem.head l)
    | tail _ hm => exact mem_map_snd P l (fun p hq => hp p (List.Mem.tail a hq)) x hm

theorem gruss (m M m' M' : R) (l : List (R × R))
    (hx : ∀ p, List.Mem p l → O.le m p.1 ∧ O.le p.1 M) (hy : ∀ p, List.Mem p l → O.le m' p.2 ∧ O.le p.2 M') :
    O.le (K.mul (K.mul (castN K 4) (castN K 4)) (K.mul (covPair K l) (covPair K l)))
      (K.mul (K.mul (K.mul (castN K l.length) (castN K l.length)) (K.mul (sub K M m) (sub K M m)))
        (K.mul (K.mul (castN K l.length) (castN K l.length)) (K.mul (sub K M' m') (sub K M' m')))) := by
  have h1 := LibCovCS.cov_cs K O l
  have px := LibPopoviciu.popoviciu K O m M (l.map Prod.fst) (mem_map_fst (fun x => O.le m x ∧ O.le x M) l hx)
  have py := LibPopoviciu.popoviciu K O m' M' (l.map Prod.snd) (mem_map_snd (fun x => O.le m' x ∧ O.le x M') l hy)
  rw [LibPsumPowMeanJ.length_map_] at px py
  have c4 := LibPsumPowMean.castN_nn K O 4
  have c16 := O.mul_nonneg _ _ c4 c4
  have ha := O.mul_le_mul_right _ _ _ h1 c16
  have nb : O.le K.zero (K.mul (castN K 4) (pairSq K (l.map Prod.snd))) :=
    O.mul_nonneg _ _ c4 (LibEsym2Var.pairSq_nn K O _)
  have nA : O.le K.zero (K.mul (K.mul (castN K l.length) (castN K l.length)) (K.mul (sub K M m) (sub K M m))) :=
    O.mul_nonneg _ _ (LibPsumCS.sq_nn_ K O _) (LibPsumCS.sq_nn_ K O _)
  have s1 := O.mul_le_mul_right _ _ _ px nb
  have s2 := O.mul_le_mul_right _ _ _ py nA
  refine O.le_trans _ _ _ (congr_le K O (by lib_ring) rfl ha) ?_
  refine O.le_trans _ _ _ (congr_le K O (by lib_ring) rfl s1) ?_
  exact congr_le K O (by lib_ring) (by lib_ring) s2

end LibGruss

#print axioms LibGruss.mem_map_fst
#print axioms LibGruss.gruss

#print axioms LibGruss.mem_map_snd

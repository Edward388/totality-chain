/-
  lib/TailGeom.lean — T46 shared library: the Cauchy-product tail of two geometric majorants is small
  (ordered field, 1 ≠ 0; p k = (1/2)^k).
    fsum_congr, tr_congr    termwise equal sequences have equal partial sums and tails (no funext)
    pw_add                  h^(m+k) = h^m h^k
    castN_two_mul           (2m : R) = 2 · m
    cast_pw_le_one          m (1/2)^m ≤ 1
    tr_geom                 a ≥ 0 ⇒ tr B (a p) n ≤ 4 a n p_n   with B_j = 2 p_j
    tr_geom_even            tr B (a p) (2m) ≤ 8 a p_m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RowsTail
import lib.GeomSumLim
import lib.SeriesLin

namespace LibTailGeom
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibSConvPoly LibRowsTail LibGeomSumLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem fsum_congr {c d : Nat → R} (h : ∀ i, c i = d i) : ∀ n, fsum K c n = fsum K d n
  | 0 => rfl
  | n + 1 => by show K.add (fsum K c n) (c n) = K.add (fsum K d n) (d n); rw [fsum_congr h n, h n]

theorem tr_congr (hs : Nat → R) : ∀ n {c d : Nat → R}, (∀ i, c i = d i) → tr K hs c n = tr K hs d n
  | 0, _, _, _ => rfl
  | n + 1, c, d, h => by
    show K.add (K.mul (fsum K (fun i => c (i + 1)) n) (hs n)) (tr K hs (fun i => c (i + 1)) n)
      = K.add (K.mul (fsum K (fun i => d (i + 1)) n) (hs n)) (tr K hs (fun i => d (i + 1)) n)
    rw [fsum_congr K (fun i => h (i + 1)) n, tr_congr hs n (fun i => h (i + 1))]

theorem pw_add (h : R) (m : Nat) : ∀ k, LibGeomCauchy.pw K h (m + k) = K.mul (LibGeomCauchy.pw K h m) (LibGeomCauchy.pw K h k)
  | 0 => by show LibGeomCauchy.pw K h m = K.mul (LibGeomCauchy.pw K h m) K.one; lib_ring
  | k + 1 => by
    show K.mul (LibGeomCauchy.pw K h (m + k)) h = K.mul (LibGeomCauchy.pw K h m) (K.mul (LibGeomCauchy.pw K h k) h)
    rw [pw_add h m k]; lib_ring

theorem castN_two_mul : ∀ m, castN K (2 * m) = K.mul (two K) (castN K m)
  | 0 => by show K.zero = K.mul (two K) K.zero; lib_ring
  | m + 1 => by
    show K.add K.one (K.add K.one (castN K (2 * m))) = K.mul (two K) (K.add K.one (castN K m))
    rw [castN_two_mul m]; unfold two; lib_ring

include h10 in
theorem cast_pw_le_one (m : Nat) : le K P (K.mul (castN K m) (LibGeomCauchy.pw K (hv K P F) m)) K.one := by
  have t := le_mul_left K P (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) m) (LibGeomCauchy.cast_le_pw2 K P m)
  have p2 := LibGeomCauchy.pw_two K (hv_two K P F h10) m
  rw [show K.mul (LibGeomCauchy.pw K (hv K P F) m) (LibGeomCauchy.pw K (two K) m) = K.one by
    rw [← p2]] at t
  rw [show K.mul (castN K m) (LibGeomCauchy.pw K (hv K P F) m) = K.mul (LibGeomCauchy.pw K (hv K P F) m) (castN K m) by lib_ring]
  exact t

/-- The majorant B_j = 2 (1/2)^j. -/
def Bm (j : Nat) : R := K.mul (two K) (LibGeomCauchy.pw K (hv K P F) j)

include h10 in
theorem shift_sum_le (a : R) (ha : P.nn a) (n : Nat) :
    le K P (fsum K (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) (i + 1))) n) a := by
  have e1 : fsum K (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) (i + 1))) n
      = K.mul (K.mul a (hv K P F)) (fsum K (LibGeomCauchy.pw K (hv K P F)) n) := by
    rw [fsum_congr K (d := fun i => K.mul (K.mul a (hv K P F)) (LibGeomCauchy.pw K (hv K P F) i))
      (fun i => by show K.mul a (K.mul (LibGeomCauchy.pw K (hv K P F) i) (hv K P F)) = _; lib_ring) n]
    exact LibSeriesLin.fsum_smul K _ _ n
  rw [e1, geom_sum_half K P F h10 n]
  have e := hv_two K P F h10
  show P.nn (sub K a (K.mul (K.mul a (hv K P F)) (sub K (two K) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) n)))))
  have q : sub K a (K.mul (K.mul a (hv K P F)) (sub K (two K) (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) n))))
      = K.mul a (LibGeomCauchy.pw K (hv K P F) n) := by
    unfold two at e ⊢; unfold sub; lib_lc K [e] [K.add (K.mul a (LibGeomCauchy.pw K (hv K P F) n)) (K.neg a)]
  rw [q]
  exact P.nn_mul _ _ ha (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) n)

include h10 in
/-- **The tail of two geometric majorants.** -/
theorem tr_geom : ∀ n (a : R), P.nn a →
    le K P (tr K (Bm K P F) (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) i)) n)
      (K.mul (K.mul (two K) (two K)) (K.mul a (K.mul (castN K n) (LibGeomCauchy.pw K (hv K P F) n))))
  | 0, a, _ => by
    show P.nn (sub K (K.mul (K.mul (two K) (two K)) (K.mul a (K.mul K.zero K.one))) K.zero)
    rw [show sub K (K.mul (K.mul (two K) (two K)) (K.mul a (K.mul K.zero K.one))) K.zero = K.zero by unfold sub; lib_ring]
    exact P.nn_zero
  | n + 1, a, ha => by
    have hvn := hv_nn K P F h10
    have pn := LibGeomCauchy.pw_nn K P hvn n
    have hBn : P.nn (Bm K P F n) := P.nn_mul _ _ (LibGeomCauchy.nn_two K P) pn
    have ih := tr_geom n (K.mul a (hv K P F)) (P.nn_mul _ _ ha hvn)
    rw [← tr_congr K (Bm K P F) n (c := fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) (i + 1)))
      (fun i => by show K.mul a (K.mul (LibGeomCauchy.pw K (hv K P F) i) (hv K P F)) = _; lib_ring)] at ih
    have s := le_mul_left K P hBn (shift_sum_le K P F h10 a ha n)
    have t := le_add2 K P s ih
    show le K P (K.add (K.mul (fsum K (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) (i + 1))) n) (Bm K P F n))
        (tr K (Bm K P F) (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) (i + 1))) n)) _
    rw [show K.mul (fsum K (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) (i + 1))) n) (Bm K P F n)
      = K.mul (Bm K P F n) (fsum K (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) (i + 1))) n) by lib_ring]
    apply le_trans K P t
    have e := hv_two K P F h10
    show P.nn (sub K (K.mul (K.mul (two K) (two K)) (K.mul a (K.mul (K.add K.one (castN K n))
        (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F)))))
      (K.add (K.mul (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) n)) a)
        (K.mul (K.mul (two K) (two K)) (K.mul (K.mul a (hv K P F)) (K.mul (castN K n) (LibGeomCauchy.pw K (hv K P F) n))))))
    have q : sub K (K.mul (K.mul (two K) (two K)) (K.mul a (K.mul (K.add K.one (castN K n))
        (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F)))))
      (K.add (K.mul (K.mul (two K) (LibGeomCauchy.pw K (hv K P F) n)) a)
        (K.mul (K.mul (two K) (two K)) (K.mul (K.mul a (hv K P F)) (K.mul (castN K n) (LibGeomCauchy.pw K (hv K P F) n)))))
      = K.zero := by
      unfold two at e ⊢; unfold sub; lib_lc K [e] [K.mul (K.mul (K.add K.one K.one) a) (LibGeomCauchy.pw K (hv K P F) n)]
    rw [q]; exact P.nn_zero

include h10 in
/-- **Along even indices the tail is at most 8 a (1/2)^m.** -/
theorem tr_geom_even (a : R) (ha : P.nn a) (m : Nat) :
    le K P (tr K (Bm K P F) (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) i)) (2 * m))
      (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul a (LibGeomCauchy.pw K (hv K P F) m))) := by
  apply le_trans K P (tr_geom K P F h10 (2 * m) a ha)
  rw [castN_two_mul K m, show 2 * m = m + m by lib_nat, pw_add K _ m m]
  have c1 := cast_pw_le_one K P F h10 m
  have hpm := LibGeomCauchy.pw_nn K P (hv_nn K P F h10) m
  have k := P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) (LibGeomCauchy.nn_two K P))
    (LibGeomCauchy.nn_two K P)) (P.nn_mul _ _ ha hpm)) c1
  show P.nn (sub K _ _)
  have q : K.mul (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul a (LibGeomCauchy.pw K (hv K P F) m)))
      (sub K K.one (K.mul (castN K m) (LibGeomCauchy.pw K (hv K P F) m)))
      = sub K (K.mul (K.mul (K.mul (two K) (two K)) (two K)) (K.mul a (LibGeomCauchy.pw K (hv K P F) m)))
          (K.mul (K.mul (two K) (two K)) (K.mul a (K.mul (K.mul (two K) (castN K m))
            (K.mul (LibGeomCauchy.pw K (hv K P F) m) (LibGeomCauchy.pw K (hv K P F) m))))) := by
    unfold sub; lib_ring
  rw [q] at k; exact k

end LibTailGeom

#print axioms LibTailGeom.fsum_congr
#print axioms LibTailGeom.tr_congr
#print axioms LibTailGeom.pw_add
#print axioms LibTailGeom.castN_two_mul
#print axioms LibTailGeom.cast_pw_le_one
#print axioms LibTailGeom.shift_sum_le
#print axioms LibTailGeom.tr_geom
#print axioms LibTailGeom.tr_geom_even

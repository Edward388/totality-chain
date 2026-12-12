/-
  lib/ConvGeomBound.lean — T46 shared library: majorants bound Cauchy products, and the Cauchy product of two
  geometric majorants (ordered field, 1 ≠ 0; p_k = (1/2)^k, B = TailGeom.Bm = 2p).
    conv_close              |c_i| ≤ A_i, |h_j| ≤ B_j ⇒ |Σ_{i+j=n} c_i h_j| ≤ Σ_{i+j=n} A_i B_j
    conv_geom               Σ_{i+j=n} (a p_i)(2 p_j) = 2a (n+1) p_n
    conv_geom_even          a ≥ 0 ⇒ Σ_{i+j=2m} (a p_i)(2 p_j) ≤ 2a · 3 p_m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TailGeom
import lib.CsSnSqCoef
import lib.CsSnCauchy

namespace LibConvGeomBound
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibConvAnti LibTailGeom LibCsSnSqCoef LibCsSnCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F h10 in
/-- **Majorants bound a Cauchy product.** -/
theorem conv_close (h B : Nat → R) (hb : ∀ j, Close K P (B j) (h j) K.zero) : ∀ n (c A : Nat → R),
    (∀ i, Close K P (A i) (c i) K.zero) → Close K P (conv K A B n) (conv K c h n) K.zero
  | 0, _, _, ha => close_mul K P F h10 (ha 0) (hb 0)
  | n + 1, c, A, ha => by
    have t := close_add K P (close_mul K P F h10 (ha 0) (hb (n + 1)))
      (conv_close h B hb n (fun i => c (i + 1)) (fun i => A (i + 1)) (fun i => ha (i + 1)))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at t
    exact t

include h10 in
theorem conv_geom : ∀ n (a : R),
    conv K (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) i)) (Bm K P F) n
      = K.mul (K.mul (two K) a) (K.mul (castN K (n + 1)) (LibGeomCauchy.pw K (hv K P F) n))
  | 0, a => by
    show K.mul (K.mul a K.one) (K.mul (two K) K.one) = K.mul (K.mul (two K) a) (K.mul (K.add K.one K.zero) K.one)
    lib_ring
  | n + 1, a => by
    have e := conv_congr K n (c := fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) (i + 1)))
      (c' := fun i => K.mul (K.mul a (hv K P F)) (LibGeomCauchy.pw K (hv K P F) i)) (h := Bm K P F) (h' := Bm K P F)
      (fun i => by show K.mul a (K.mul (LibGeomCauchy.pw K (hv K P F) i) (hv K P F)) = _; lib_ring) (fun _ => rfl)
    have ih := conv_geom n (K.mul a (hv K P F))
    have q := hv_two K P F h10
    show K.add (K.mul (K.mul a K.one) (K.mul (two K) (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F))))
        (conv K (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) (i + 1))) (Bm K P F) n)
      = K.mul (K.mul (two K) a) (K.mul (K.add K.one (castN K (n + 1))) (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F)))
    rw [e, ih]; lib_ring

include h10 in
/-- **Along even indices the geometric Cauchy product is at most 6a (1/2)^m.** -/
theorem conv_geom_even (a : R) (ha : P.nn a) (m : Nat) :
    le K P (conv K (fun i => K.mul a (LibGeomCauchy.pw K (hv K P F) i)) (Bm K P F) (2 * m))
      (K.mul (K.mul (two K) a) (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m))) := by
  rw [conv_geom K P F h10 (2 * m) a]
  show P.nn (sub K _ (K.mul (K.mul (two K) a) (K.mul (K.add K.one (castN K (2 * m))) (LibGeomCauchy.pw K (hv K P F) (2 * m)))))
  rw [castN_two_mul K m, show 2 * m = m + m by lib_nat, pw_add K _ m m]
  have hp := LibGeomCauchy.pw_nn K P (hv_nn K P F h10) m
  have t1 : le K P (LibGeomCauchy.pw K (hv K P F) m) K.one := by
    have t := pw_shift_le K P F h10 0 m
    rw [show 0 + m = m by lib_nat] at t
    exact t
  have t2 := cast_pw_le_one K P F h10 m
  have k := P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) ha) hp) (P.nn_add _ _ t1 (P.nn_add _ _ t2 t2))
  rw [show K.mul (K.mul (K.mul (two K) a) (LibGeomCauchy.pw K (hv K P F) m))
      (K.add (sub K K.one (LibGeomCauchy.pw K (hv K P F) m))
        (K.add (sub K K.one (K.mul (castN K m) (LibGeomCauchy.pw K (hv K P F) m)))
          (sub K K.one (K.mul (castN K m) (LibGeomCauchy.pw K (hv K P F) m)))))
    = sub K (K.mul (K.mul (two K) a) (K.mul (K.add K.one (two K)) (LibGeomCauchy.pw K (hv K P F) m)))
        (K.mul (K.mul (two K) a) (K.mul (K.add K.one (K.mul (two K) (castN K m)))
          (K.mul (LibGeomCauchy.pw K (hv K P F) m) (LibGeomCauchy.pw K (hv K P F) m)))) by
    unfold two; unfold sub; lib_ring] at k
  exact k

end LibConvGeomBound

#print axioms LibConvGeomBound.conv_close
#print axioms LibConvGeomBound.conv_geom
#print axioms LibConvGeomBound.conv_geom_even

/-
  lib/CsSnSym.lean — T46 shared library: parity of the exponential terms and of the cosine and sine sums
  (ordered field; limits Archimedean, 1 ≠ 0).
    et_neg                  (−x)^k/k! = (−1)^k x^k/k!
    sgn_even, sgn_odd       (−1)^{2k} = 1, (−1)^{2k+1} = −1
    fsum_neg                Σ (−a_k) = −Σ a_k
    cs_neg, sn_neg          cs (−x) n = cs x n,  sn (−x) n = −sn x n
    cs_lim_neg, sn_lim_neg  the limits: |C′ − C| ≤ e,  |S′ + S| ≤ e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CsSnLim
import lib.TailGeom
import lib.SConvField

namespace LibCsSnSym
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibExpCauchy LibSConvPoly LibLeibnizTest
  LibSinCosSeries LibCsSnLim LibTailGeom

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem et_neg (x : R) : ∀ k, et K P F (K.neg x) k = K.mul (sgn K k) (et K P F x k)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | k + 1 => by
    show K.mul (K.mul (et K P F (K.neg x) k) (K.neg x)) (F.inv (castN K (k + 1)))
      = K.mul (K.neg (sgn K k)) (K.mul (K.mul (et K P F x k) x) (F.inv (castN K (k + 1))))
    rw [et_neg x k]; lib_ring

theorem sgn_even : ∀ k, sgn K (2 * k) = K.one
  | 0 => rfl
  | k + 1 => by
    show K.neg (K.neg (sgn K (2 * k))) = K.one
    rw [sgn_even k]; lib_ring

theorem sgn_odd (k : Nat) : LibLeibnizTest.sgn K (2 * k + 1) = K.neg K.one := by
  show K.neg (LibLeibnizTest.sgn K (2 * k)) = K.neg K.one
  rw [sgn_even K k]

theorem fsum_neg (a : Nat → R) : ∀ n, fsum K (fun k => K.neg (a k)) n = K.neg (fsum K a n)
  | 0 => by show K.zero = K.neg K.zero; lib_ring
  | n + 1 => by
    show K.add (fsum K (fun k => K.neg (a k)) n) (K.neg (a n)) = K.neg (K.add (fsum K a n) (a n))
    rw [fsum_neg a n]; lib_ring

theorem cs_neg (x : R) (n : Nat) : cs K P F (K.neg x) n = cs K P F x n :=
  fsum_congr K (fun k => by
    show K.mul (sgn K k) (et K P F (K.neg x) (2 * k)) = K.mul (sgn K k) (et K P F x (2 * k))
    rw [et_neg K P F x (2 * k), sgn_even K k]; lib_ring) n

theorem sn_neg (x : R) (n : Nat) : sn K P F (K.neg x) n = K.neg (sn K P F x n) := by
  have q := fsum_congr K (c := fun k => K.mul (sgn K k) (et K P F (K.neg x) (2 * k + 1)))
    (d := fun k => K.neg (K.mul (sgn K k) (et K P F x (2 * k + 1)))) (fun k => by
      show K.mul (sgn K k) (et K P F (K.neg x) (2 * k + 1)) = K.neg (K.mul (sgn K k) (et K P F x (2 * k + 1)))
      rw [et_neg K P F x (2 * k + 1), sgn_odd K k]; lib_ring) n
  exact q.trans (fsum_neg K _ n)

include F in
/-- **The cosine limit is even.** -/
theorem cs_lim_neg {x C C' : R} (hC : SConv K P (kSp K P) (cs K P F x) C)
    (hC' : SConv K P (kSp K P) (cs K P F (K.neg x)) C') :
    ∀ e, PosE K P e → Close K P (K.add K.zero e) C' C :=
  lim_close K P F (fun n => by rw [cs_neg K P F x n]; exact close_refl K P P.nn_zero _) hC' hC

include F in
/-- **The sine limit is odd.** -/
theorem sn_lim_neg {x S S' : R} (hS : SConv K P (kSp K P) (sn K P F x) S)
    (hS' : SConv K P (kSp K P) (sn K P F (K.neg x)) S') :
    ∀ e, PosE K P e → Close K P (K.add K.zero e) S' (K.neg S) :=
  lim_close K P F (b := fun n => K.neg (sn K P F x n))
    (fun n => by rw [sn_neg K P F x n]; exact close_refl K P P.nn_zero _) hS' (LibSConvField.sconv_neg K P hS)

end LibCsSnSym

#print axioms LibCsSnSym.et_neg
#print axioms LibCsSnSym.sgn_even
#print axioms LibCsSnSym.sgn_odd
#print axioms LibCsSnSym.fsum_neg
#print axioms LibCsSnSym.cs_neg
#print axioms LibCsSnSym.sn_neg
#print axioms LibCsSnSym.cs_lim_neg
#print axioms LibCsSnSym.sn_lim_neg

/-
  lib/CsSnUnifUnit.lean — T46 shared library: on |x| ≤ 1 the cosine and sine partial sums converge uniformly
  (Archimedean ordered field, 1 ≠ 0).
    psum_cs, psum_sn        the series partial sums of the cosine and sine terms are cs, sn
    cs_unif_unit            cs x n → C x for every x ∈ Unit ⇒ cs · n ⇉ C on Unit
    sn_unif_unit            alike for sn
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpUnifUnit
import lib.CsSnCauchy

namespace LibCsSnUnifUnit
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibUnifLim LibExpCauchy LibExpBound
  LibMTest LibUConvSeries LibLeibnizTest LibSinCosSeries LibCsSnCauchy LibExpUnifUnit LibSConvPoly

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem psum_fsum {α : Type} (f : Nat → α → R) (x : α) : ∀ n, psum K f x n = fsum K (fun k => f k x) n
  | 0 => rfl
  | n + 1 => by
    show K.add (psum K f x n) (f n x) = K.add (fsum K (fun k => f k x) n) (f n x)
    rw [psum_fsum f x n]

include h10 in
/-- **Uniform convergence of the cosine partial sums on |x| ≤ 1.** -/
theorem cs_unif_unit (arch : ∀ x, ∃ n, le K P x (castN K n)) (C : Unit K P → R)
    (hp : ∀ x : Unit K P, SConv K P (kSp K P) (fun n => cs K P F x.1 n) (C x)) :
    UConv K P (fun n (x : Unit K P) => cs K P F x.1 n) C := by
  have u := uconv_series K P F arch (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k))) (two K) (hv K P F)
    (LibGeomCauchy.nn_two K P) (hv_nn K P F h10) (hv_two K P F h10)
    (fun x k => close_mono K P (cb_even_le K P F h10 k) (sgn_close K P (et_x_bound K P F h10 x.2 (2 * k)) k)) C
    (fun x e he => by
      obtain ⟨N, hN⟩ := hp x e he
      exact ⟨N, fun n hn => by
        have q : psum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k))) x n = cs K P F x.1 n :=
          psum_fsum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k))) x n
        show Close K P e (psum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k))) x n) (C x)
        rw [q]; exact hN n hn⟩)
  intro e he
  obtain ⟨N, hN⟩ := u e he
  exact ⟨N, fun n hn x => by
    have t : Close K P e (psum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k))) x n) (C x) := hN n hn x
    show Close K P e (cs K P F x.1 n) (C x)
    have q : psum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k))) x n = cs K P F x.1 n :=
      psum_fsum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k))) x n
    rw [q] at t; exact t⟩

include h10 in
/-- **Uniform convergence of the sine partial sums on |x| ≤ 1.** -/
theorem sn_unif_unit (arch : ∀ x, ∃ n, le K P x (castN K n)) (S : Unit K P → R)
    (hp : ∀ x : Unit K P, SConv K P (kSp K P) (fun n => sn K P F x.1 n) (S x)) :
    UConv K P (fun n (x : Unit K P) => sn K P F x.1 n) S := by
  have u := uconv_series K P F arch (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k + 1))) (two K) (hv K P F)
    (LibGeomCauchy.nn_two K P) (hv_nn K P F h10) (hv_two K P F h10)
    (fun x k => close_mono K P (cb_odd_le K P F h10 k) (sgn_close K P (et_x_bound K P F h10 x.2 (2 * k + 1)) k)) S
    (fun x e he => by
      obtain ⟨N, hN⟩ := hp x e he
      exact ⟨N, fun n hn => by
        have q : psum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k + 1))) x n = sn K P F x.1 n :=
          psum_fsum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k + 1))) x n
        show Close K P e (psum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k + 1))) x n) (S x)
        rw [q]; exact hN n hn⟩)
  intro e he
  obtain ⟨N, hN⟩ := u e he
  exact ⟨N, fun n hn x => by
    have t : Close K P e (psum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k + 1))) x n) (S x) := hN n hn x
    show Close K P e (sn K P F x.1 n) (S x)
    have q : psum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k + 1))) x n = sn K P F x.1 n :=
      psum_fsum K (fun k (x : Unit K P) => K.mul (sgn K k) (et K P F x.1 (2 * k + 1))) x n
    rw [q] at t; exact t⟩

end LibCsSnUnifUnit

#print axioms LibCsSnUnifUnit.psum_fsum
#print axioms LibCsSnUnifUnit.cs_unif_unit
#print axioms LibCsSnUnifUnit.sn_unif_unit

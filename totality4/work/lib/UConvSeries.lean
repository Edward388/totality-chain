/-
  lib/UConvSeries.lean — T46 shared library: a series with a global geometric majorant converges uniformly
  (Archimedean ordered field).
    uconv_series            |f_k(x)| ≤ D h^k for all x (2h = 1), partial sums → g pointwise ⇒ partial sums ⇉ g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MTest
import lib.UCauchyConv

namespace LibUConvSeries
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibUnifLim LibMTest LibUCauchyConv

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)
variable {α : Type}

include F in
/-- **Weierstrass M-test, uniform convergence form.** -/
theorem uconv_series (arch : ∀ x, ∃ n, le K P x (castN K n)) (f : Nat → α → R) (D h : R)
    (hD : P.nn D) (hh : P.nn h) (hh2 : K.mul h (two K) = K.one)
    (hb : ∀ x k, Close K P (K.mul D (LibGeomCauchy.pw K h k)) (f k x) K.zero) (g : α → R)
    (hp : ∀ x, SConv K P (kSp K P) (fun n => psum K f x n) (g x)) : UConv K P (fun n x => psum K f x n) g :=
  ucauchy_uconv K P F (fun n x => psum K f x n) g
    (m_test K P F arch (fun _ => True) f D h hD hh hh2 (fun x _ k => hb x k)) hp

end LibUConvSeries

#print axioms LibUConvSeries.uconv_series

/-
  lib/MTestCont.lean — T46 shared library: a series of continuous functions with a global geometric majorant
  has a continuous sum (Archimedean ordered field, 1 ≠ 0).
    psum_ed                 every f_k continuous ⇒ every partial sum Σ_{k<n} f_k continuous
    m_test_cont             |f_k(x)| ≤ D h^k for all x (2h = 1), f_k continuous, partial sums → g pointwise ⇒ g continuous
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MTest
import lib.UCauchyConv
import lib.ContAlg

namespace LibMTestCont
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibSConvPoly LibMTest LibUCauchyConv LibContAlg

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)
variable {α : Type} (S : ESp K P α)

include F in
theorem psum_ed (f : Nat → α → R) (hf : ∀ k, CtsED K P S (kSp K P) (f k)) :
    ∀ n, CtsED K P S (kSp K P) (fun x => psum K f x n)
  | 0 => ed_const K P S K.zero
  | n + 1 => ed_add K P F S _ _ (psum_ed f hf n) (hf n)

include F in
/-- **Weierstrass M-test, continuity form.** -/
theorem m_test_cont (arch : ∀ x, ∃ n, le K P x (castN K n)) (f : Nat → α → R) (D h : R)
    (hD : P.nn D) (hh : P.nn h) (hh2 : K.mul h (two K) = K.one)
    (hb : ∀ x k, Close K P (K.mul D (LibGeomCauchy.pw K h k)) (f k x) K.zero)
    (hf : ∀ k, CtsED K P S (kSp K P) (f k)) (g : α → R)
    (hp : ∀ x, SConv K P (kSp K P) (fun n => psum K f x n) (g x)) : CtsED K P S (kSp K P) g :=
  ucauchy_cont K P F S (fun n x => psum K f x n) g (psum_ed K P F S f hf)
    (m_test K P F arch (fun _ => True) f D h hD hh hh2 (fun x _ k => hb x k)) hp

end LibMTestCont

#print axioms LibMTestCont.psum_ed
#print axioms LibMTestCont.m_test_cont

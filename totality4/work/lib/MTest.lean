/-
  lib/MTest.lean — T46 shared library: the Weierstrass M-test with geometric majorants
  (Archimedean ordered field, 1 ≠ 0).
    psum f x n              Σ_{k<n} f_k(x)   (SConvPoly.fsum)
    m_test                  |f_k(x)| ≤ D h^k on Q (2h = 1) ⇒ the partial sums are uniformly Cauchy on Q:
                            one N for every x in Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpUnif
import lib.SConvPoly

namespace LibMTest
open DetChain LibRing LibCS LibGron LibCauchy LibSConvPoly

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

def psum {α : Type} (f : Nat → α → R) (x : α) (n : Nat) : R := fsum K (fun k => f k x) n

include F in
/-- **Weierstrass M-test** (geometric majorant). -/
theorem m_test {α : Type} (arch : ∀ x, ∃ n, le K P x (castN K n)) (Q : α → Prop) (f : Nat → α → R) (D h : R)
    (hD : P.nn D) (hh : P.nn h) (hh2 : K.mul h (two K) = K.one)
    (hf : ∀ x, Q x → ∀ k, Close K P (K.mul D (LibGeomCauchy.pw K h k)) (f k x) K.zero) :
    ∀ e, PosE K P e → ∃ N, ∀ x, Q x → ∀ a b, N ≤ a → N ≤ b → Close K P e (psum K f x a) (psum K f x b) :=
  LibExpUnif.geom_cauchy_unif K P F arch Q (fun x n => psum K f x n) D h hD hh hh2 (fun x hx i => by
    apply close_of_sub K P
    show Close K P _ (sub K (K.add (fsum K (fun k => f k x) i) (f i x)) (fsum K (fun k => f k x) i)) K.zero
    have q : sub K (K.add (fsum K (fun k => f k x) i) (f i x)) (fsum K (fun k => f k x) i) = f i x := by
      unfold sub; lib_ring
    rw [q]; exact hf x hx i)

end LibMTest

#print axioms LibMTest.m_test

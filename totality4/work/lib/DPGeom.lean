/-
  lib/DPGeom.lean — T46 shared library (G1352): Davenport–Pólya with geometric weights.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0; a, b positive log-concave, x, y > 0:
    geom_pos, geom_lc   k ↦ a_k x^k is positive log-concave
    dp_geom             c_n = Σ_j C(n,j) (b_j y^j)(a_(n−j) x^(n−j)) is log-concave
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DavenportPolya

namespace LibDPGeom
open DetChain LibRing LibNewton YMChain LibLCConv LibPascalLC LibLCBinomConv LibDavenportPolya

variable {R : Type} (K : CRing R) (O : ORing K)

theorem pw_pos (x : R) (hx : Pos K O x) : ∀ k, Pos K O (pw K x k)
  | 0 => ⟨LibLCHeat.zero_le_one K O, fun h => hx.2 (by
      have : K.mul K.one x = K.mul K.zero x := by rw [show (K.one : R) = pw K x 0 from rfl, h]
      exact (show x = K.mul K.one x by lib_ring).trans (this.trans (by lib_ring)))⟩
  | k + 1 => by
    have ih := pw_pos x hx k
    exact ⟨O.mul_nonneg _ _ ih.1 hx.1, fun h => hx.2 (O.pos_mul_eq_zero _ _ ih.1 ih.2 h)⟩

theorem geom_pos (a : Nat → R) (ha : ∀ k, Pos K O (a k)) (x : R) (hx : Pos K O x) (k : Nat) :
    Pos K O (K.mul (a k) (pw K x k)) :=
  ⟨O.mul_nonneg _ _ (ha k).1 (pw_pos K O x hx k).1, fun h => (pw_pos K O x hx k).2 (O.pos_mul_eq_zero _ _ (ha k).1 (ha k).2 h)⟩

theorem geom_lc (a : Nat → R) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1))))
    (x : R) (hx : Pos K O x) (k : Nat) :
    O.le (K.mul (K.mul (a k) (pw K x k)) (K.mul (a (k + 2)) (pw K x (k + 2))))
      (K.mul (K.mul (a (k + 1)) (pw K x (k + 1))) (K.mul (a (k + 1)) (pw K x (k + 1)))) := by
  show O.le (K.mul (K.mul (a k) (pw K x k)) (K.mul (a (k + 2)) (K.mul (K.mul (pw K x k) x) x)))
    (K.mul (K.mul (a (k + 1)) (K.mul (pw K x k) x)) (K.mul (a (k + 1)) (K.mul (pw K x k) x)))
  have l := O.mul_le_mul_right _ _ _ (hla k) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (pw_pos K O x hx k).1 hx.1)
    (O.mul_nonneg _ _ (pw_pos K O x hx k).1 hx.1))
  exact congr_le K O (by lib_ring) (by lib_ring) l

/-- **Davenport–Pólya, geometric weights.** -/
theorem dp_geom (h10 : K.one ≠ K.zero) (a b : Nat → R)
    (ha : ∀ k, Pos K O (a k)) (hla : ∀ k, O.le (K.mul (a k) (a (k + 2))) (K.mul (a (k + 1)) (a (k + 1))))
    (hb : ∀ k, Pos K O (b k)) (hlb : ∀ k, O.le (K.mul (b k) (b (k + 2))) (K.mul (b (k + 1)) (b (k + 1))))
    (x y : R) (hx : Pos K O x) (hy : Pos K O y) (n : Nat) :
    O.le (K.mul (bx K n (fun k => K.mul (a k) (pw K x k)) (fun k => K.mul (b k) (pw K y k)))
        (bx K (n + 2) (fun k => K.mul (a k) (pw K x k)) (fun k => K.mul (b k) (pw K y k))))
      (K.mul (bx K (n + 1) (fun k => K.mul (a k) (pw K x k)) (fun k => K.mul (b k) (pw K y k)))
        (bx K (n + 1) (fun k => K.mul (a k) (pw K x k)) (fun k => K.mul (b k) (pw K y k)))) :=
  davenport_polya K O h10 _ _ (geom_pos K O a ha x hx) (geom_lc K O a hla x hx)
    (geom_pos K O b hb y hy) (geom_lc K O b hlb y hy) n

end LibDPGeom

#print axioms LibDPGeom.pw_pos
#print axioms LibDPGeom.geom_lc
#print axioms LibDPGeom.dp_geom

#print axioms LibDPGeom.geom_pos

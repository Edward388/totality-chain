/-
  lib/Schur1.lean — T46 shared library (G1055): Schur's inequality (t = 1) in an ordered commutative ring.

    sub_nonneg_of_le   b ≤ a ⇒ 0 ≤ a − b
    schur_sorted       a ≥ b ≥ c ≥ 0 ⇒ 0 ≤ S(a,b,c),  S = (a−b)²(a+b−c) + c(a−c)(b−c)
    schur1             x, y, z ≥ 0 ⇒ 0 ≤ x(x−y)(x−z) + y(y−x)(y−z) + z(z−x)(z−y)
  (S is symmetric, so the six orderings from le_total reduce to schur_sorted.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PascalLC

namespace LibSchur1
open DetChain LibRing YMChain LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

def S (x y z : R) : R :=
  K.add (K.add (K.mul x (K.mul (sub K x y) (sub K x z))) (K.mul y (K.mul (sub K y x) (sub K y z))))
    (K.mul z (K.mul (sub K z x) (sub K z y)))

theorem sub_nonneg_of_le {a b : R} (h : O.le b a) : O.le K.zero (sub K a b) :=
  congr_le K O (show K.add b (K.neg b) = K.zero by lib_ring) (show K.add a (K.neg b) = sub K a b by rfl)
    (O.add_le_add _ _ _ _ h (O.le_refl (K.neg b)))

theorem nn_add' {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)

theorem schur_sorted (a b c : R) (hc : O.le K.zero c) (hbc : O.le c b) (hab : O.le b a) : O.le K.zero (S K a b c) := by
  have hb : O.le K.zero b := O.le_trans _ _ _ hc hbc
  have ha : O.le K.zero a := O.le_trans _ _ _ hb hab
  have d1 := sub_nonneg_of_le K O hab
  have d2 := sub_nonneg_of_le K O hbc
  have d3 := sub_nonneg_of_le K O (O.le_trans _ _ _ hbc hab)
  have e : S K a b c = K.add (K.mul (K.mul (sub K a b) (sub K a b)) (K.add a (sub K b c))) (K.mul c (K.mul (sub K a c) (sub K b c))) := by
    unfold S; lib_ring
  rw [e]
  exact nn_add' K O (O.mul_nonneg _ _ (O.mul_nonneg _ _ d1 d1) (nn_add' K O ha d2))
    (O.mul_nonneg _ _ hc (O.mul_nonneg _ _ d3 d2))

theorem S_perm1 (x y z : R) : S K x y z = S K y x z := by unfold S; lib_ring
theorem S_perm2 (x y z : R) : S K x y z = S K x z y := by unfold S; lib_ring
theorem S_perm3 (x y z : R) : S K x y z = S K z y x := by unfold S; lib_ring
theorem S_perm4 (x y z : R) : S K x y z = S K y z x := by unfold S; lib_ring
theorem S_perm5 (x y z : R) : S K x y z = S K z x y := by unfold S; lib_ring

/-- **Schur's inequality (t = 1).** -/
theorem schur1 (x y z : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) : O.le K.zero (S K x y z) := by
  cases O.le_total y x with
  | inl hyx =>
    cases O.le_total z y with
    | inl hzy => exact schur_sorted K O x y z hz hzy hyx
    | inr hyz =>
      cases O.le_total z x with
      | inl hzx => rw [S_perm2]; exact schur_sorted K O x z y hy hyz hzx
      | inr hxz => rw [S_perm5]; exact schur_sorted K O z x y hy hyx hxz
  | inr hxy =>
    cases O.le_total z x with
    | inl hzx => rw [S_perm1]; exact schur_sorted K O y x z hz hzx hxy
    | inr hxz =>
      cases O.le_total z y with
      | inl hzy => rw [S_perm4]; exact schur_sorted K O y z x hx hxz hzy
      | inr hyz => rw [S_perm3]; exact schur_sorted K O z y x hx hxy hyz

end LibSchur1

#print axioms LibSchur1.schur_sorted
#print axioms LibSchur1.schur1

#print axioms LibSchur1.sub_nonneg_of_le
#print axioms LibSchur1.nn_add'
#print axioms LibSchur1.S_perm1
#print axioms LibSchur1.S_perm2
#print axioms LibSchur1.S_perm3
#print axioms LibSchur1.S_perm4
#print axioms LibSchur1.S_perm5

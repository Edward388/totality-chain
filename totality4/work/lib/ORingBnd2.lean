/-
  lib/ORingBnd2.lean — T46 shared library: more two-sided bounds in an ordered commutative ring.
    bnd_pow      |a| ≤ α  ⇒  |a^n| ≤ α^n
    bnd_sub      |a| ≤ α, |b| ≤ β  ⇒  |a − b| ≤ α + β
    bnd_tri      |a| ≤ α, |b − a| ≤ β  ⇒  |b| ≤ α + β
    bnd_poly     |a_i| ≤ A_i, |x| ≤ X  ⇒  |Σ_(i<n) a_i x^i| ≤ Σ_(i<n) A_i X^i
    bnd_one, bnd_sgn   |±1| ≤ 1;  |(−1)^k a| ≤ α when |a| ≤ α
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingGeo

namespace LibORingBnd2
open DetChain YMChain LibORingBnd LibORingGeo LibRing

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem bnd_one (h01 : O.le K.zero K.one) : Bnd K O K.one K.one := ⟨O.le_trans _ _ _ (le_congr K O rfl (by lib_ring) (le_neg K O h01)) h01, O.le_refl _⟩

theorem bnd_pow {α a : R} (h : Bnd K O α a) (h01 : O.le K.zero K.one) : ∀ n, Bnd K O (LibRing.pw K α n) (LibRing.pw K a n)
  | 0 => bnd_one K O h01
  | n + 1 => bnd_mul K O (bnd_pow h h01 n) h

theorem bnd_sub {α β a b : R} (ha : Bnd K O α a) (hb : Bnd K O β b) : Bnd K O (K.add α β) (K.add a (K.neg b)) :=
  bnd_add K O ha (bnd_neg K O hb)

theorem bnd_tri {α β a b : R} (ha : Bnd K O α a) (hab : Bnd K O β (K.add b (K.neg a))) : Bnd K O (K.add α β) b := by
  have h := bnd_add K O ha hab
  have e : K.add a (K.add b (K.neg a)) = b := by lib_ring
  rw [e] at h; exact h

/-- **Bounding a polynomial value.** -/
theorem bnd_poly (A a : Nat → R) (X x : R) (hA : ∀ i, Bnd K O (A i) (a i)) (hx : Bnd K O X x) (h01 : O.le K.zero K.one) :
    ∀ n, Bnd K O (sN K (fun i => K.mul (A i) (LibRing.pw K X i)) n) (sN K (fun i => K.mul (a i) (LibRing.pw K x i)) n) :=
  bnd_sN K O _ _ (fun i => bnd_mul K O (hA i) (bnd_pow K O hx h01 i)) (O.le_refl K.zero)

theorem bnd_sgn {α a : R} (h : Bnd K O α a) : ∀ k, Bnd K O α (K.mul (LibRing.pw K (K.neg K.one) k) a)
  | 0 => by
    have e : K.mul (LibRing.pw K (K.neg K.one) 0) a = a := by show K.mul K.one a = a; lib_ring
    rw [e]; exact h
  | k + 1 => by
    have e : K.mul (LibRing.pw K (K.neg K.one) (k + 1)) a = K.neg (K.mul (LibRing.pw K (K.neg K.one) k) a) := by
      show K.mul (K.mul (LibRing.pw K (K.neg K.one) k) (K.neg K.one)) a = _; lib_ring
    rw [e]; exact bnd_neg K O (bnd_sgn h k)
end

end LibORingBnd2

#print axioms LibORingBnd2.bnd_one
#print axioms LibORingBnd2.bnd_pow
#print axioms LibORingBnd2.bnd_sub
#print axioms LibORingBnd2.bnd_tri
#print axioms LibORingBnd2.bnd_poly
#print axioms LibORingBnd2.bnd_sgn

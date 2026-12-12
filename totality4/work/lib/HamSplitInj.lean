/-
  lib/HamSplitInj.lean — T46 shared library: the map φ : H → M_2 of lib/HamSplit is injective, and H(F_p) has
  zero divisors (no zero divisors in R, 2 ≠ 0, x² + y² = −1 as in lib/SumTwoSqFp):
    two_cancel     2 t = 0 ⇒ t = 0
    phi_zero       φ(u) = 0 ⇒ u = 0
    phi_inj        φ(u) = φ(v) ⇒ u = v
    hconj, hmul_conj    ū = a − b i − c j − d k and u ū = (a² + b² + c² + d²) · 1
    ham_zero_div   u = 1 + x j + y k ≠ 0, ū ≠ 0, u ū = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HamSplit

namespace LibHamSplitInj
open DetChain LibRing LibHamSplit

variable {R : Type} (K : CRing R)

theorem two_cancel (hK : NoZD K) (h2 : K.add K.one K.one ≠ K.zero) (t : R) (h : K.mul (K.add K.one K.one) t = K.zero) :
    t = K.zero := by
  cases hK _ _ h with
  | inl h' => exact absurd h' h2
  | inr h' => exact h'

theorem phi_zero (hK : NoZD K) (h2 : K.add K.one K.one ≠ K.zero) (x y : R)
    (h : K.add (K.mul x x) (K.mul y y) = K.neg K.one) :
    ∀ u : Q4 R, phi K x y u = ⟨K.zero, K.zero, K.zero, K.zero⟩ → u = ⟨K.zero, K.zero, K.zero, K.zero⟩
  | ⟨a, b, c, d⟩, hu => by
    have e00 : K.add a (K.add (K.mul c x) (K.mul d y)) = K.zero := congrArg M2.m00 hu
    have e01 : K.add b (K.add (K.mul c y) (K.neg (K.mul d x))) = K.zero := congrArg M2.m01 hu
    have e10 : K.add (K.neg b) (K.add (K.mul c y) (K.neg (K.mul d x))) = K.zero := congrArg M2.m10 hu
    have e11 : K.add a (K.neg (K.add (K.mul c x) (K.mul d y))) = K.zero := congrArg M2.m11 hu
    have ha : a = K.zero := two_cancel K hK h2 a (by
      calc K.mul (K.add K.one K.one) a = K.add (K.add a (K.add (K.mul c x) (K.mul d y))) (K.add a (K.neg (K.add (K.mul c x) (K.mul d y)))) := by lib_ring
        _ = K.zero := by rw [e00, e11]; lib_ring)
    have hb : b = K.zero := two_cancel K hK h2 b (by
      calc K.mul (K.add K.one K.one) b = K.add (K.add b (K.add (K.mul c y) (K.neg (K.mul d x)))) (K.neg (K.add (K.neg b) (K.add (K.mul c y) (K.neg (K.mul d x))))) := by lib_ring
        _ = K.zero := by rw [e01, e10]; lib_ring)
    have hu1 : K.add (K.mul c x) (K.mul d y) = K.zero := two_cancel K hK h2 _ (by
      calc K.mul (K.add K.one K.one) (K.add (K.mul c x) (K.mul d y)) = K.add (K.add a (K.add (K.mul c x) (K.mul d y))) (K.neg (K.add a (K.neg (K.add (K.mul c x) (K.mul d y))))) := by lib_ring
        _ = K.zero := by rw [e00, e11]; lib_ring)
    have hw : K.add (K.mul c y) (K.neg (K.mul d x)) = K.zero := two_cancel K hK h2 _ (by
      calc K.mul (K.add K.one K.one) (K.add (K.mul c y) (K.neg (K.mul d x))) = K.add (K.add b (K.add (K.mul c y) (K.neg (K.mul d x)))) (K.add (K.neg b) (K.add (K.mul c y) (K.neg (K.mul d x)))) := by lib_ring
        _ = K.zero := by rw [e01, e10]; lib_ring)
    have hc : c = K.zero :=
      calc c = K.neg (K.mul c (K.neg K.one)) := by lib_ring
        _ = K.neg (K.mul c (K.add (K.mul x x) (K.mul y y))) := by rw [h]
        _ = K.neg (K.add (K.mul x (K.add (K.mul c x) (K.mul d y))) (K.mul y (K.add (K.mul c y) (K.neg (K.mul d x))))) := by lib_ring
        _ = K.zero := by rw [hu1, hw]; lib_ring
    have hd : d = K.zero :=
      calc d = K.neg (K.mul d (K.neg K.one)) := by lib_ring
        _ = K.neg (K.mul d (K.add (K.mul x x) (K.mul y y))) := by rw [h]
        _ = K.neg (K.add (K.mul y (K.add (K.mul c x) (K.mul d y))) (K.neg (K.mul x (K.add (K.mul c y) (K.neg (K.mul d x)))))) := by lib_ring
        _ = K.zero := by rw [hu1, hw]; lib_ring
    rw [ha, hb, hc, hd]

def qsub (u v : Q4 R) : Q4 R := ⟨K.add u.a (K.neg v.a), K.add u.b (K.neg v.b), K.add u.c (K.neg v.c), K.add u.d (K.neg v.d)⟩

theorem phi_sub (x y : R) : ∀ u v : Q4 R, phi K x y (qsub K u v) =
    ⟨K.add (phi K x y u).m00 (K.neg (phi K x y v).m00), K.add (phi K x y u).m01 (K.neg (phi K x y v).m01),
     K.add (phi K x y u).m10 (K.neg (phi K x y v).m10), K.add (phi K x y u).m11 (K.neg (phi K x y v).m11)⟩
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    apply m2_ext
    · show K.add (K.add a1 (K.neg a2)) (K.add (K.mul (K.add c1 (K.neg c2)) x) (K.mul (K.add d1 (K.neg d2)) y))
        = K.add (K.add a1 (K.add (K.mul c1 x) (K.mul d1 y))) (K.neg (K.add a2 (K.add (K.mul c2 x) (K.mul d2 y)))); lib_ring
    · show K.add (K.add b1 (K.neg b2)) (K.add (K.mul (K.add c1 (K.neg c2)) y) (K.neg (K.mul (K.add d1 (K.neg d2)) x)))
        = K.add (K.add b1 (K.add (K.mul c1 y) (K.neg (K.mul d1 x)))) (K.neg (K.add b2 (K.add (K.mul c2 y) (K.neg (K.mul d2 x))))); lib_ring
    · show K.add (K.neg (K.add b1 (K.neg b2))) (K.add (K.mul (K.add c1 (K.neg c2)) y) (K.neg (K.mul (K.add d1 (K.neg d2)) x)))
        = K.add (K.add (K.neg b1) (K.add (K.mul c1 y) (K.neg (K.mul d1 x)))) (K.neg (K.add (K.neg b2) (K.add (K.mul c2 y) (K.neg (K.mul d2 x))))); lib_ring
    · show K.add (K.add a1 (K.neg a2)) (K.neg (K.add (K.mul (K.add c1 (K.neg c2)) x) (K.mul (K.add d1 (K.neg d2)) y)))
        = K.add (K.add a1 (K.neg (K.add (K.mul c1 x) (K.mul d1 y)))) (K.neg (K.add a2 (K.neg (K.add (K.mul c2 x) (K.mul d2 y))))); lib_ring

theorem sub_zero_eq (s t : R) (h : K.add s (K.neg t) = K.zero) : s = t :=
  calc s = K.add (K.add s (K.neg t)) t := by lib_ring
    _ = t := by rw [h]; lib_ring

/-- **φ is injective.** -/
theorem phi_inj (hK : NoZD K) (h2 : K.add K.one K.one ≠ K.zero) (x y : R)
    (h : K.add (K.mul x x) (K.mul y y) = K.neg K.one) (u v : Q4 R) (he : phi K x y u = phi K x y v) : u = v := by
  have hz := phi_zero K hK h2 x y h (qsub K u v) (by
    rw [phi_sub, he]; apply m2_ext <;> (show K.add _ (K.neg _) = K.zero; lib_ring))
  exact q4_ext (sub_zero_eq K _ _ (congrArg Q4.a hz)) (sub_zero_eq K _ _ (congrArg Q4.b hz))
    (sub_zero_eq K _ _ (congrArg Q4.c hz)) (sub_zero_eq K _ _ (congrArg Q4.d hz))

def hconj (u : Q4 R) : Q4 R := ⟨u.a, K.neg u.b, K.neg u.c, K.neg u.d⟩

theorem hmul_conj : ∀ u : Q4 R, hmul K u (hconj K u) =
    ⟨K.add (K.add (K.mul u.a u.a) (K.mul u.b u.b)) (K.add (K.mul u.c u.c) (K.mul u.d u.d)), K.zero, K.zero, K.zero⟩
  | ⟨a, b, c, d⟩ => by
    apply q4_ext
    · show K.add (K.add (K.mul a a) (K.neg (K.mul b (K.neg b)))) (K.add (K.mul (K.neg K.one) (K.mul c (K.neg c))) (K.mul (K.neg K.one) (K.mul d (K.neg d))))
        = K.add (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)); lib_ring
    · show K.add (K.add (K.mul a (K.neg b)) (K.mul b a)) (K.add (K.neg (K.mul (K.neg K.one) (K.mul c (K.neg d)))) (K.mul (K.neg K.one) (K.mul d (K.neg c)))) = K.zero; lib_ring
    · show K.add (K.add (K.mul a (K.neg c)) (K.mul c a)) (K.add (K.neg (K.mul b (K.neg d))) (K.mul d (K.neg b))) = K.zero; lib_ring
    · show K.add (K.add (K.mul a (K.neg d)) (K.mul d a)) (K.add (K.mul b (K.neg c)) (K.neg (K.mul c (K.neg b)))) = K.zero; lib_ring

/-- **H(F_p) has zero divisors**: u = 1 + x j + y k with x² + y² = −1. -/
theorem ham_zero_div (h10 : K.one ≠ K.zero) (x y : R) (h : K.add (K.mul x x) (K.mul y y) = K.neg K.one) :
    let u : Q4 R := ⟨K.one, K.zero, x, y⟩
    u ≠ ⟨K.zero, K.zero, K.zero, K.zero⟩ ∧ hconj K u ≠ ⟨K.zero, K.zero, K.zero, K.zero⟩ ∧
    hmul K u (hconj K u) = ⟨K.zero, K.zero, K.zero, K.zero⟩ := by
  refine ⟨fun e => h10 (congrArg Q4.a e), fun e => h10 (congrArg Q4.a e), ?_⟩
  rw [hmul_conj]
  apply q4_ext
  · show K.add (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) (K.add (K.mul x x) (K.mul y y)) = K.zero
    rw [h]; lib_ring
  · rfl
  · rfl
  · rfl

end LibHamSplitInj

#print axioms LibHamSplitInj.two_cancel
#print axioms LibHamSplitInj.phi_zero
#print axioms LibHamSplitInj.phi_sub
#print axioms LibHamSplitInj.sub_zero_eq
#print axioms LibHamSplitInj.phi_inj
#print axioms LibHamSplitInj.hmul_conj
#print axioms LibHamSplitInj.ham_zero_div

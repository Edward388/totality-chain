/-
  bsd/TransCls.lean — T39 (goal G289e-6b): square classes along a chord, over a field given as an integral domain
  with an inverse on nonzero elements.
    third_cls     a = c_a·s_a², b = c_b·s_b², a·b ≠ 0, a·b·c = w²  ⇒  c = (c_a·c_b)·t²,  t = w·(c_a c_b s_a s_b)⁻¹
    t_ne_zero     … and t ≠ 0 when c ≠ 0
  With ChordClass.chord_sq ((x₁ − e)(x₂ − e)(x₃ − e) = (λe + ν)²) this moves the descent class of P₁ by that of P₂.
  Lean 4 core plus lib/RingTac.
-/
import lib.RingTac

namespace TransCls
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem ne_of_mul_ne (a b : R) (h : K.mul a b ≠ K.zero) : a ≠ K.zero := fun h0 => h (by rw [h0]; lib_ring)

/-- **The third class.** -/
theorem third_cls (inv : R → R) (hinv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)
    (a b c ca cb sa sb w : R) (ha : a = K.mul ca (K.mul sa sa)) (hb : b = K.mul cb (K.mul sb sb))
    (hab : K.mul a b ≠ K.zero) (hc : K.mul (K.mul a b) c = K.mul w w) :
    c = K.mul (K.mul ca cb)
      (K.mul (K.mul w (inv (K.mul (K.mul ca cb) (K.mul sa sb)))) (K.mul w (inv (K.mul (K.mul ca cb) (K.mul sa sb))))) := by
  have hD : K.mul (K.mul ca cb) (K.mul sa sb) ≠ K.zero := by
    have e : K.mul a b = K.mul (K.mul (K.mul ca cb) (K.mul sa sb)) (K.mul sa sb) := by rw [ha, hb]; lib_ring
    rw [e] at hab
    exact ne_of_mul_ne K _ _ hab
  have hDi := hinv _ hD
  have e1 : K.mul (K.mul ca cb)
      (K.mul (K.mul w (inv (K.mul (K.mul ca cb) (K.mul sa sb)))) (K.mul w (inv (K.mul (K.mul ca cb) (K.mul sa sb)))))
      = K.mul (K.mul (K.mul ca cb) (K.mul (inv (K.mul (K.mul ca cb) (K.mul sa sb))) (inv (K.mul (K.mul ca cb) (K.mul sa sb)))))
          (K.mul w w) := by lib_ring
  rw [e1, ← hc, ha, hb]
  have e2 : K.mul (K.mul (K.mul ca cb) (K.mul (inv (K.mul (K.mul ca cb) (K.mul sa sb))) (inv (K.mul (K.mul ca cb) (K.mul sa sb)))))
        (K.mul (K.mul (K.mul ca (K.mul sa sa)) (K.mul cb (K.mul sb sb))) c)
      = K.mul (K.mul (K.mul (K.mul (K.mul ca cb) (K.mul sa sb)) (inv (K.mul (K.mul ca cb) (K.mul sa sb))))
          (K.mul (K.mul (K.mul ca cb) (K.mul sa sb)) (inv (K.mul (K.mul ca cb) (K.mul sa sb))))) c := by lib_ring
  rw [e2, hDi]; lib_ring

theorem t_ne_zero (c ca cb t : R) (hc : c ≠ K.zero) (e : c = K.mul (K.mul ca cb) (K.mul t t)) : t ≠ K.zero :=
  fun h0 => hc (by rw [e, h0]; lib_ring)

end TransCls

#print axioms TransCls.ne_of_mul_ne
#print axioms TransCls.third_cls
#print axioms TransCls.t_ne_zero

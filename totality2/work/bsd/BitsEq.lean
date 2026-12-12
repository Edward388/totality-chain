/-
  bsd/BitsEq.lean — T39 (goal G289e-6f): two classes that agree modulo squares have the same bits.
    xor_false     xor x y = false ⇒ x = y
    bits_eq       cls β · P² = cls β′ · Q², P ≠ 0  ⇒  β = β′
  (cls β · cls β′ = (cls β′·Q/P)² is an integer square (bsd/SqNat); cls β · cls β′ = cls(β ⊕ β′)·cls(β ∧ β′)²
  (bsd/SqClass) so cls(β ⊕ β′) is a square, and only the trivial class is (bsd/SqUnique).)
  Lean 4 core plus bsd/SqClass, bsd/SqNat, bsd/SqUnique.
-/
import bsd.SqClass
import bsd.SqNat
import bsd.SqUnique

namespace BitsEq
open LibInt SqClass

theorem xor_false : ∀ x y : Bool, xor x y = false → x = y
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

/-- **Equal classes have equal bits.** -/
theorem bits_eq (s a b c d s' a' b' c' d' : Bool) (P Q : Int) (hP : P ≠ 0)
    (h : cls s a b c d * (P * P) = cls s' a' b' c' d' * (Q * Q)) :
    s = s' ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 : (cls s a b c d * cls s' a' b' c' d') * (P * P)
      = (cls s' a' b' c' d' * Q) * (cls s' a' b' c' d' * Q) := by
    calc (cls s a b c d * cls s' a' b' c' d') * (P * P) = cls s' a' b' c' d' * (cls s a b c d * (P * P)) := by lib_int
      _ = cls s' a' b' c' d' * (cls s' a' b' c' d' * (Q * Q)) := by rw [h]
      _ = _ := by lib_int
  obtain ⟨m, hm⟩ := SqNat.int_sq_of_mul_sq _ _ _ hP h1
  rw [cls_mul] at hm
  obtain ⟨m', hm'⟩ := SqNat.int_sq_of_mul_sq _ m _ (cls_ne_zero _ _ _ _ _)
    (show cls (xor s s') (xor a a') (xor b b') (xor c c') (xor d d')
        * (cls (s && s') (a && a') (b && b') (c && c') (d && d') * cls (s && s') (a && a') (b && b') (c && c') (d && d'))
        = m * m from hm)
  obtain ⟨e1, e2, e3, e4, e5⟩ := SqUnique.cls_sq _ _ _ _ _ m' hm'
  exact ⟨xor_false _ _ e1, xor_false _ _ e2, xor_false _ _ e3, xor_false _ _ e4, xor_false _ _ e5⟩

end BitsEq

#print axioms BitsEq.xor_false
#print axioms BitsEq.bits_eq

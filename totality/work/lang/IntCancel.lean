/-
  lang/IntCancel — T49 (O3') (iii): **cancellation of a nonzero integer** (LibInt.int_noZD), and the
  coefficient form "c·w ≡ const ⇒ w constant" used to divide u ū ≡ 1 (mod N) by p^(2(ℓ−2)).
    int_cancel   c ≠ 0, c x = c y ⇒ x = y
    const_div    c ≠ 0, c·w(b) = s for every b ⇒ w(b) = w(b0) for every b
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace IntCancel

theorem int_cancel (c x y : Int) (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  have h0 : LibInt.intR.mul c (x - y) = LibInt.intR.zero := by
    show c * (x - y) = 0
    calc c * (x - y) = c * x - c * y := by lib_int
      _ = c * y - c * y := by rw [h]
      _ = 0 := by lib_int
  cases LibInt.int_noZD _ _ h0 with
  | inl hz => exact absurd hz hc
  | inr hd =>
    have hd' : x - y = 0 := hd
    calc x = (x - y) + y := by lib_int
      _ = 0 + y := by rw [hd']
      _ = y := by lib_int

theorem const_div {A : Type} (w : A → Int) (c s : Int) (hc : c ≠ 0) (h : ∀ b, c * w b = s) (b b0 : A) :
    w b = w b0 :=
  int_cancel c _ _ hc ((h b).trans (h b0).symm)

end IntCancel

#print axioms IntCancel.int_cancel
#print axioms IntCancel.const_div

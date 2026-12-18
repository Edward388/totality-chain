/-
  lib/ORingBnd.lean — T46 shared library: two-sided bounds −α ≤ a ≤ α in an ordered commutative ring
  (YMChain.ORing), the common form of the Bd / Bnd / bnd_* helpers written separately in several trees.
    le_neg        a ≤ b  ⇒  −b ≤ −a
    Bnd           Bnd α a  :=  −α ≤ a ∧ a ≤ α
    bnd_zero, bnd_neg, bnd_add, bnd_mono, bnd_nonneg, bnd_scale, bnd_mul, bnd_sum
  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain
import lib.RingTac

namespace LibORingBnd
open DetChain YMChain

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem le_congr {a b a' b' : R} (ha : a = a') (hb : b = b') (h : O.le a b) : O.le a' b' := by
  rw [← ha, ← hb]; exact h

theorem le_neg {a b : R} (h : O.le a b) : O.le (K.neg b) (K.neg a) :=
  le_congr K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ h (O.le_refl (K.add (K.neg a) (K.neg b))))

def Bnd (α a : R) : Prop := And (O.le (K.neg α) a) (O.le a α)

theorem bnd_zero {α : R} (h : O.le K.zero α) : Bnd K O α K.zero :=
  ⟨le_congr K O rfl (by lib_ring) (le_neg K O h), h⟩

theorem bnd_neg {α a : R} (h : Bnd K O α a) : Bnd K O α (K.neg a) :=
  ⟨le_neg K O h.2, le_congr K O rfl (by lib_ring) (le_neg K O h.1)⟩

theorem bnd_add {α β a b : R} (ha : Bnd K O α a) (hb : Bnd K O β b) : Bnd K O (K.add α β) (K.add a b) :=
  ⟨le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ ha.1 hb.1), O.add_le_add _ _ _ _ ha.2 hb.2⟩

theorem bnd_mono {α β a : R} (hab : O.le α β) (h : Bnd K O α a) : Bnd K O β a :=
  ⟨O.le_trans _ _ _ (le_neg K O hab) h.1, O.le_trans _ _ _ h.2 hab⟩

theorem bnd_nonneg {α a : R} (h : Bnd K O α a) : O.le K.zero α := by
  have h2 : O.le K.zero (K.add α α) :=
    le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (O.le_trans _ _ _ h.1 h.2) (O.le_refl α))
  cases O.le_total K.zero α with
  | inl h0 => exact h0
  | inr h0 =>
    have h3 : O.le (K.add α α) α := le_congr K O rfl (by lib_ring) (O.add_le_add _ _ _ _ (O.le_refl α) h0)
    exact O.le_trans _ _ _ h2 h3

theorem bnd_scale {c α a : R} (hc : O.le K.zero c) (h : Bnd K O α a) : Bnd K O (K.mul c α) (K.mul c a) :=
  ⟨le_congr K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ h.1 hc),
   le_congr K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ h.2 hc)⟩

theorem bnd_mul_pos {α β a b : R} (ha0 : O.le K.zero a) (ha : Bnd K O α a) (hb : Bnd K O β b) :
    Bnd K O (K.mul α β) (K.mul a b) := by
  have hβ := bnd_nonneg K O hb
  have u1 : O.le (K.mul a b) (K.mul a β) := le_congr K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ hb.2 ha0)
  have u2 : O.le (K.mul a β) (K.mul α β) := O.mul_le_mul_right _ _ _ ha.2 hβ
  have l1 : O.le (K.neg (K.mul a β)) (K.mul a b) :=
    le_congr K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ hb.1 ha0)
  exact ⟨O.le_trans _ _ _ (le_neg K O u2) l1, O.le_trans _ _ _ u1 u2⟩

/-- **Two-sided bounds multiply.** -/
theorem bnd_mul {α β a b : R} (ha : Bnd K O α a) (hb : Bnd K O β b) : Bnd K O (K.mul α β) (K.mul a b) := by
  cases O.le_total K.zero a with
  | inl h0 => exact bnd_mul_pos K O h0 ha hb
  | inr h0 =>
    have hn : O.le K.zero (K.neg a) := le_congr K O (by lib_ring) rfl (le_neg K O h0)
    have h := bnd_mul_pos K O hn (bnd_neg K O ha) (bnd_neg K O hb)
    exact ⟨le_congr K O rfl (by lib_ring) h.1, le_congr K O (by lib_ring) rfl h.2⟩

/-- **Two-sided bounds add up over a list.** -/
theorem bnd_sum {A : Type} (c f : A → R) (h : ∀ x, Bnd K O (c x) (f x)) :
    ∀ l : List A, Bnd K O (sumK K c l) (sumK K f l)
  | [] => bnd_zero K O (O.le_refl K.zero)
  | x :: l => bnd_add K O (h x) (bnd_sum c f h l)
end

end LibORingBnd

#print axioms LibORingBnd.le_congr
#print axioms LibORingBnd.le_neg
#print axioms LibORingBnd.bnd_zero
#print axioms LibORingBnd.bnd_neg
#print axioms LibORingBnd.bnd_add
#print axioms LibORingBnd.bnd_mono
#print axioms LibORingBnd.bnd_nonneg
#print axioms LibORingBnd.bnd_scale
#print axioms LibORingBnd.bnd_mul_pos
#print axioms LibORingBnd.bnd_mul
#print axioms LibORingBnd.bnd_sum

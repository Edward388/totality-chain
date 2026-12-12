/-
  lang/ZPDeg — coefficients of sums and products of integer polynomials, and the top coefficient of a product
  (tool P1a toward ℚ(ζ_m) as a number field in lang/NumField).
    cf_nil, cf_addZ, cf_scZ        cf [] i = 0, cf (p + q) i = cf p i + cf q i, cf (c p) i = c cf p i
    VanAbove p a                   cf p i = 0 for every i > a (written i + (a + 1))
    mul_zero_left                  p = 0 coefficientwise ⇒ p q = 0 coefficientwise
    top_mul                        VanAbove g a, VanAbove h b ⇒ VanAbove (g h) (b + a) and
                                   cf (g h) (b + a) = cf g a · cf h b
  Lean 4 core plus lang/NumField, lib/Semi (lib_nat), lib/IntRing (lib_int); proofs by hand, no axioms.
-/
import lang.NumField
import lib.Semi
import lib.IntRing

namespace ZPDeg

open NumField

theorem cf_nil : ∀ i, cf [] i = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem cf_addZ : ∀ (p q : ZP) (i : Nat), cf (addZ p q) i = cf p i + cf q i
  | [], q, i => by
    show cf q i = cf [] i + cf q i
    rw [cf_nil]; lib_int
  | _ :: _, [], i => by
    show cf (_ :: _) i = cf (_ :: _) i + cf [] i
    rw [cf_nil]; lib_int
  | _ :: _, _ :: _, 0 => rfl
  | _ :: p, _ :: q, i + 1 => cf_addZ p q i

theorem cf_scZ (c : Int) : ∀ (p : ZP) (i : Nat), cf (scZ c p) i = c * cf p i
  | [], i => by
    show cf [] i = c * cf [] i
    rw [cf_nil]; lib_int
  | _ :: _, 0 => rfl
  | _ :: p, i + 1 => cf_scZ c p i

/-- cf p i = 0 for every i > a. -/
def VanAbove (p : ZP) (a : Nat) : Prop := ∀ i, cf p (i + (a + 1)) = 0

/-- the coefficient of a product with a constant head. -/
theorem cf_mul_cons (c : Int) (p h : ZP) (k : Nat) :
    cf (mulZ (c :: p) h) k = c * cf h k + cf (0 :: mulZ p h) k := by
  show cf (addZ (scZ c h) (0 :: mulZ p h)) k = _
  rw [cf_addZ, cf_scZ]

theorem mul_zero_left (h : ZP) : ∀ p : ZP, (∀ i, cf p i = 0) → ∀ k, cf (mulZ p h) k = 0
  | [], _, k => cf_nil k
  | c :: p, hp, k => by
    rw [cf_mul_cons]
    have hc : c = 0 := hp 0
    have hz : cf (0 :: mulZ p h) k = 0 := by
      cases k with
      | zero => rfl
      | succ k' => exact mul_zero_left h p (fun i => hp (i + 1)) k'
    rw [hc, hz]; lib_int

theorem idx1 (i b a : Nat) : i + (b + (a + 1) + 1) = (i + a + 1) + (b + 1) := by lib_nat
theorem idx2 (a b : Nat) : b + a + 1 = a + (b + 1) := by lib_nat

/-- **the top coefficient of a product**. -/
theorem top_mul (h : ZP) (b : Nat) (hh : VanAbove h b) : ∀ (g : ZP) (a : Nat), VanAbove g a →
    VanAbove (mulZ g h) (b + a) ∧ cf (mulZ g h) (b + a) = cf g a * cf h b
  | [], a, _ => ⟨fun i => cf_nil _, by rw [show mulZ [] h = [] from rfl, cf_nil, cf_nil]; lib_int⟩
  | c :: p, 0, hg => by
    have hp : ∀ i, cf p i = 0 := fun i => hg i
    have hm := mul_zero_left h p hp
    refine ⟨fun i => ?_, ?_⟩
    · show cf (mulZ (c :: p) h) (i + (b + 1)) = 0
      rw [cf_mul_cons, hh i]
      show c * 0 + cf (mulZ p h) (i + b) = 0
      rw [hm]; lib_int
    · show cf (mulZ (c :: p) h) b = c * cf h b
      rw [cf_mul_cons]
      have hz : cf (0 :: mulZ p h) b = 0 := by
        cases b with
        | zero => rfl
        | succ b' => exact hm b'
      rw [hz]; lib_int
  | c :: p, a + 1, hg => by
    have ih := top_mul h b hh p a (fun i => hg i)
    refine ⟨fun i => ?_, ?_⟩
    · show cf (mulZ (c :: p) h) (i + (b + (a + 1) + 1)) = 0
      rw [cf_mul_cons]
      show c * cf h (i + (b + (a + 1) + 1)) + cf (mulZ p h) (i + (b + a + 1)) = 0
      rw [ih.1 i, idx1, hh (i + a + 1)]; lib_int
    · show cf (mulZ (c :: p) h) (b + a + 1) = cf p a * cf h b
      rw [cf_mul_cons]
      show c * cf h (b + a + 1) + cf (mulZ p h) (b + a) = cf p a * cf h b
      rw [ih.2, idx2, hh a]; lib_int

end ZPDeg

#print axioms ZPDeg.cf_nil
#print axioms ZPDeg.cf_addZ
#print axioms ZPDeg.cf_scZ
#print axioms ZPDeg.VanAbove
#print axioms ZPDeg.cf_mul_cons
#print axioms ZPDeg.mul_zero_left
#print axioms ZPDeg.idx1
#print axioms ZPDeg.idx2
#print axioms ZPDeg.top_mul

/-
  lib/SL2ZInv.lean — T46 shared library: using SL_2(ℤ) = ⟨S, T⟩ (lib/SL2Z) for invariance statements:
    gen_det          Gen M ⇒ det M = 1
    inv_left         a left action (act (P Q) = act P ∘ act Q, act I = id) fixing x under S and T fixes x under
                     every M with det M = 1
    inv_right        the same for a right action (slash form: x|(P Q) = (x|P)|Q)
    gen_adj          Gen M ⇒ Gen (adj M)
    first_col        x a + y c = 1 ⇒ [[a, −y], [c, x]] ∈ Gen (every coprime pair is a first column)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SL2Z

namespace LibSL2ZInv
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z

theorem gen_det : ∀ {M : M2 Int}, Gen M → LibHamSplit.det2 Z M = Z.one
  | _, Gen.one => by simp only [LibHamSplit.det2, id2]; lib_ring
  | _, Gen.s => by simp only [LibHamSplit.det2, sS]; lib_ring
  | _, Gen.t => det_e12 Z Z.one
  | _, Gen.ti => det_e12 Z (Z.neg Z.one)
  | _, Gen.mul hP hQ => by rw [det_mul, gen_det hP, gen_det hQ]; lib_ring

theorem ti_t : mmul Z (e12 Z (Z.neg Z.one)) (e12 Z Z.one) = id2 Z := by
  rw [e12_add]; apply m2_ext <;> (dsimp only [e12, id2]; try lib_ring)

section left
variable {X : Type} (act : M2 Int → X → X) (hmul : ∀ P Q x, act (mmul Z P Q) x = act P (act Q x))
  (hone : ∀ x, act (id2 Z) x = x)

include hmul hone in
theorem gen_fix_left (x : X) (hS : act sS x = x) (hT : act (e12 Z Z.one) x = x) :
    ∀ {M : M2 Int}, Gen M → act M x = x
  | _, Gen.one => hone x
  | _, Gen.s => hS
  | _, Gen.t => hT
  | _, Gen.ti => by
    calc act (e12 Z (Z.neg Z.one)) x = act (e12 Z (Z.neg Z.one)) (act (e12 Z Z.one) x) := by rw [hT]
      _ = act (id2 Z) x := by rw [← hmul, ti_t]
      _ = x := hone x
  | _, Gen.mul hP hQ => by rw [hmul, gen_fix_left x hS hT hQ, gen_fix_left x hS hT hP]

include hmul hone in
/-- **Invariance under S and T gives invariance under SL_2(ℤ)** (left action). -/
theorem inv_left (x : X) (hS : act sS x = x) (hT : act (e12 Z Z.one) x = x) (M : M2 Int)
    (hdet : LibHamSplit.det2 Z M = Z.one) : act M x = x :=
  gen_fix_left act hmul hone x hS hT (sl2z_gen M hdet)
end left

section right
variable {X : Type} (sl : X → M2 Int → X) (hmul : ∀ P Q x, sl x (mmul Z P Q) = sl (sl x P) Q)
  (hone : ∀ x, sl x (id2 Z) = x)

include hmul hone in
theorem gen_fix_right (x : X) (hS : sl x sS = x) (hT : sl x (e12 Z Z.one) = x) :
    ∀ {M : M2 Int}, Gen M → sl x M = x
  | _, Gen.one => hone x
  | _, Gen.s => hS
  | _, Gen.t => hT
  | _, Gen.ti => by
    calc sl x (e12 Z (Z.neg Z.one)) = sl (sl x (e12 Z Z.one)) (e12 Z (Z.neg Z.one)) := by rw [hT]
      _ = sl x (mmul Z (e12 Z Z.one) (e12 Z (Z.neg Z.one))) := by rw [hmul]
      _ = sl x (id2 Z) := by rw [e12_add]; congr 1
      _ = x := hone x
  | _, Gen.mul hP hQ => by rw [hmul, gen_fix_right x hS hT hP, gen_fix_right x hS hT hQ]

include hmul hone in
/-- **Invariance under S and T gives invariance under SL_2(ℤ)** (right action, slash form). -/
theorem inv_right (x : X) (hS : sl x sS = x) (hT : sl x (e12 Z Z.one) = x) (M : M2 Int)
    (hdet : LibHamSplit.det2 Z M = Z.one) : sl x M = x :=
  gen_fix_right sl hmul hone x hS hT (sl2z_gen M hdet)
end right

theorem gen_adj {M : M2 Int} (h : Gen M) : Gen (adj2 Z M) := by
  apply sl2z_gen
  have e : ∀ P : M2 Int, LibHamSplit.det2 Z (adj2 Z P) = LibHamSplit.det2 Z P := fun P => by
    cases P with
    | mk a b c d => simp only [LibHamSplit.det2, adj2]; lib_ring
  rw [e]; exact gen_det h

theorem first_col (a c x y : Int) (h : Z.add (Z.mul x a) (Z.mul y c) = Z.one) :
    Gen (⟨a, Z.neg y, c, x⟩ : M2 Int) := by
  apply sl2z_gen
  show Z.add (Z.mul a x) (Z.neg (Z.mul (Z.neg y) c)) = Z.one
  rw [← h]; lib_ring

end LibSL2ZInv

#print axioms LibSL2ZInv.gen_det
#print axioms LibSL2ZInv.ti_t
#print axioms LibSL2ZInv.gen_fix_left
#print axioms LibSL2ZInv.inv_left
#print axioms LibSL2ZInv.gen_fix_right
#print axioms LibSL2ZInv.inv_right
#print axioms LibSL2ZInv.gen_adj
#print axioms LibSL2ZInv.first_col

/-
  lang/Theta36 — T47, cycle 587: the theta coefficients of 36a, c3 n = Σ_{x ≡ 1 (3), x² + 3y² = n} x, over the box zl n × zl n, and
  Σ_{x ≡ 1 (3), x² + 3y² = n} y = 0 (y ↦ −y), so c3 n = Σ (x + y).

    P3, P3 decidable, F3, G3, H3, c3
    p3_neg       P3 n (x, −y) ⇔ P3 n (x, y)
    g3_zero      Σ_x Σ_y G3 = 0
    c3_xy        c3 n = Σ_x Σ_y H3 (H3 = [P3]·(x + y))
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.Mult32

namespace Theta36

open DetChain YMChain FiniteRecChain HeckeMult GaussInt LibGcd Hecke32

def P3 (n : Nat) (z : Int × Int) : Prop := z.1 * z.1 + 3 * (z.2 * z.2) = Int.ofNat n ∧ IDv 3 (z.1 - 1)

theorem p3_iff (n : Nat) (z : Int × Int) :
    (z.1 * z.1 + 3 * (z.2 * z.2) = Int.ofNat n ∧ ZMod.md 2 (Int.natAbs (z.1 - 1)) = 0) ↔ P3 n z :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, (idv_iff 2 (z.1 - 1)).mpr h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (idv_iff 2 (z.1 - 1)).mp h2⟩⟩

instance (n : Nat) (z : Int × Int) : Decidable (P3 n z) := decidable_of_iff _ (p3_iff n z)

def F3 (n : Nat) (z : Int × Int) : Int := if P3 n z then z.1 else 0
def G3 (n : Nat) (z : Int × Int) : Int := if P3 n z then z.2 else 0
def H3 (n : Nat) (z : Int × Int) : Int := if P3 n z then z.1 + z.2 else 0

def c3 (n : Nat) : Int := sumK Z (fun x => sumK Z (fun y => F3 n (x, y)) (zl n)) (zl n)

theorem p3_neg (n : Nat) (x y : Int) : P3 n (x, -y) ↔ P3 n (x, y) :=
  ⟨fun ⟨h1, h2⟩ => ⟨(show x * x + 3 * (y * y) = x * x + 3 * (-y * -y) by lib_int).trans h1, h2⟩,
   fun ⟨h1, h2⟩ => ⟨(show x * x + 3 * (-y * -y) = x * x + 3 * (y * y) by lib_int).trans h1, h2⟩⟩

theorem g3_zero (n N : Nat) : sumK Z (fun x => sumK Z (fun y => G3 n (x, y)) (zl N)) (zl N) = 0 := by
  have h3 : ∀ x, sumK Z (fun y => G3 n (x, y)) (zl N) = 0 := fun x => by
    have hs := zl_neg (fun y => G3 n (x, y)) N
    have hneg : ∀ y, G3 n (x, -y) = Z.neg (G3 n (x, y)) := fun y => by
      unfold G3
      by_cases h : P3 n (x, y)
      · rw [ite_pos' _ _ ((p3_neg n x y).mpr h), ite_pos' _ _ h]; rfl
      · rw [ite_neg' _ _ (fun e => h ((p3_neg n x y).mp e)), ite_neg' _ _ h]; rfl
    rw [sumK_ext Z _ _ hneg, CMInert.sum_neg_fun] at hs
    generalize sumK Z (fun y => G3 n (x, y)) (zl N) = S at hs
    exact two_cancel S 0 (by calc 2 * S = S + S := by lib_int
      _ = Z.neg S + S := by rw [← hs]
      _ = 2 * 0 := by show -S + S = 2 * 0; lib_int)
  rw [sumK_ext Z _ (fun _ => Z.zero) h3]; exact HeckePrime.zsumR Z _

theorem c3_xy (n : Nat) : c3 n = sumK Z (fun x => sumK Z (fun y => H3 n (x, y)) (zl n)) (zl n) := by
  have e : ∀ x, sumK Z (fun y => H3 n (x, y)) (zl n) = Z.add (sumK Z (fun y => F3 n (x, y)) (zl n)) (sumK Z (fun y => G3 n (x, y)) (zl n)) := fun x => by
    rw [← sumK_add]
    apply sumK_ext; intro y
    unfold H3 F3 G3
    by_cases h : P3 n (x, y)
    · rw [ite_pos' _ _ h, ite_pos' _ _ h, ite_pos' _ _ h]; rfl
    · rw [ite_neg' _ _ h, ite_neg' _ _ h, ite_neg' _ _ h]; rfl
  rw [sumK_ext Z _ _ e, sumK_add, g3_zero]
  show c3 n = Z.add (c3 n) 0
  show c3 n = c3 n + 0
  lib_int

end Theta36

#print axioms Theta36.p3_iff
#print axioms Theta36.p3_neg
#print axioms Theta36.g3_zero
#print axioms Theta36.c3_xy

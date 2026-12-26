/-
  bsd/CastFold.lean — BSD cell BB-0 (large-literal pieces of the addition-law certificates): folding lemmas that let
  a piece identity  (Σ c_i m_i)·G = Σ_j C_j n_j  with large integer literals be proved from the same identity with the
  literals replaced by ring atoms (a small lib_ring with coefficients ±1), followed by folding each atom combination
  back into one literal:
    castZ_mul       castZ (a·b) = castZ a · castZ b
    f_neg, f_add, f_mul, f_fin    folding −x, x + y, x·y of casts into the cast of the integer expression
    cong_term, cong_last, z_term, z_last, cong_z    congruence along a right-nested sum of monomials
  Lean 4 core plus ns/CastZAdd. Proofs by hand.
-/
import ns.CastZAdd

namespace CastFold
open DetChain LibRing

section Gen
variable {R : Type} (K : CRing R)

theorem castN_mul (a : Nat) : ∀ b, castN K (a * b) = K.mul (castN K a) (castN K b)
  | 0 => by show K.zero = K.mul (castN K a) K.zero; lib_ring
  | b + 1 => by
    show castN K (a * b + a) = K.mul (castN K a) (K.add K.one (castN K b))
    rw [RatModel.cast_add K (a * b) a, castN_mul a b]; lib_ring

theorem cz_negOfNat (x : Nat) : castZ K (Int.negOfNat x) = K.neg (castN K x) := by
  cases x with
  | zero => show K.zero = K.neg K.zero; lib_ring
  | succ k => rfl

theorem castZ_mul (a b : Int) : castZ K (a * b) = K.mul (castZ K a) (castZ K b) := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => exact castN_mul K m n
    | negSucc n =>
      show castZ K (Int.negOfNat (m * (n + 1))) = K.mul (castN K m) (K.neg (castN K (n + 1)))
      rw [cz_negOfNat, castN_mul]; lib_ring
  | negSucc m => cases b with
    | ofNat n =>
      show castZ K (Int.negOfNat ((m + 1) * n)) = K.mul (K.neg (castN K (m + 1))) (castN K n)
      rw [cz_negOfNat, castN_mul]; lib_ring
    | negSucc n =>
      show castN K ((m + 1) * (n + 1)) = K.mul (K.neg (castN K (m + 1))) (K.neg (castN K (n + 1)))
      rw [castN_mul]; lib_ring

variable {K}

theorem f_neg {x : R} {a : Int} (h : x = castZ K a) : K.neg x = castZ K (-a) := by
  rw [h]; exact (CastZAdd.castZ_neg K a).symm

theorem f_add {x y : R} {a b : Int} (h1 : x = castZ K a) (h2 : y = castZ K b) : K.add x y = castZ K (a + b) := by
  rw [h1, h2]; exact (CastZAdd.castZ_add K a b).symm

theorem f_mul {x y : R} {a b : Int} (h1 : x = castZ K a) (h2 : y = castZ K b) : K.mul x y = castZ K (a * b) := by
  rw [h1, h2]; exact (castZ_mul K a b).symm

theorem f_fin {x : R} {a : Int} (c : Int) (h : x = castZ K a) (e : a = c) : x = castZ K c := by
  rw [h, e]

theorem cong_term {E C m R1 R2 : R} (h1 : E = C) (h2 : R1 = R2) :
    K.add (K.mul E m) R1 = K.add (K.mul C m) R2 := by
  rw [h1, h2]

theorem cong_last {E C m : R} (h1 : E = C) : K.mul E m = K.mul C m := by
  rw [h1]

theorem z_last {E m : R} (h1 : E = castZ K 0) : K.mul E m = K.zero := by
  rw [h1]; show K.mul K.zero m = K.zero; lib_ring

theorem z_term {E m Z : R} (h1 : E = castZ K 0) (h2 : Z = K.zero) : K.add (K.mul E m) Z = K.zero := by
  rw [z_last h1, h2]; lib_ring

theorem cong_z {A B Z : R} (hc : A = B) (hz : Z = K.zero) : K.add A Z = B := by
  rw [hc, hz]; lib_ring

end Gen
end CastFold

#print axioms CastFold.castN_mul
#print axioms CastFold.cz_negOfNat
#print axioms CastFold.castZ_mul
#print axioms CastFold.f_neg
#print axioms CastFold.f_add
#print axioms CastFold.f_mul
#print axioms CastFold.f_fin
#print axioms CastFold.cong_term
#print axioms CastFold.cong_last
#print axioms CastFold.z_last
#print axioms CastFold.z_term
#print axioms CastFold.cong_z

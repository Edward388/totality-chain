/-
  lib/HasseNat.lean — T46 shared library, cycle 239: Hasse values via natural-number computation.

    natHv h l        Σ_{i ≤ h} C(h,i)² l^i   (natural numbers)
    castN_sumN, castN_pow    castN commutes with sums and powers (any commutative ring)
    hv_cast          Hv K h (castN l) = castN (natHv h l)
    hv_val           𝔽_p: (Hv (znR k) h (castN l)).val = natHv h l mod p
    hv_zero_iff      𝔽_p: Hv h (castN l) = 0 ⇔ md p (natHv h l) = 0          (check supersingular λ by decide)
  Example: p = 7 (h = 3), λ = 2: natHv 3 2 = 1 + 18 + 36 + 8 = 63 ≡ 0 — y² = x(x−1)(x−2) is supersingular over 𝔽_7.
  Lean 4 core only, no axioms.
-/
import lib.LegTwo

namespace LibHasseNat
open DetChain LibRing LibSum LibSemi LibBinom LibLegSymm LibMod LibZp

def natHv (h l : Nat) : Nat := sum natS (fun i => C h i * C h i * l ^ i) (rng (h + 1))

section
variable {R : Type} (K : CRing R)

theorem castN_sumN {A : Type} (f : A → Nat) : ∀ l : List A,
    castN K (sum natS f l) = sum (toSemi K) (fun a => castN K (f a)) l
  | [] => rfl
  | a :: l => by
    show castN K (f a + sum natS f l) = K.add (castN K (f a)) (sum (toSemi K) (fun a => castN K (f a)) l)
    rw [castN_add, castN_sumN f l]

theorem castN_pow (a : Nat) : ∀ i, castN K (a ^ i) = pw K (castN K a) i
  | 0 => by show castN K 1 = K.one; lib_ring
  | i + 1 => by
    show castN K (a ^ i * a) = K.mul (pw K (castN K a) i) (castN K a)
    rw [LibFrob.castN_mul, castN_pow a i]

theorem hv_cast (h l : Nat) : Hv K h (castN K l) = castN K (natHv h l) := by
  unfold Hv natHv
  rw [castN_sumN]
  apply sum_ext (toSemi K); intro i
  rw [LibFrob.castN_mul, LibFrob.castN_mul, castN_pow]
end

theorem hv_val (k h l : Nat) : (Hv (znR k) h (castN (znR k) l)).val = md (k + 1) (natHv h l) := by
  rw [hv_cast]; exact LibFermat.castN_val k _

theorem hv_zero_of (k h l : Nat) (e : md (k + 1) (natHv h l) = 0) : Hv (znR k) h (castN (znR k) l) = (znR k).zero :=
  eq_zero_of_val k ((hv_val k h l).trans e)

theorem md_zero_of_hv (k h l : Nat) (e : Hv (znR k) h (castN (znR k) l) = (znR k).zero) : md (k + 1) (natHv h l) = 0 :=
  (hv_val k h l).symm.trans (val_of_eq_zero k e)

set_option maxRecDepth 8000 in
/-- Example: Hv 3 2 = 0 over 𝔽_7. -/
example : Hv (znR 6) 3 (castN (znR 6) 2) = (znR 6).zero := hv_zero_of 6 3 2 rfl

end LibHasseNat

#print axioms LibHasseNat.castN_sumN
#print axioms LibHasseNat.castN_pow
#print axioms LibHasseNat.hv_cast
#print axioms LibHasseNat.hv_val
#print axioms LibHasseNat.hv_zero_of
#print axioms LibHasseNat.md_zero_of_hv

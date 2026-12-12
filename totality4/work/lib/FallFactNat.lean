/-
  lib/FallFactNat.lean — T46 shared library: the falling factorial of LibFallFact at natural points is a cast natural number.

    ffN u i         u (u − 1) ⋯ (u − i + 1) in Nat (truncated subtraction; 0 once i > u)
    ffN_zero_of_lt  u < i ⇒ ffN u i = 0
    ff_cast         LibFallFact.ff (castN u) i = castN (ffN u i)
    ffN_shift       ffN (u+1) (i+1) = (u+1) · ffN u i
    ffN_binom       ffN u i = i! · C(u, i)   (LibWilsonC.fact, LibBinom.C)
    ff_binom        ff (castN u) i = castN (i!) · castN (C(u,i))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FallFact
import lib.Fermat
import lib.WilsonConv

namespace LibFallFactNat
open DetChain LibRing LibFallFact

variable {R : Type} (K : CRing R)

def ffN (u : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => ffN u i * (u - i)

theorem sub_self' : ∀ u : Nat, u - u = 0
  | 0 => rfl
  | u + 1 => (Nat.succ_sub_succ u u).trans (sub_self' u)

theorem ffN_zero_add (u : Nat) : ∀ k, ffN u (u + 1 + k) = 0
  | 0 => by show ffN u u * (u - u) = 0; rw [sub_self']; rfl
  | k + 1 => by show ffN u (u + 1 + k) * (u - (u + 1 + k)) = 0; rw [ffN_zero_add u k]; exact Nat.zero_mul _

theorem ffN_zero_of_lt (u i : Nat) (h : u < i) : ffN u i = 0 :=
  match le_ex (u + 1) i h with
  | ⟨k, hk⟩ => by rw [hk]; exact ffN_zero_add u k

theorem castN_mul_nat (a b : Nat) : castN K (a * b) = K.mul (castN K a) (castN K b) := LibRingZ.castN_mul' K a b

theorem ff_cast (u : Nat) : ∀ i, ff K (castN K u) i = castN K (ffN u i)
  | 0 => by show K.one = K.add K.one K.zero; lib_ring
  | i + 1 => by
    show K.mul (ff K (castN K u) i) (sub K (castN K u) (castN K i)) = castN K (ffN u i * (u - i))
    rw [ff_cast u i, castN_mul_nat]
    match Nat.lt_or_ge u i with
    | Or.inl h =>
      rw [ffN_zero_of_lt u i h]
      show K.mul K.zero _ = K.mul K.zero _
      lib_ring
    | Or.inr h =>
      match le_ex i u h with
      | ⟨d, hd⟩ =>
        rw [hd, sub_cast K i d, LibMacMahon.sub_left' i d]

theorem ffN_shift (u : Nat) : ∀ i, ffN (u + 1) (i + 1) = (u + 1) * ffN u i
  | 0 => by show 1 * (u + 1 - 0) = (u + 1) * 1; rw [Nat.sub_zero, Nat.one_mul, Nat.mul_one]
  | i + 1 => by
    show ffN (u + 1) (i + 1) * (u + 1 - (i + 1)) = (u + 1) * (ffN u i * (u - i))
    rw [ffN_shift u i, Nat.succ_sub_succ]
    lib_nat

theorem ffN_binom : ∀ u i, ffN u i = LibWilsonC.fact i * LibBinom.C u i
  | _, 0 => by show 1 = 1 * LibBinom.C _ 0; rw [LibBinom.C_zero_right]
  | 0, i + 1 => by
    show ffN 0 i * (0 - i) = LibWilsonC.fact (i + 1) * 0
    rw [Nat.zero_sub, Nat.mul_zero, Nat.mul_zero]
  | u + 1, i + 1 => by
    rw [ffN_shift, ffN_binom u i]
    show (u + 1) * (LibWilsonC.fact i * LibBinom.C u i) = LibWilsonC.fact i * (i + 1) * LibBinom.C (u + 1) (i + 1)
    have h := LibFermat.absorb u i
    have e1 : (u + 1) * (LibWilsonC.fact i * LibBinom.C u i) = LibWilsonC.fact i * ((u + 1) * LibBinom.C u i) := by lib_nat
    have e2 : LibWilsonC.fact i * (i + 1) * LibBinom.C (u + 1) (i + 1) = LibWilsonC.fact i * (LibBinom.C (u + 1) (i + 1) * (i + 1)) := by lib_nat
    rw [e1, e2, h]

/-- ring form: ff (castN u) i = i! · C(u,i) (cast into R). -/
theorem ff_binom (u i : Nat) :
    ff K (castN K u) i = K.mul (castN K (LibWilsonC.fact i)) (castN K (LibBinom.C u i)) := by
  rw [ff_cast, ffN_binom, castN_mul_nat]

end LibFallFactNat

#print axioms LibFallFactNat.sub_self'
#print axioms LibFallFactNat.ffN_zero_add
#print axioms LibFallFactNat.ffN_zero_of_lt
#print axioms LibFallFactNat.castN_mul_nat
#print axioms LibFallFactNat.ff_cast
#print axioms LibFallFactNat.ffN_shift
#print axioms LibFallFactNat.ffN_binom
#print axioms LibFallFactNat.ff_binom

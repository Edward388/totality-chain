/-
  lib/DirUnitL.lean — T46 shared library, cycle 836 (G836, G837): general left unit δ ⋆ f = f (no multiplicativity hypothesis).

    cof_one         cof n 1 = n
    upto_unit       k ≥ 1 ⇒ Σ_{d ∈ divsUpTo n k} δ(d) f(cof n d) = f(n)
    dconv_unit_l    δ ⋆ f = f   (any f, n > 0)
  Lean 4 core only, no axioms.
-/
import lib.DirBilin

namespace LibDirUnitL
open DetChain LibRing LibSum LibNewton LibDirConv

variable {R : Type} (K : CRing R)

theorem cof_one (n : Nat) : LibDivSum.cof n 1 = n := by
  have e := LibDivSum.cof_spec (Nat.lt_succ_self 0) (⟨n, (Nat.one_mul n).symm⟩ : 1 ∣ n)
  exact (Nat.one_mul _).symm.trans e

theorem upto_unit (f : Nat → R) (n : Nat) : ∀ k, 1 ≤ k →
    sum (toSemi K) (fun d => K.mul (LibDirInverse.ed K d) (f (LibDivSum.cof n d))) (LibDivs.divsUpTo n k) = f n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
    have hq : (LibVal.qr 1 n).2 = 0 := by
      rw [(LibVal.qr_spec (Nat.lt_succ_self 0) n).2]
      exact LibMod.md_zero_of_dvd (Nat.lt_succ_self 0) (⟨n, (Nat.one_mul n).symm⟩ : 1 ∣ n)
    show sum (toSemi K) _ ([] ++ cond (Nat.beq (LibVal.qr 1 n).2 0) [1] []) = _
    rw [hq]
    show K.add (K.mul (LibDirInverse.ed K 1) (f (LibDivSum.cof n 1))) K.zero = _
    rw [cof_one]; show K.add (K.mul K.one (f n)) K.zero = f n; generalize f n = a; lib_ring
  | k + 2, _ => by
    show sum (toSemi K) _ (LibDivs.divsUpTo n (k + 1) ++ cond (Nat.beq (LibVal.qr (k + 2) n).2 0) [k + 2] []) = _
    rw [sum_append, upto_unit f n (k + 1) (Nat.succ_le_succ (Nat.zero_le k))]
    cases Nat.beq (LibVal.qr (k + 2) n).2 0 with
    | false => show K.add (f n) K.zero = f n; generalize f n = a; lib_ring
    | true =>
      show K.add (f n) (K.add (K.mul (LibDirInverse.ed K (k + 2)) (f (LibDivSum.cof n (k + 2)))) K.zero) = f n
      rw [LibDirInverse.ed_big K (k + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))]
      generalize f n = a; generalize f (LibDivSum.cof n (k + 2)) = b; lib_ring

/-- **General left unit: δ ⋆ f = f.** -/
theorem dconv_unit_l (f : Nat → R) (n : Nat) (hn : 0 < n) : dconv K (LibDirInverse.ed K) f n = f n :=
  upto_unit K f n n hn

end LibDirUnitL

#print axioms LibDirUnitL.cof_one
#print axioms LibDirUnitL.dconv_unit_l

#print axioms LibDirUnitL.upto_unit

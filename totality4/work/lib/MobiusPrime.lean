/-
  lib/MobiusPrime.lean — T46 shared library, cycle 297: μ at primes.

    mu_prime         p prime ⇒ μ(p) = −1
  Lean 4 core only, no axioms.
-/
import lib.MobiusInv

namespace LibMobiusPrime
open DetChain LibRing LibSum LibSemi LibDivs LibMobius LibPrimePow

variable {R : Type} (K : CRing R)

/-- **μ(p) = −1.** -/
theorem mu_prime {p : Nat} (hp : Prime p) : mu K p = K.neg K.one := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_one) hp.1
  have hne : (1 : Nat) ≠ p := fun e => Nat.lt_irrefl 1 (e ▸ hp.1)
  have hsum := mu_sum K p hp.1
  have e : sum (toSemi K) (fun d => mu K d) (divs p) = sum (toSemi K) (fun d => mu K d) [1, p] := by
    have hd2 : LibPoly.Dist [1, p] := by
      show (∀ b, b ∈ [p] → b ≠ 1) ∧ ((∀ b, b ∈ ([] : List Nat) → b ≠ p) ∧ True)
      refine ⟨fun b hb e => ?_, ⟨(fun _ h => nomatch h), trivial⟩⟩
      cases hb with
      | head => exact hne e.symm
      | tail _ h => exact nomatch h
    apply LibCharOrth.sum_dist_eq K _ _ _ (LibDivsDist.divs_dist p) hd2
    · intro d hd
      cases hp.2 d (mem_divs hd).2 with
      | inl e1 => rw [e1]; exact .head _
      | inr e2 => rw [e2]; exact .tail _ (.head _)
    · intro d hd
      cases hd with
      | head => exact divs_of hp0 (Nat.le_refl 1) ⟨p, by lib_nat⟩
      | tail _ h =>
        cases h with
        | head => exact divs_of hp0 hp0 ⟨1, by lib_nat⟩
        | tail _ h' => nomatch h'
  rw [e] at hsum
  have : K.add (mu K 1) (K.add (mu K p) K.zero) = K.zero := hsum
  rw [mu_one] at this
  have t : mu K p = K.add (K.add K.one (K.add (mu K p) K.zero)) (K.neg K.one) := by lib_ring
  rw [t, this]; lib_ring

end LibMobiusPrime

#print axioms LibMobiusPrime.mu_prime

/-
  lang/KummerExt — T49 (Kummer step): **every finite field F of the interface with a prime n = j' + 2 dividing |F^×|
  has an extension field of order |F|^n** (characteristic p kept). With g a primitive root (FinCyclic), 2h = nt:
  ω = g^t ≠ 1 (else 2h | t, impossible for 0 < t < 2h) and ω^n = g^(2h) = 1, so lang/KummerFF applies to F[x]/(x^n − g).
    sub_zero', mul_succ_ne, kummer_ext
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.KummerFF

namespace KummerExt

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

theorem sub_zero' (a b : Nat) (h : a = a + b) : b = 0 :=
  (FermatUnique.add_cancel a 0 b (by rw [Nat.add_zero]; exact h)).symm

theorem mul_succ_ne (a t : Nat) (ht0 : t ≠ 0) : (a + 1) * t ≠ 0 := by
  cases t with
  | zero => exact absurd rfl ht0
  | succ t' =>
    intro h
    exact Nat.noConfusion ((show (a + 1) * (t' + 1) = (a * t' + a + t') + 1 by lib_nat).symm.trans h)

variable {R : Type} [DecidableEq R] (F : FinField.FF R)

/-- **The extension of prime degree n | |F^×|.** -/
theorem kummer_ext (j e : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm F.K (j + 1 + 1) F.K.one = F.K.zero) (hQ : (j + 1 + 1) ^ e = 2 * F.h + 1)
    (j' t : Nat) (ht : 2 * F.h = (j' + 1 + 1) * t) (hr : ∀ d, Dv d (j' + 1 + 1) → d = 1 ∨ d = j' + 1 + 1) :
    ∃ G : FinField.FF (GroupRing.V R (j' + 1 + 1)), 2 * G.h + 1 = (2 * F.h + 1) ^ (j' + 1 + 1) ∧
      nsm G.K (j + 1 + 1) G.K.one = G.K.zero := by
  have hpos := FinCyclic.h_pos F
  have ht0 : t ≠ 0 := fun h => by
    rw [h, Nat.mul_zero] at ht
    rw [show F.h = 0 from (HasseDavenport.nat_sum_zero F.h F.h ((show F.h + F.h = 2 * F.h by lib_nat).trans ht)).1] at hpos
    exact Nat.not_succ_le_zero 0 hpos
  match FinCyclic.primitive_root_ff F with
  | ⟨g, hg1, hg2⟩ =>
    have hw1 : pw F.K g t ≠ F.K.one := fun h => by
      match hg2 t h with
      | ⟨k, hk⟩ =>
        cases k with
        | zero => exact ht0 (hk.trans (Nat.mul_zero _))
        | succ k =>
          rw [ht] at hk
          have h2 : t = t + ((j' + 1 + 1) * t * k + (j' + 1) * t) := hk.trans (by lib_nat)
          have h3 := sub_zero' t _ h2
          exact mul_succ_ne j' t ht0 (HasseDavenport.nat_sum_zero _ _ h3).2
    have hwr : pw F.K (pw F.K g t) (j' + 1 + 1) = F.K.one := by
      rw [TwoPower.pwpow, Nat.mul_comm, ← ht]
      exact hg1
    have hq : 2 * F.h + 1 = (j' + 1 + 1) * t + 1 := by rw [ht]
    exact KummerFF.kummer_ff F j e hpr hp j' t (hQ.trans hq) hq hr g hwr hw1

end KummerExt

#print axioms KummerExt.sub_zero'
#print axioms KummerExt.mul_succ_ne
#print axioms KummerExt.kummer_ext

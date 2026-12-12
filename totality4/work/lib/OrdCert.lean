/-
  lib/OrdCert.lean — T46 shared library, cycle 185: order certificates — computing that the order of a mod (K+1) is k.

    ordB a K k      1 ≤ k, a^k ≡ 1, a^j ≢ 1 for all 0 < j < k   (LibFPM.pm, LibRangeB.allR)
    ordB_sound      ordB = true ⇒ IsOrd (toSemi (znR K)) (mk K a) k
    tests: the order of 2 mod 101 is 100, the order of 3 mod 7 is 6
  Lean 4 core only, no axioms.
-/
import lib.Pratt
import lib.RangeB

namespace LibOrdCert
open LibMod LibOrd LibFPM LibPrattC LibPratt2 LibRangeB

def ordB (a K k : Nat) : Bool :=
  cond (Nat.ble 1 k) (cond (Nat.beq (pm a k (K + 1)) 1)
    (allR (fun j => cond (Nat.beq j 0) true (!Nat.beq (pm a j (K + 1)) 1)) k) false) false

theorem ordB_sound {a K k : Nat} (hK : 1 ≤ K) (h : ordB a K k = true) : IsOrd (LibSum.toSemi (znR K)) (mk K a) k := by
  unfold ordB at h
  cases h1 : Nat.ble 1 k
  · rw [h1] at h; exact Bool.noConfusion h
  · rw [h1] at h
    cases h2 : Nat.beq (pm a k (K + 1)) 1
    · rw [h2] at h; exact Bool.noConfusion h
    · rw [h2] at h
      refine ⟨Nat.le_of_ble_eq_true h1, ?_, ?_⟩
      · rw [pw_ZN]; exact to_pw hK (LibMod.beq_true h2)
      · intro j hj hjk e
        have hj' := allR_spec _ k h j hjk
        cases hj0 : Nat.beq j 0
        · rw [hj0] at hj'
          have e' := of_pw hK (by rw [← pw_ZN]; exact e)
          rw [e', LibMod.beq_self] at hj'; exact Bool.noConfusion hj'
        · rw [LibMod.beq_true hj0] at hj; exact Nat.lt_irrefl 0 hj

example : IsOrd (LibSum.toSemi (znR 100)) (mk 100 2) 100 := ordB_sound (by decide) (by decide)
example : IsOrd (LibSum.toSemi (znR 6)) (mk 6 3) 6 := ordB_sound (by decide) (by decide)

end LibOrdCert

#print axioms LibOrdCert.ordB_sound

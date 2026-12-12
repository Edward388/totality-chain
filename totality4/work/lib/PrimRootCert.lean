/-
  lib/PrimRootCert.lean — T46 shared library, cycle 139: primitive root certificates (by computation).

    ord_of_prattB       prattB a k G = true ⇒ IsOrd (mk a) k   (a is a primitive root mod k+1)
    gen_of_prattB       and every nonzero residue is a^j (j < k)
    Test: 3 is a primitive root mod 998244353
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pratt

namespace LibPRC
open LibMod LibOrd LibFPM LibPratt LibPratt2 LibPrimeTest LibPrattC

theorem ord_of_prattB {a k : Nat} {G : List Nat} (h : prattB a k G = true) :
    IsOrd (LibSum.toSemi (znR k)) (mk k a) k := by
  unfold prattB at h
  cases h1 : Nat.ble 1 k
  · rw [h1] at h; exact Bool.noConfusion h
  · rw [h1] at h
    have hk : 1 ≤ k := Nat.le_of_ble_eq_true h1
    cases h2 : Nat.beq (prodL G) k
    · rw [h2] at h; exact Bool.noConfusion h
    · rw [h2] at h
      cases h3 : Nat.beq (pm a k (k + 1)) 1
      · rw [h3] at h; exact Bool.noConfusion h
      · rw [h3] at h
        have hc := chk_spec a k G h
        apply ord_exact (LibSum.toSemi (znR k)) (mk k a) k hk
        · rw [pw_ZN]; exact to_pw hk (LibMod.beq_true h3)
        · intro g hg
          have hp := (hc g hg).1
          exact ⟨two_le_of_isPrimeB hp, isPrimeB_sound hp⟩
        · exact LibMod.beq_true h2
        · intro q hq
          obtain ⟨_, e2, e3⟩ := hc q hq
          exact ⟨k / q, e2, fun e => e3 (of_pw hk (by rw [← pw_ZN]; exact e))⟩

/-- **Primitive root: every unit is a power.** -/
theorem gen_of_prattB {a k : Nat} {G : List Nat} (h : prattB a k G = true) (x : ZN k) (hx : x ≠ (znR k).zero) :
    ∃ j, j < k ∧ LibRing.pw (znR k) (mk k a) j = x := by
  have hk : 1 ≤ k := by
    unfold prattB at h
    cases h1 : Nat.ble 1 k
    · rw [h1] at h; exact Bool.noConfusion h
    · exact Nat.le_of_ble_eq_true h1
  exact covers k (mk k a) (ord_of_prattB h) hk x hx

set_option maxRecDepth 20000 in
example : IsOrd (LibSum.toSemi (znR 998244352)) (mk 998244352 3) 998244352 :=
  ord_of_prattB (G := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2, 7, 17]) (by decide)

end LibPRC

#print axioms LibPRC.ord_of_prattB
#print axioms LibPRC.gen_of_prattB

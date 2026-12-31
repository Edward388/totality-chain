/-
  lib/Pratt.lean — T46 shared library, cycle 130: Pratt primality certificates (Bool check + soundness).

    prattB a k G        1 ≤ k, Π G = k, a^k ≡ 1, for each q ∈ G: q prime (isPrimeB), q ∣ k, a^(k/q) ≢ 1  (mod k+1)
    pratt_sound         prattB a k G = true ⇒ LibZp.Prime1 k   (k + 1 prime)
    tests: decide on 1000003 (G = [2, 3, 166667], a = 2), 998244353 (= 119·2²³ + 1, G = 2²³·7·17, a = 3)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrattPrime
import lib.PrimeTest

namespace LibPrattC
open LibMod LibOrd LibFPM LibPratt LibPratt2 LibPrimeTest

def chk (a k : Nat) : List Nat → Bool
  | [] => true
  | q :: G => cond (isPrimeB q) (cond (Nat.beq (q * (k / q)) k)
      (cond (Nat.beq (pm a (k / q) (k + 1)) 1) false (chk a k G)) false) false

def prattB (a k : Nat) (G : List Nat) : Bool :=
  cond (Nat.ble 1 k) (cond (Nat.beq (prodL G) k) (cond (Nat.beq (pm a k (k + 1)) 1) (chk a k G) false) false) false

theorem two_le_of_isPrimeB {p : Nat} (h : isPrimeB p = true) : 2 ≤ p := by
  unfold isPrimeB at h
  cases h2 : Nat.ble 2 p
  · rw [h2] at h; exact Bool.noConfusion h
  · exact Nat.le_of_ble_eq_true h2

theorem chk_spec (a k : Nat) : ∀ G, chk a k G = true → ∀ q, q ∈ G →
    isPrimeB q = true ∧ q * (k / q) = k ∧ pm a (k / q) (k + 1) ≠ 1
  | [], _, _, hq => nomatch hq
  | g :: G, h, q, hq => by
    unfold chk at h
    cases h1 : isPrimeB g
    · rw [h1] at h; exact Bool.noConfusion h
    · rw [h1] at h
      cases h2 : Nat.beq (g * (k / g)) k
      · rw [h2] at h; exact Bool.noConfusion h
      · rw [h2] at h
        cases h3 : Nat.beq (pm a (k / g) (k + 1)) 1
        · rw [h3] at h
          cases hq with
          | head => exact ⟨h1, LibMod.beq_true h2, fun e => by rw [e, LibMod.beq_self] at h3; exact Bool.noConfusion h3⟩
          | tail _ hq' => exact chk_spec a k G h q hq'
        · rw [h3] at h; exact Bool.noConfusion h

theorem pw_val' (k a n : Nat) : (LibRing.pw (znR k) (mk k a) n).val = pm a n (k + 1) := by
  rw [LibLegC.pw_val, pm_spec (pos k)]

theorem to_pw {k a n : Nat} (hk : 1 ≤ k) (h : pm a n (k + 1) = 1) : LibRing.pw (znR k) (mk k a) n = (znR k).one :=
  LibMod.ext k (by rw [pw_val', h]; exact (md_of_lt (pos k) (Nat.succ_le_succ hk)).symm)

theorem of_pw {k a n : Nat} (hk : 1 ≤ k) (h : LibRing.pw (znR k) (mk k a) n = (znR k).one) : pm a n (k + 1) = 1 := by
  rw [← pw_val', h]; exact md_of_lt (pos k) (Nat.succ_le_succ hk)

/-- **Soundness of Pratt certificates.** -/
theorem pratt_sound {a k : Nat} {G : List Nat} (h : prattB a k G = true) : LibZp.Prime1 k := by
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
        have ho : IsOrd (LibSum.toSemi (znR k)) (mk k a) k := by
          apply ord_exact (LibSum.toSemi (znR k)) (mk k a) k hk
          · rw [pw_ZN]; exact to_pw hk (LibMod.beq_true h3)
          · intro g hg
            have hp := (hc g hg).1
            exact ⟨two_le_of_isPrimeB hp, isPrimeB_sound hp⟩
          · exact LibMod.beq_true h2
          · intro q hq
            obtain ⟨_, e2, e3⟩ := hc q hq
            exact ⟨k / q, e2, fun e => e3 (of_pw hk (by rw [← pw_ZN]; exact e))⟩
        exact prime_of_ord k (mk k a) ho hk

set_option maxRecDepth 20000 in
example : LibZp.Prime1 1000002 := pratt_sound (a := 2) (G := [2, 3, 166667]) (by decide)
set_option maxRecDepth 20000 in
example : LibZp.Prime1 998244352 :=
  pratt_sound (a := 3) (G := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2, 7, 17]) (by decide)

end LibPrattC

#print axioms LibPrattC.chk_spec
#print axioms LibPrattC.pratt_sound

#print axioms LibPrattC.two_le_of_isPrimeB
#print axioms LibPrattC.pw_val'
#print axioms LibPrattC.to_pw
#print axioms LibPrattC.of_pw

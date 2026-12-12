/-
  lib/CRTCompute.lean — T46 shared library, cycle 138: Chinese remainder theorem — computed solution and check.

    crtCand a m b n      candidate x (0 ≤ x < m n) built by extended Euclid (LibFastGcd.egcd)
    crtB a m b n         Bool test that x mod m = a mod m and x mod n = b mod n, with verified remainders
    crtB_sound           crtB = true ⇒ md m (crtCand …) = md m a ∧ md n (crtCand …) = md n b
    test: x ≡ 2 (mod 1000003), x ≡ 5 (mod 998244353) by decide
  (Existence is LibCRT.crt; here we actually produce the solution for large moduli.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FastGcd
import lib.FastPowMod

namespace LibCRTC
open LibMod LibFPM LibFastGcd

/-- An integer as a natural number mod M (adding M if negative). -/
def toNatMod (z : Int) (M : Nat) : Nat :=
  match z with
  | .ofNat k => k % M
  | .negSucc k => (M - (k + 1) % M) % M

/-- x = a + m · ((b − a) · s mod n), s = m⁻¹ mod n (egcd coefficient). -/
def crtCand (a m b n : Nat) : Nat :=
  let s := (egcd (m + n + 1) m n).1
  let t := toNatMod ((Int.ofNat b - Int.ofNat a) * s) n
  a % m + m * t

def crtB (a m b n : Nat) : Bool :=
  cond (Nat.beq (mm m (crtCand a m b n)) (mm m a)) (Nat.beq (mm n (crtCand a m b n)) (mm n b)) false

theorem crtB_sound {a m b n : Nat} (hm : 0 < m) (hn : 0 < n) (h : crtB a m b n = true) :
    md m (crtCand a m b n) = md m a ∧ md n (crtCand a m b n) = md n b := by
  unfold crtB at h
  cases h1 : Nat.beq (mm m (crtCand a m b n)) (mm m a)
  · rw [h1] at h; exact Bool.noConfusion h
  · rw [h1] at h
    have e1 := LibMod.beq_true h1
    have e2 := LibMod.beq_true h
    rw [mm_eq hm, mm_eq hm] at e1
    rw [mm_eq hn, mm_eq hn] at e2
    exact ⟨e1, e2⟩

example : crtB 2 1000003 5 998244353 = true := by decide

end LibCRTC

#print axioms LibCRTC.crtB_sound

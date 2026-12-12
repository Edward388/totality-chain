/-
  lang/Euc5Root — T49 (ℓ = 5, degree-one primes): **the root of π from the root of a conjugate**.
  If σ_c x vanishes at w (Φ_5(w) = 0) then x vanishes at w' = w^4, w², (w^4)² for c = 4, 2, 3 (Euc5Cj.ev_cj,
  Euc5Sg2Ev.ev_sg2); with d = 4, 3, 2 the index of σ_c as σ(d), w'^(k·d) = w^k since 16 ≡ 6 ≡ 1 (mod 5).
    root_cj, root_sg2, root_sg3, pw_cj, pw_sg2, pw_sg3
  Lean 4 core only, proofs by hand (lib_nat, lib_ring), no axioms.
-/
import lang.Euc5Sg2Ev
import lang.GEval
import lang.SymB1
import lib.RingTac
import lib.Semi

namespace Euc5Root

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius Euc5Ev

variable {S : Type} (E : CRing S)

theorem root_cj (w : S) (hw : Phi E w) : ∀ x : Int × Int × Int × Int,
    evF E w (cm E (Euc5Norm.cj x)) = E.zero → evF E (pw E w 4) (cm E x) = E.zero
  | (a, b, c, d), h => (Euc5Cj.ev_cj E w hw (a, b, c, d)).symm.trans h

theorem root_sg2 (w : S) (hw : Phi E w) (x : Int × Int × Int × Int)
    (h : evF E w (cm E (Euc5Norm.sg2 x)) = E.zero) : evF E (E.mul w w) (cm E x) = E.zero :=
  (Euc5Sg2Ev.ev_sg2 E w hw x).symm.trans h

theorem root_sg3 (w : S) (hw : Phi E w) : ∀ x : Int × Int × Int × Int,
    evF E w (cm E (Euc5Norm.sg3 x)) = E.zero → evF E (E.mul (pw E w 4) (pw E w 4)) (cm E x) = E.zero
  | (a, b, c, d), h =>
    root_sg2 E (pw E w 4) (Euc5Cj.phi4 E w hw) (a, b, c, d)
      ((Euc5Cj.ev_cj E w hw (Euc5Norm.sg2 (a, b, c, d))).symm.trans h)

/-- (w^4)^(4k) = w^k. -/
theorem pw_cj (w : S) (hw : Phi E w) (k : Nat) : pw E (pw E w 4) (k * 4) = pw E w k := by
  rw [TwoPower.pwpow, show 4 * (k * 4) = k + 5 * (3 * k) by lib_nat, SymG.pw_add, ← TwoPower.pwpow, z5 E w hw, SymG.one_pw]
  lib_ring

/-- (w²)^(3k) = w^k. -/
theorem pw_sg2 (w : S) (hw : Phi E w) (k : Nat) : pw E (E.mul w w) (k * 3) = pw E w k := by
  have e2 : E.mul w w = pw E w 2 := by
    show _ = E.mul (E.mul E.one w) w
    lib_ring
  rw [e2, TwoPower.pwpow, show 2 * (k * 3) = k + 5 * k by lib_nat, SymG.pw_add, ← TwoPower.pwpow, z5 E w hw, SymG.one_pw]
  lib_ring

/-- ((w^4)²)^(2k) = w^k. -/
theorem pw_sg3 (w : S) (hw : Phi E w) (k : Nat) : pw E (E.mul (pw E w 4) (pw E w 4)) (k * 2) = pw E w k := by
  have e2 : E.mul (pw E w 4) (pw E w 4) = pw E w 8 := by
    rw [← SymG.pw_add]
  rw [e2, TwoPower.pwpow, show 8 * (k * 2) = k + 5 * (3 * k) by lib_nat, SymG.pw_add, ← TwoPower.pwpow, z5 E w hw, SymG.one_pw]
  lib_ring

end Euc5Root

#print axioms Euc5Root.root_cj
#print axioms Euc5Root.root_sg2
#print axioms Euc5Root.root_sg3
#print axioms Euc5Root.pw_cj
#print axioms Euc5Root.pw_sg2
#print axioms Euc5Root.pw_sg3

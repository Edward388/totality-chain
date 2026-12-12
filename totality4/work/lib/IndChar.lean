/-
  lib/IndChar.lean — T46 shared library (G1677): multiplicative characters 𝔽_p → ℤ[ζ_ℓ] of order dividing ℓ,
  χ_a(x) = ζ^(a·log_g x) (x ≠ 0), χ_a(0) = 0, for p = k m + 1 with ℓ ∣ p − 1 (ℓ = n + 2 prime, n ≥ 1).

    chiA          the character
    chiA_zero, chiA_nz, chiA_val   values (χ_a(x) = ζ^(a·log x))
    chiA_isChar   χ_a is a character (LibChar.IsChar)
    chiA_gen      χ_a(g) = ζ^a
    tpow_ne_one   0 < a < ℓ ⇒ ζ^a ≠ 1 (traces −1 ≠ ℓ − 1)
  Built on LibDLog.chi / chi_mul.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DLog
import lib.CharSum
import lib.TracePow
import lib.SigmaPhi

namespace LibIndChar
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibMod LibEulerCrit LibZp LibOrd

variable (n m : Nat)

def chiA (a : Nat) (g x : ZN (k m)) : TP Int n :=
  cond (decide (x = (znR (k m)).zero)) (phiR n).zero
    (LibDLog.chi (znR (k m)) (phiR n) g (k m) (pw (phiR n) (tt LibInt.intR n) a) x)

theorem chiA_zero (a : Nat) (g : ZN (k m)) : chiA n m a g (znR (k m)).zero = (phiR n).zero := by
  unfold chiA; rw [decide_eq_true rfl]; rfl

theorem chiA_nz (a : Nat) (g x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) :
    chiA n m a g x = LibDLog.chi (znR (k m)) (phiR n) g (k m) (pw (phiR n) (tt LibInt.intR n) a) x := by
  unfold chiA; rw [decide_eq_false hx]; rfl

theorem chiA_val (a : Nat) (g x : ZN (k m)) (hx : x ≠ (znR (k m)).zero) :
    chiA n m a g x = pw (phiR n) (tt LibInt.intR n) (a * LibDLog.dlog (znR (k m)) g (k m) x) := by
  rw [chiA_nz n m a g x hx, LibEuler.pw_mul_r]; rfl

variable (hn : 1 ≤ n) (hp : Prime1 (k m)) (M : Nat) (hM : k m = (n + 2) * M)
  (g : ZN (k m)) (hg : g ≠ (znR (k m)).zero) (ho : IsOrd (toSemi (znR (k m))) g (k m))
  (hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x)

include hn hM in
theorem zeta_ord (a : Nat) : pw (phiR n) (pw (phiR n) (tt LibInt.intR n) a) (k m) = (phiR n).one := by
  rw [hM, LibEuler.pw_mul_r, LibSigmaPhi.tpow_ell n hn a]; exact LibFermat.pw_one _ M

include hn hp hM hg ho hgen in
/-- **χ_a is a character.** -/
theorem chiA_isChar (a : Nat) : LibChar.IsChar m (phiR n) (chiA n m a g) where
  mul x y := by
    let F := znR (k m)
    cases decZN (k m) x F.zero with
    | isTrue hx =>
      rw [hx, show F.mul F.zero y = F.zero by lib_ring, chiA_zero]; lib_ring
    | isFalse hx =>
      cases decZN (k m) y F.zero with
      | isTrue hy =>
        rw [hy, show F.mul x F.zero = F.zero by lib_ring, chiA_zero]; lib_ring
      | isFalse hy =>
        have hxy : F.mul x y ≠ F.zero := fun h => by
          cases zp_noZD (k m) hp x y h with
          | inl h1 => exact hx h1
          | inr h2 => exact hy h2
        rw [chiA_nz n m a g _ hxy, chiA_nz n m a g x hx, chiA_nz n m a g y hy]
        exact LibDLog.chi_mul F (zp_noZD (k m) hp) (phiR n) hg ho _ (zeta_ord n m hn M hM a) x y (hgen x hx) (hgen y hy)
  zero := chiA_zero n m a g
  one := by
    have h10 : (znR (k m)).one ≠ (znR (k m)).zero := LibFpData.one_ne m
    rw [chiA_nz n m a g _ h10]
    have hpos : 0 < k m := Nat.succ_pos _
    obtain ⟨e1, e2⟩ := LibDLog.dlog_spec (znR (k m)) g (k m) (znR (k m)).one (hgen _ h10)
    have hd : LibDLog.dlog (znR (k m)) g (k m) (znR (k m)).one = 0 :=
      LibDLog.pw_inj (znR (k m)) (zp_noZD (k m) hp) hg ho e2 hpos (e1.trans rfl)
    show pw (phiR n) _ (LibDLog.dlog (znR (k m)) g (k m) (znR (k m)).one) = _
    rw [hd]; rfl

include hp hg ho hgen in
theorem chiA_gen (a : Nat) (h1 : 1 < k m) : chiA n m a g g = pw (phiR n) (tt LibInt.intR n) a := by
  rw [chiA_nz n m a g g hg]
  obtain ⟨e1, e2⟩ := LibDLog.dlog_spec (znR (k m)) g (k m) g (hgen g hg)
  have hd : LibDLog.dlog (znR (k m)) g (k m) g = 1 :=
    LibDLog.pw_inj (znR (k m)) (zp_noZD (k m) hp) hg ho e2 h1 (e1.trans (by show g = (znR (k m)).mul (znR (k m)).one g; lib_ring))
  show pw (phiR n) _ (LibDLog.dlog (znR (k m)) g (k m) g) = _
  rw [hd]; show (phiR n).mul (phiR n).one _ = _; lib_ring

omit hp in
include hn in
/-- **0 < a < ℓ ⇒ ζ^a ≠ 1.** -/
theorem tpow_ne_one (hl : LibPrimePow.Prime (n + 2)) (a : Nat) (ha0 : 0 < a) (ha : a < n + 2) :
    pw (phiR n) (tt LibInt.intR n) a ≠ (phiR n).one := fun h => by
  have e1 := LibTracePow.trP_tpow n hn hl a 0 a (by lib_nat) ha0 ha
  rw [h, LibTracePhi.trP_one n hn] at e1
  exact Int.noConfusion e1

end LibIndChar

#print axioms LibIndChar.chiA_zero
#print axioms LibIndChar.chiA_nz
#print axioms LibIndChar.chiA_val
#print axioms LibIndChar.zeta_ord
#print axioms LibIndChar.chiA_isChar
#print axioms LibIndChar.chiA_gen
#print axioms LibIndChar.tpow_ne_one

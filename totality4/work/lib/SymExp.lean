/-
  lib/SymExp.lean — T46 shared library (G1765–G1769): exponent rules for ℓ-th power residue symbols
  (K a commutative ring, w with w^ℓ = 1, ℓ = n + 2).

    sym_pow_k       x^E = w^i ⇒ (x^k)^E = w^(ik)
    sym_rebase      ab ≡ 1 (mod ℓ): w^j = (w^a)^(jb)   (change of base root)
    pw_neg_one_odd  (−1)^(2r+1) = −1;   sym_neg_one  ℓ odd, |K^×| = ℓE ⇒ (−1)^E = 1
    zeta_triv       w of order ℓ: w^E = 1 ⇔ ℓ ∣ E
    zeta_surj       ℓ prime, ℓ ∤ E ⇒ ∀ j, ∃ k, (w^k)^E = w^j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymCrit
import lib.ConjProd

namespace LibSymExp
open DetChain LibRing LibMod LibKumTower LibKumUnits

section Gen
variable {R : Type} (K : CRing R) (n : Nat) (w : R) (hw : pw K w (n + 2) = K.one)

/-- **(x^k)^E = w^(ik).** -/
theorem sym_pow_k (x : R) (E i k : Nat) (h : pw K x E = pw K w i) : pw K (pw K x k) E = pw K w (i * k) := by
  rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, h, ← LibEuler.pw_mul_r]

include hw in
theorem pw_mod (c r : Nat) : pw K w ((n + 2) * c + r) = pw K w r := by
  rw [LibEuler.pw_add_r, LibEuler.pw_mul_r, hw, LibFermat.pw_one]; generalize pw K w r = u; lib_ring

include hw in
/-- **Change of base root.** -/
theorem sym_rebase (a b q j : Nat) (hab : a * b = 1 + q * (n + 2)) : pw K w j = pw K (pw K w a) (j * b) := by
  rw [← LibEuler.pw_mul_r, show a * (j * b) = (n + 2) * (q * j) + j by
    rw [show a * (j * b) = (a * b) * j by lib_nat, hab]; lib_nat, pw_mod K n w hw]

theorem pw_neg_one_odd : ∀ r, pw K (K.neg K.one) (2 * r + 1) = K.neg K.one
  | 0 => by show K.mul K.one (K.neg K.one) = _; lib_ring
  | r + 1 => by
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by lib_nat, LibEuler.pw_add_r, pw_neg_one_odd r]
    show K.mul (K.neg K.one) (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) = K.neg K.one; lib_ring

include hw in
theorem zeta_triv (ho : ∀ i, 0 < i → i < n + 2 → pw K w i ≠ K.one) (E : Nat) :
    pw K w E = K.one ↔ ∃ c, E = (n + 2) * c := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => by rw [hc, LibEuler.pw_mul_r, hw]; exact LibFermat.pw_one K c⟩
  have hs := spec (n + 2) E
  have hr := md_lt (Nat.succ_pos (n + 1)) E
  generalize md (n + 2) E = r at hs hr
  generalize dv (n + 2) E = a at hs
  refine ⟨a, ?_⟩
  cases r with
  | zero => exact hs
  | succ r' =>
    exfalso
    rw [hs, pw_mod K n w hw] at h
    exact ho (r' + 1) (Nat.succ_pos r') hr h

include hw in
/-- **ℓ ∤ E ⇒ the powers of w^E are all ℓ-th roots of unity.** -/
theorem zeta_surj (hl : LibPrimePow.Prime (n + 2)) (E : Nat) (hE : md (n + 2) E ≠ 0) (j : Nat) :
    ∃ k, pw K (pw K w k) E = pw K w j := by
  have hr := md_lt (Nat.succ_pos (n + 1)) E
  have hs := spec (n + 2) E
  have h0 : 0 < md (n + 2) E := by
    cases h : md (n + 2) E with
    | zero => exact absurd h hE
    | succ r => exact Nat.succ_pos r
  obtain ⟨b, q, hab⟩ := LibConjProd.inv_ell n hl _ h0 hr
  generalize md (n + 2) E = r at hs hab
  generalize dv (n + 2) E = a at hs
  refine ⟨b * j, ?_⟩
  rw [← LibEuler.pw_mul_r, show b * j * E = (n + 2) * (a * b * j + q * j) + j by
    rw [hs, show b * j * ((n + 2) * a + r) = (n + 2) * (a * b * j) + (r * b) * j by lib_nat, hab]; lib_nat,
    pw_mod K n w hw]

end Gen

/-- **ℓ odd ⇒ (−1)^E = 1 in a finite field with |K^×| = ℓE.** -/
theorem sym_neg_one {T : Type} (G : FFData T) (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E)
    (r : Nat) (hr : n + 2 = 2 * r + 1) : pw G.K (G.K.neg G.K.one) E = G.K.one := by
  have hn : G.K.neg G.K.one ≠ G.K.zero := fun h => G.one_ne (by
    rw [show G.K.one = G.K.neg (G.K.neg G.K.one) by lib_ring, h]; lib_ring)
  have e := LibSymCrit.sym_pow_ell G n E hU _ hn
  rwa [hr, pw_neg_one_odd] at e

end LibSymExp

#print axioms LibSymExp.sym_pow_k
#print axioms LibSymExp.pw_mod
#print axioms LibSymExp.sym_rebase
#print axioms LibSymExp.pw_neg_one_odd
#print axioms LibSymExp.zeta_triv
#print axioms LibSymExp.zeta_surj
#print axioms LibSymExp.sym_neg_one

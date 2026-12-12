/-
  lib/JacCong.lean — T46 shared library (G1855–G1859): congruences for Jacobi sums with values in ℤ[ζ_ℓ]
  (p = k m + 1 prime, k m = ℓM, ℓ = n + 2, g a primitive root, P = ker(red_{g^M})).

    jac_red_val      a + t = ℓ, t ≤ b < ℓ, 0 < a ⇒ red J(χ_a, χ_b) = −C(Mb, Mt)(−1)^(Mt)
    jac_red_val_lt   0 < a, a + b < ℓ ⇒ red J(χ_a, χ_b) = 0     (P ∣ J)
    jac_cubic_high   ℓ = 3: red J(χ_2, χ_2) = −C(2M, M)(−1)^M
    jac_cubic_low    ℓ = 3: red J(χ_1, χ_1) = 0
    jac_quad         ℓ = 2 (finite field): J(1, 1) = −(−1)^E
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacRed
import lib.JacBinom

namespace LibJacCong
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibMod LibEulerCrit LibZp LibOrd

variable (n m : Nat) (hn : 1 ≤ n) (hp : Prime1 (k m)) (M : Nat) (hM : k m = (n + 2) * M)
  (g : ZN (k m)) (hg : g ≠ (znR (k m)).zero) (ho : IsOrd (toSemi (znR (k m))) g (k m))
  (hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x)

include hn hp hM ho hgen in
/-- **Jacobi sum congruence.** -/
theorem jac_red_val (a b t : Nat) (ha : 0 < a) (ha' : a < n + 2) (hb : b < n + 2) (hat : a + t = n + 2) (htb : t ≤ b) :
    redP (znR (k m)) n (pw (znR (k m)) g M)
      (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m a g) (LibIndChar.chiA n m b g))
      = (znR (k m)).neg ((znR (k m)).mul (castN (znR (k m)) (LibBinom.C (M * b) (M * t)))
          (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (M * t))) := by
  have hb0 : 0 < b := by
    cases t with
    | zero => rw [Nat.add_zero] at hat; rw [hat] at ha'; exact absurd ha' (Nat.lt_irrefl _)
    | succ t' => exact Nat.lt_of_lt_of_le (Nat.succ_pos t') htb
  rw [LibJacRed.jac_red n m hn hp M hM g ho hgen a b ha hb0]
  exact LibJacBinom.jac_val (LibFpData.fpData m hp) n M (LibFpCount.fpU m n hp M hM) a b t ha ha' hb hat htb

include hn hp hM ho hgen in
/-- **P ∣ J(χ_a, χ_b) when a + b < ℓ.** -/
theorem jac_red_val_lt (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hab : a + b < n + 2) :
    redP (znR (k m)) n (pw (znR (k m)) g M)
      (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m a g) (LibIndChar.chiA n m b g))
      = (znR (k m)).zero := by
  rw [LibJacRed.jac_red n m hn hp M hM g ho hgen a b ha hb]
  exact LibJacBinom.jac_val_lt (LibFpData.fpData m hp) n M (LibFpCount.fpU m n hp M hM) a b ha hab

/-- **ℓ = 3: red J(χ_2, χ_2) = −C(2M, M)(−1)^M.** -/
theorem jac_cubic_high (hp : Prime1 (k m)) (M : Nat) (hM : k m = 3 * M) (g : ZN (k m))
    (ho : IsOrd (toSemi (znR (k m))) g (k m)) (hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x) :
    redP (znR (k m)) 1 (pw (znR (k m)) g M)
      (LibGaussJacobi.J (znR (k m)) (phiR 1) (LibLegSum.allZN m) (LibIndChar.chiA 1 m 2 g) (LibIndChar.chiA 1 m 2 g))
      = (znR (k m)).neg ((znR (k m)).mul (castN (znR (k m)) (LibBinom.C (M * 2) (M * 1)))
          (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (M * 1))) :=
  jac_red_val 1 m (Nat.le_refl 1) hp M hM g ho hgen 2 2 1 (Nat.succ_pos 1) (Nat.lt_succ_self 2) (Nat.lt_succ_self 2) rfl
    (Nat.succ_le_succ (Nat.zero_le 1))

/-- **ℓ = 3: red J(χ_1, χ_1) = 0.** -/
theorem jac_cubic_low (hp : Prime1 (k m)) (M : Nat) (hM : k m = 3 * M) (g : ZN (k m))
    (ho : IsOrd (toSemi (znR (k m))) g (k m)) (hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x) :
    redP (znR (k m)) 1 (pw (znR (k m)) g M)
      (LibGaussJacobi.J (znR (k m)) (phiR 1) (LibLegSum.allZN m) (LibIndChar.chiA 1 m 1 g) (LibIndChar.chiA 1 m 1 g))
      = (znR (k m)).zero :=
  jac_red_val_lt 1 m (Nat.le_refl 1) hp M hM g ho hgen 1 1 (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.lt_succ_self 2)

/-- **ℓ = 2: J(1,1) = −(−1)^E in a finite field with |K^×| = 2E.** -/
theorem jac_quad {T : Type} (G : LibKumTower.FFData T) (E : Nat)
    (hU : (LibKumUnits.erase G.dec G.K.zero G.els).length = 2 * E) :
    LibJacFF.jac G E 1 1 = G.K.neg (pw G.K (G.K.neg G.K.one) E) := by
  rw [LibJacBinom.jac_val G 0 E hU 1 1 1 (Nat.succ_pos 0) (Nat.lt_succ_self 1)
    (Nat.lt_succ_self 1) rfl (Nat.le_refl 1), Nat.mul_one, LibFermat.C_self]
  show G.K.neg (G.K.mul (G.K.add G.K.one G.K.zero) _) = _; generalize pw G.K (G.K.neg G.K.one) E = u; lib_ring

end LibJacCong

#print axioms LibJacCong.jac_red_val
#print axioms LibJacCong.jac_red_val_lt
#print axioms LibJacCong.jac_cubic_high
#print axioms LibJacCong.jac_cubic_low
#print axioms LibJacCong.jac_quad

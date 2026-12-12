/-
  lib/JacRed.lean — T46 shared library (G1845–G1849): reduction of ℤ[ζ_ℓ]-valued Jacobi sums to 𝔽_p
  (p = k m + 1 prime, k m = ℓM, ℓ = n + 2, g a primitive root, ζ ↦ w = g^M).

    w_ord           w = g^M has order ℓ
    red_chiA        red_w(χ_a(x)) = (x^M)^a      (a > 0)
    jac_red         red_w(J(χ_a, χ_b)) = Σ_x (x^M)^a ((1 − x)^M)^b      (finite-field Jacobi sum, a, b > 0)
    jac_red_inv     ℓ ∤ a, a + b = ℓc ⇒ red_w(J(χ_a, χ_b)) = −(−1)^(Ma)
    jac_red_odd     ℓ odd ⇒ red_w(J(χ_a, χ_b)) = −1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacMore
import lib.IndChar
import lib.JacobiPhi
import lib.FpData
import lib.FpCount
import lib.FpSym

namespace LibJacRed
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibMod LibEulerCrit LibZp LibOrd
  LibHeckeHom

variable (n m : Nat) (hn : 1 ≤ n) (hp : Prime1 (k m)) (M : Nat) (hM : k m = (n + 2) * M)
  (g : ZN (k m)) (hg : g ≠ (znR (k m)).zero) (ho : IsOrd (toSemi (znR (k m))) g (k m))
  (hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x)

include hM ho in
theorem w_ord : pw (znR (k m)) (pw (znR (k m)) g M) (n + 2) = (znR (k m)).one ∧
    ∀ i, 0 < i → i < n + 2 → pw (znR (k m)) (pw (znR (k m)) g M) i ≠ (znR (k m)).one := by
  have hM0 : 0 < M := by
    cases M with
    | zero => exact Nat.noConfusion (hM : k m = 0)
    | succ e => exact Nat.succ_pos e
  refine ⟨?_, fun i hi hil e => ?_⟩
  · rw [← LibEuler.pw_mul_r, Nat.mul_comm, ← hM]; exact (LibPrimRoot.pw_eq _ g _).symm.trans ho.2.1
  · rw [← LibEuler.pw_mul_r] at e
    have hlt : M * i < k m := by
      rw [hM, Nat.mul_comm M i, Nat.mul_comm (n + 2) M, Nat.mul_comm M (n + 2)]
      exact LibEulerEll.lt_mul_r i (n + 2) hil M hM0
    have hpos : 0 < M * i := by
      cases i with
      | zero => exact absurd hi (Nat.lt_irrefl 0)
      | succ i' => exact Nat.lt_of_lt_of_le hM0 (Nat.le_add_left M (M * i'))
    exact ho.2.2 _ hpos hlt ((LibPrimRoot.pw_eq _ g _).trans e)

include hn hp hM ho hgen in
theorem red_chiA (a : Nat) (ha : 0 < a) (x : ZN (k m)) :
    redP (znR (k m)) n (pw (znR (k m)) g M) (LibIndChar.chiA n m a g x) = pw (znR (k m)) (pw (znR (k m)) x M) a := by
  let F := znR (k m)
  obtain ⟨hw, hwo⟩ := w_ord n m M hM g ho
  have hw1 : pw F g M ≠ F.one := LibFpSym.w_ne_one m n _ hwo
  have hh := redP_hom F (zp_noZD (k m) hp) n _ hw hw1
  have hM0 : 0 < M := by
    cases M with
    | zero => exact Nat.noConfusion (hM : k m = 0)
    | succ e => exact Nat.succ_pos e
  cases decZN (k m) x F.zero with
  | isTrue hx =>
    rw [hx, LibIndChar.chiA_zero, hh.1, show pw F F.zero M = F.zero from LibJacMore.zpow (LibFpData.fpData m hp) M hM0,
      show pw F F.zero a = F.zero from LibJacMore.zpow (LibFpData.fpData m hp) a ha]
  | isFalse hx =>
    rw [LibIndChar.chiA_val n m a g x hx, LibTracePow.red_tpow F n hn (zp_noZD (k m) hp) _ hw hw1]
    obtain ⟨e1, _⟩ := LibDLog.dlog_spec F g (k m) x (hgen x hx)
    generalize LibDLog.dlog F g (k m) x = d at e1
    rw [← e1, ← LibEuler.pw_mul_r, ← LibEuler.pw_mul_r, ← LibEuler.pw_mul_r, show M * (a * d) = d * M * a by lib_nat,
      show d * M * a = d * (M * a) by lib_nat]

include hn hp hM ho hgen in
/-- **Reduction of the ℤ[ζ_ℓ] Jacobi sum is the 𝔽_p Jacobi sum.** -/
theorem jac_red (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    redP (znR (k m)) n (pw (znR (k m)) g M)
      (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m a g) (LibIndChar.chiA n m b g))
      = LibJacFF.jac (LibFpData.fpData m hp) M a b := by
  let F := znR (k m)
  obtain ⟨hw, hwo⟩ := w_ord n m M hM g ho
  have hw1 : pw F g M ≠ F.one := LibFpSym.w_ne_one m n _ hwo
  rw [LibJacobiPhi.red_J F (phiR n) F (LibLegSum.allZN m) _ (redP_hom F (zp_noZD (k m) hp) n _ hw hw1)]
  unfold LibGaussJacobi.J LibJacFF.jac
  refine sum_ext (toSemi F) _ _ (fun x => ?_) (LibLegSum.allZN m)
  show F.mul (redP F n _ (LibIndChar.chiA n m a g x)) (redP F n _ (LibIndChar.chiA n m b g (F.add F.one (F.neg x)))) = _
  rw [red_chiA n m hn hp M hM g ho hgen a ha, red_chiA n m hn hp M hM g ho hgen b hb]; rfl

include hn hp hM ho hgen in
theorem jac_red_inv (a b c : Nat) (ha : ¬ ∃ d, a = (n + 2) * d) (hab : a + b = (n + 2) * c) :
    redP (znR (k m)) n (pw (znR (k m)) g M)
      (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m a g) (LibIndChar.chiA n m b g))
      = (znR (k m)).neg (pw (znR (k m)) (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) M) a) := by
  have ha0 : 0 < a := by
    cases a with
    | zero => exact absurd ⟨0, rfl⟩ ha
    | succ a' => exact Nat.succ_pos a'
  have hb0 : 0 < b := by
    cases b with
    | zero => exact absurd ⟨c, hab⟩ ha
    | succ b' => exact Nat.succ_pos b'
  rw [jac_red n m hn hp M hM g ho hgen a b ha0 hb0]
  exact LibJacFF.jac_inv (LibFpData.fpData m hp) n M (LibFpCount.fpU m n hp M hM) a b c ha hab

include hn hp hM ho hgen in
theorem jac_red_odd (r : Nat) (hr : n + 2 = 2 * r + 1) (a b c : Nat) (ha : ¬ ∃ d, a = (n + 2) * d)
    (hab : a + b = (n + 2) * c) :
    redP (znR (k m)) n (pw (znR (k m)) g M)
      (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m a g) (LibIndChar.chiA n m b g))
      = (znR (k m)).neg (znR (k m)).one := by
  rw [jac_red_inv n m hn hp M hM g ho hgen a b c ha hab,
    show pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) M = (znR (k m)).one from
      LibSymExp.sym_neg_one (LibFpData.fpData m hp) n M (LibFpCount.fpU m n hp M hM) r hr, LibFermat.pw_one]

end LibJacRed

#print axioms LibJacRed.w_ord
#print axioms LibJacRed.red_chiA
#print axioms LibJacRed.jac_red
#print axioms LibJacRed.jac_red_inv
#print axioms LibJacRed.jac_red_odd

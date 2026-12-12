/-
  lib/StickSet.lean — T46 shared library (G1865, G1867–G1869): which primes above p divide the cyclotomic Jacobi sum
  J(χ_a, χ_b) in ℤ[ζ_ℓ] (Stickelberger's factorization, prime by prime).
  (p = k m + 1 prime, k m = ℓM, ℓ = n + 2, g a primitive root, w = g^M, the primes above p are P_c = ker red_{w^c}.)

    chiA_shift     χ_(A + ℓu) = χ_A
    jac_shift      J(χ_(A+ℓu), χ_(B+ℓv)) = J(χ_A, χ_B)
    w_pow_ne       c·c′ = 1 + qℓ ⇒ w^c ≠ 1
    red_conj_gen   red_(w^c) J(χ_a, χ_b) = red_w J(χ_(ac), χ_(bc))
    jac_red_nz     0 < a < ℓ, b < ℓ, a + t = ℓ, t ≤ b ⇒ red_w J(χ_a, χ_b) ≠ 0
    stick_set      ac = A + ℓu, bc = B + ℓv, 0 < A, B < ℓ ⇒ (red_(w^c) J(χ_a, χ_b) = 0 ⇔ A + B < ℓ)
    stick_half     0 < c < ℓ invertible: red_(w^c) J(χ_1, χ_1) = 0 ⇔ 2c < ℓ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacSig
import lib.BinomModP

namespace LibStickSet
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibEulerCrit LibZp LibOrd

theorem le_dest {a b : Nat} (h : a ≤ b) : ∃ s, b = a + s := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s + 1, by rw [hs]; rfl⟩

variable (n m : Nat) (hn : 1 ≤ n)

include hn in
theorem t_ell : pw (phiR n) (tt LibInt.intR n) (n + 2) = (phiR n).one := by
  have h := tpow_ell n hn 1
  rw [show pw (phiR n) (tt LibInt.intR n) 1 = tt LibInt.intR n by
    show (phiR n).mul (phiR n).one (tt LibInt.intR n) = _; lib_ring] at h
  exact h

include hn in
/-- **χ_(A + ℓu) = χ_A.** -/
theorem chiA_shift (A u : Nat) (g x : ZN (k m)) :
    LibIndChar.chiA n m (A + (n + 2) * u) g x = LibIndChar.chiA n m A g x := by
  cases decZN (k m) x (znR (k m)).zero with
  | isTrue hx => rw [hx, LibIndChar.chiA_zero, LibIndChar.chiA_zero]
  | isFalse hx =>
    rw [LibIndChar.chiA_val n m _ g x hx, LibIndChar.chiA_val n m _ g x hx,
      show (A + (n + 2) * u) * LibDLog.dlog (znR (k m)) g (k m) x
        = A * LibDLog.dlog (znR (k m)) g (k m) x + (n + 2) * (u * LibDLog.dlog (znR (k m)) g (k m) x) by lib_nat,
      LibChebPow.pw_add, LibEuler.pw_mul_r (phiR n) (tt LibInt.intR n) (n + 2), t_ell n hn, LibFermat.pw_one]
    generalize pw (phiR n) (tt LibInt.intR n) (A * LibDLog.dlog (znR (k m)) g (k m) x) = X; lib_ring

include hn in
/-- **J(χ_(A+ℓu), χ_(B+ℓv)) = J(χ_A, χ_B).** -/
theorem jac_shift (A u B v : Nat) (g : ZN (k m)) :
    LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m (A + (n + 2) * u) g)
      (LibIndChar.chiA n m (B + (n + 2) * v) g)
      = LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m A g) (LibIndChar.chiA n m B g) := by
  unfold LibGaussJacobi.J
  exact sum_ext (toSemi (phiR n)) _ _ (fun x => by
    show (phiR n).mul (LibIndChar.chiA n m (A + (n + 2) * u) g x) (LibIndChar.chiA n m (B + (n + 2) * v) g _) = _
    rw [chiA_shift n m hn A u g x, chiA_shift n m hn B v g]) _

/-- **c·c′ = 1 + qℓ ⇒ w^c ≠ 1** (w of order ℓ). -/
theorem w_pow_ne {R : Type} (K : CRing R) (w : R) (hw : pw K w (n + 2) = K.one) (h1 : w ≠ K.one)
    (c c' q : Nat) (hcc : c * c' = 1 + q * (n + 2)) : pw K w c ≠ K.one := fun e => h1 (by
  have e1 : pw K w (c * c') = K.one := by rw [LibEuler.pw_mul_r, e]; exact LibFermat.pw_one K c'
  rw [hcc, LibChebPow.pw_add, show q * (n + 2) = (n + 2) * q by lib_nat, LibEuler.pw_mul_r, hw, LibFermat.pw_one] at e1
  rw [← e1]; show w = K.mul (K.mul K.one w) K.one; lib_ring)

variable (hp : Prime1 (k m)) (M : Nat) (hM : k m = (n + 2) * M)
  (g : ZN (k m)) (ho : IsOrd (toSemi (znR (k m))) g (k m))
  (hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x)

include hn hp hM ho in
/-- **red_(w^c) J(χ_a, χ_b) = red_w J(χ_(ac), χ_(bc)).** -/
theorem red_conj_gen (c c' q : Nat) (hcc : c * c' = 1 + q * (n + 2)) (a b : Nat) :
    redP (znR (k m)) n (pw (znR (k m)) (pw (znR (k m)) g M) c)
      (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m a g) (LibIndChar.chiA n m b g))
      = redP (znR (k m)) n (pw (znR (k m)) g M)
      (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m (a * c) g) (LibIndChar.chiA n m (b * c) g)) := by
  have hw := LibJacRed.w_ord n m M hM g ho
  have h1 : pw (znR (k m)) g M ≠ (znR (k m)).one := fun e => hw.2 1 (Nat.succ_pos 0)
    (Nat.succ_lt_succ (Nat.succ_pos n))
    ((show pw (znR (k m)) (pw (znR (k m)) g M) 1 = pw (znR (k m)) g M by
      show (znR (k m)).mul (znR (k m)).one (pw (znR (k m)) g M) = _; generalize pw (znR (k m)) g M = w; lib_ring).trans e)
  rw [← LibJacSig.jac_sig n m hn c c' q hcc a b g]
  exact (red_sig (znR (k m)) (zp_noZD (k m) hp) n hn c c' q hcc _ hw.1 h1
    (w_pow_ne n (znR (k m)) _ hw.1 h1 c c' q hcc) _).symm

include hn hp hM ho hgen in
/-- **red_w J(χ_a, χ_b) ≠ 0 when a + b ≥ ℓ.** -/
theorem jac_red_nz (a b t : Nat) (ha : 0 < a) (ha' : a < n + 2) (hb : b < n + 2) (hat : a + t = n + 2) (s : Nat) (hbt : b = t + s) :
    redP (znR (k m)) n (pw (znR (k m)) g M)
      (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m a g) (LibIndChar.chiA n m b g))
      ≠ (znR (k m)).zero := fun h0 => by
  have htb : t ≤ b := by rw [hbt]; exact Nat.le_add_right t s
  rw [LibJacCong.jac_red_val n m hn hp M hM g ho hgen a b t ha ha' hb hat htb] at h0
  have hK := zp_noZD (k m) hp
  have h10 := LibFpData.one_ne m
  have hch : castN (znR (k m)) (k m + 1) = (znR (k m)).zero := LibFFInst.castN_p_zero m
  have hx : (znR (k m)).mul (castN (znR (k m)) (LibBinom.C (M * b) (M * t)))
      (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (M * t)) = (znR (k m)).zero := by
    rw [show (znR (k m)).mul (castN (znR (k m)) (LibBinom.C (M * b) (M * t)))
        (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (M * t))
        = (znR (k m)).neg ((znR (k m)).neg ((znR (k m)).mul (castN (znR (k m)) (LibBinom.C (M * b) (M * t)))
          (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (M * t)))) by
      generalize (znR (k m)).mul _ _ = u; lib_ring, h0]
    lib_ring
  have hle : M * t + M * s ≤ k m := by
    rw [hM, show M * t + M * s = M * b by rw [hbt]; lib_nat, show (n + 2) * M = M * (n + 2) by lib_nat]
    exact Nat.mul_le_mul_left M (Nat.le_of_lt hb)
  have hC : castN (znR (k m)) (LibBinom.C (M * b) (M * t)) ≠ (znR (k m)).zero := by
    rw [show M * b = M * t + M * s by rw [hbt]; lib_nat]
    exact LibBinomModP.binom_ne_p (znR (k m)) hK h10 (k m) hp hch (M * t) (M * s) hle
  have hS : ∀ j, pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) j ≠ (znR (k m)).zero := fun j e => by
    have e2 : (znR (k m)).mul (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) j)
        (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) j) = (znR (k m)).one := by
      rw [← LibEuler.mul_pw_r (znR (k m)), show (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).neg (znR (k m)).one)
        = (znR (k m)).one by lib_ring]
      exact LibFermat.pw_one _ j
    rw [e] at e2
    exact h10 (e2.symm.trans (by lib_ring))
  cases hK _ _ hx with
  | inl h => exact hC h
  | inr h => exact hS _ h

include hn hp hM ho hgen in
/-- **P_c ∣ J(χ_a, χ_b) ⇔ ⟨ac⟩ + ⟨bc⟩ < ℓ.** -/
theorem stick_set (c c' q : Nat) (hcc : c * c' = 1 + q * (n + 2)) (a b A B u v : Nat)
    (hA : a * c = A + (n + 2) * u) (hB : b * c = B + (n + 2) * v)
    (hA0 : 0 < A) (hA1 : A < n + 2) (hB0 : 0 < B) (hB1 : B < n + 2) :
    redP (znR (k m)) n (pw (znR (k m)) (pw (znR (k m)) g M) c)
      (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m a g) (LibIndChar.chiA n m b g))
      = (znR (k m)).zero ↔ A + B < n + 2 := by
  rw [red_conj_gen n m hn hp M hM g ho c c' q hcc a b, hA, hB, jac_shift n m hn A u B v g]
  refine ⟨fun h0 => ?_, fun hlt => LibJacCong.jac_red_val_lt n m hn hp M hM g ho hgen A B hA0 hB0 hlt⟩
  cases Nat.lt_or_ge (A + B) (n + 2) with
  | inl hlt => exact hlt
  | inr hge =>
    obtain ⟨t, ht⟩ := le_dest (Nat.le_of_lt hA1)
    have hat : A + t = n + 2 := ht.symm
    obtain ⟨s, hs⟩ := le_dest hge
    rw [← hat, Nat.add_assoc] at hs
    have hs' : B = t + s := LibJacBinom.add_cancel_l A B (t + s) hs
    exact absurd h0 (jac_red_nz n m hn hp M hM g ho hgen A B t hA0 hA1 hB1 hat s hs')

include hn hp hM ho hgen in
/-- **P_c ∣ J(χ_1, χ_1) ⇔ 2c < ℓ.** -/
theorem stick_half (c c' q : Nat) (hcc : c * c' = 1 + q * (n + 2)) (hc0 : 0 < c) (hc1 : c < n + 2) :
    redP (znR (k m)) n (pw (znR (k m)) (pw (znR (k m)) g M) c)
      (LibGaussJacobi.J (znR (k m)) (phiR n) (LibLegSum.allZN m) (LibIndChar.chiA n m 1 g) (LibIndChar.chiA n m 1 g))
      = (znR (k m)).zero ↔ c + c < n + 2 :=
  stick_set n m hn hp M hM g ho hgen c c' q hcc 1 1 c c 0 0 (by lib_nat) (by lib_nat) hc0 hc1 hc0 hc1

end LibStickSet

#print axioms LibStickSet.le_dest
#print axioms LibStickSet.t_ell
#print axioms LibStickSet.chiA_shift
#print axioms LibStickSet.jac_shift
#print axioms LibStickSet.w_pow_ne
#print axioms LibStickSet.red_conj_gen
#print axioms LibStickSet.jac_red_nz
#print axioms LibStickSet.stick_set
#print axioms LibStickSet.stick_half

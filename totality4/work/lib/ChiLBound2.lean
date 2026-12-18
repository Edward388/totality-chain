/-
  lib/ChiLBound2.lean — T46 shared library: residue-class series and Euler tails of SU(2)/GL2 characters under the
  Ramanujan–Deligne hypothesis.
    sym2_bnd    d, X ≥ 0, t^2 ≤ 4d, r = d X ≤ 1  ⇒  |(1 − r)^2 Σ_(k<n) chi_(2k)(t, d) X^k| ≤ 1 + r
    res_bnd     σ, X ≥ 0, |t| ≤ 2σ, r = σ^j X ≤ 1  ⇒  |(1 − r)^2 Σ_(k<n) chi_(jk+i)(t, σ^2) X^k| ≤ σ^i ((i + 1)(1 − r) + j r)
    sym3_bnd    j = 3, i = 0:  ≤ 1 + 2r
    euler_dl    |E(s) Σ_(k≤n) chi_k s^k − 1| ≤ (n + 2) r^(n+1) + (n + 1) r^(n+2)  with r = σ s   (E = 1 − t s + σ^2 s^2)
    qsym2_bnd, qeuler_dl   over Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiLBound

namespace LibChiLBound2
open DetChain YMChain LibORingBnd LibORingGeo LibORingMom LibORingMom2 LibRing LibChiStepJ LibChiRamanujan LibChiRamLin

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- generic: |x_k| ≤ (a + b k) r^k, a, b ≥ 0, 0 ≤ r ≤ 1  ⇒  |(1 − r)^2 Σ x_k| ≤ a (1 − r) + b r. -/
theorem lin_dom (a b r : R) (x : Nat → R) (ha : O.le K.zero a) (hb : O.le K.zero b) (h0 : O.le K.zero r) (h1 : O.le r K.one)
    (h01 : O.le K.zero K.one) (h : ∀ k, Bnd K O (K.add (K.mul a (LibRing.pw K r k)) (K.mul b (LibORingMom.mt K r k))) (x k)) (n : Nat) :
    Bnd K O (K.add (K.mul a (om K r)) (K.mul b r)) (K.mul (K.mul (om K r) (om K r)) (sN K x n)) := by
  have hsum := bnd_sN K O _ _ h (O.le_refl K.zero) n
  have e := LibSatoTateExp.sN_add K (fun k => K.mul a (LibRing.pw K r k)) (fun k => K.mul b (LibORingMom.mt K r k)) n
  have e1 := (LibSatoTateExp.sN_mul_r K (fun k => LibRing.pw K r k) a n).symm
  have e2 := (LibSatoTateExp.sN_mul_r K (LibORingMom.mt K r) b n).symm
  have hsum' : Bnd K O (K.add (K.mul (sN K (fun k => LibRing.pw K r k) n) a) (K.mul (sN K (LibORingMom.mt K r) n) b)) (sN K x n) := by
    have c1 : sN K (fun k => K.mul a (LibRing.pw K r k)) n = sN K (fun k => K.mul (LibRing.pw K r k) a) n :=
      LibSatoTateExp.sN_congr K _ _ (fun k => by lib_ring) n
    have c2 : sN K (fun k => K.mul b (LibORingMom.mt K r k)) n = sN K (fun k => K.mul (LibORingMom.mt K r k) b) n :=
      LibSatoTateExp.sN_congr K _ _ (fun k => by lib_ring) n
    have hs2 : Bnd K O (K.add (sN K (fun k => K.mul a (LibRing.pw K r k)) n) (sN K (fun k => K.mul b (LibORingMom.mt K r k)) n)) (sN K x n) := by
      rw [← e]; exact hsum
    rw [c1, c2, e1, e2] at hs2; exact hs2
  have ho := om_nn K O r h1
  have hsc := bnd_scale K O (O.mul_nonneg _ _ ho ho) hsum'
  refine bnd_mono K O ?_ hsc
  have g := (geo_bound K O r h0 h1 h01 n).2
  have m := (mom_bound K O r h0 h1 h01 n).2
  have g' := O.mul_le_mul_right _ _ _ (O.mul_le_mul_right _ _ _ g ho) ha
  have m' := O.mul_le_mul_right _ _ _ m hb
  exact le_congr K O (by unfold om; lib_ring) (by unfold om; lib_ring) (O.add_le_add _ _ _ _ g' m')

/-- **Sym^2 series under the Deligne bound.** -/
theorem sym2_bnd (t d X : R) (h : O.le (K.mul t t) (K.add (K.add d d) (K.add d d))) (hd : O.le K.zero d) (hX : O.le K.zero X)
    (hr : O.le (K.mul d X) K.one) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add K.one (K.mul d X))
      (K.mul (K.mul (om K (K.mul d X)) (om K (K.mul d X))) (sN K (LibRSChiSq.ws K (fun k => LibSU2Char.chi K t d (2 * k)) X) n)) := by
  have hk : ∀ k, Bnd K O (K.add (K.mul K.one (LibRing.pw K (K.mul d X) k)) (K.mul (K.add K.one K.one) (LibORingMom.mt K (K.mul d X) k)))
      (LibRSChiSq.ws K (fun k => LibSU2Char.chi K t d (2 * k)) X k) := by
    intro k
    have h1 := bnd_scale K O (pow_nn K O X hX h01 k) (even_bnd K O t d h hd h01 k)
    have e1 : K.mul (LibRing.pw K X k) (LibSU2Char.chi K t d (2 * k)) = LibRSChiSq.ws K (fun k => LibSU2Char.chi K t d (2 * k)) X k := by
      show _ = K.mul (LibSU2Char.chi K t d (2 * k)) (LibRing.pw K X k); lib_ring
    have e2 : K.mul (LibRing.pw K X k) (K.mul (castN K (2 * k + 1)) (LibRing.pw K d k))
        = K.add (K.mul K.one (LibRing.pw K (K.mul d X) k)) (K.mul (K.add K.one K.one) (LibORingMom.mt K (K.mul d X) k)) := by
      unfold LibORingMom.mt; rw [LibORingRecGeo.pw_mul, show 2 * k + 1 = (k + k) + 1 by lib_nat]
      show K.mul (LibRing.pw K X k) (K.mul (K.add K.one (castN K (k + k))) (LibRing.pw K d k)) = _
      rw [LibORingShift.castN_add' K k k]
      generalize LibRing.pw K X k = P; generalize LibRing.pw K d k = D; generalize castN K k = c
      lib_ring
    rw [e1, e2] at h1; exact h1
  have hd' := lin_dom K O K.one (K.add K.one K.one) (K.mul d X) _ h01 (le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h01 h01))
    (O.mul_nonneg _ _ hd hX) hr h01 hk n
  have e : K.add (K.mul K.one (om K (K.mul d X))) (K.mul (K.add K.one K.one) (K.mul d X)) = K.add K.one (K.mul d X) := by
    unfold om; lib_ring
  rw [e] at hd'; exact hd'

/-- **Residue-class series under the Deligne bound.** -/
theorem res_bnd (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t X : R) (j i : Nat) (hσ : O.le K.zero σ)
    (ht : Bnd K O (K.add σ σ) t) (hX : O.le K.zero X) (hr : O.le (K.mul (LibRing.pw K σ j) X) K.one)
    (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add (K.mul (K.mul (LibRing.pw K σ i) (castN K (i + 1))) (om K (K.mul (LibRing.pw K σ j) X)))
        (K.mul (K.mul (LibRing.pw K σ i) (castN K j)) (K.mul (LibRing.pw K σ j) X)))
      (K.mul (K.mul (om K (K.mul (LibRing.pw K σ j) X)) (om K (K.mul (LibRing.pw K σ j) X)))
        (sN K (LibRSChiSq.ws K (fun k => LibSU2Char.chi K t (K.mul σ σ) (j * k + i)) X) n)) := by
  have hpj := pow_nn K O σ hσ h01 j
  have hpi := pow_nn K O σ hσ h01 i
  have hk : ∀ k, Bnd K O (K.add (K.mul (K.mul (LibRing.pw K σ i) (castN K (i + 1))) (LibRing.pw K (K.mul (LibRing.pw K σ j) X) k))
      (K.mul (K.mul (LibRing.pw K σ i) (castN K j)) (LibORingMom.mt K (K.mul (LibRing.pw K σ j) X) k)))
      (LibRSChiSq.ws K (fun k => LibSU2Char.chi K t (K.mul σ σ) (j * k + i)) X k) := by
    intro k
    have h1 := bnd_scale K O (pow_nn K O X hX h01 k) (ram_lin K O hdec σ t hσ ht h01 (j * k + i))
    have e1 : K.mul (LibRing.pw K X k) (LibSU2Char.chi K t (K.mul σ σ) (j * k + i))
        = LibRSChiSq.ws K (fun k => LibSU2Char.chi K t (K.mul σ σ) (j * k + i)) X k := by
      show _ = K.mul (LibSU2Char.chi K t (K.mul σ σ) (j * k + i)) (LibRing.pw K X k); lib_ring
    have pj : LibRing.pw K σ (j * k + i) = K.mul (LibRing.pw K (LibRing.pw K σ j) k) (LibRing.pw K σ i) := by
      rw [LibORingShift.pw_add']
      have : ∀ k, LibRing.pw K σ (j * k) = LibRing.pw K (LibRing.pw K σ j) k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          show LibRing.pw K σ (j * k + j) = K.mul (LibRing.pw K (LibRing.pw K σ j) k) (LibRing.pw K σ j)
          rw [LibORingShift.pw_add', ih]
      rw [this]
    have e2 : K.mul (LibRing.pw K X k) (K.mul (castN K (j * k + i + 1)) (LibRing.pw K σ (j * k + i)))
        = K.add (K.mul (K.mul (LibRing.pw K σ i) (castN K (i + 1))) (LibRing.pw K (K.mul (LibRing.pw K σ j) X) k))
          (K.mul (K.mul (LibRing.pw K σ i) (castN K j)) (LibORingMom.mt K (K.mul (LibRing.pw K σ j) X) k)) := by
      unfold LibORingMom.mt; rw [pj, LibORingRecGeo.pw_mul, show j * k + i + 1 = j * k + (i + 1) by lib_nat,
        LibORingShift.castN_add' K (j * k) (i + 1)]
      have cm : ∀ k, castN K (j * k) = K.mul (castN K j) (castN K k) := by
        intro k; induction k with
        | zero => show K.zero = K.mul (castN K j) K.zero; lib_ring
        | succ k ih =>
          show castN K (j * k + j) = K.mul (castN K j) (K.add K.one (castN K k))
          rw [LibORingShift.castN_add' K (j * k) j, ih]; lib_ring
      rw [cm]; lib_ring
    rw [e1, e2] at h1; exact h1
  exact lin_dom K O _ _ (K.mul (LibRing.pw K σ j) X) _ (O.mul_nonneg _ _ hpi (LibORingMom.cast_nn K O h01 (i + 1)))
    (O.mul_nonneg _ _ hpi (LibORingMom.cast_nn K O h01 j)) (O.mul_nonneg _ _ hpj hX) hr h01 hk n

/-- **Sym^3 residue class (j = 3, i = 0).** -/
theorem sym3_bnd (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t X : R) (hσ : O.le K.zero σ)
    (ht : Bnd K O (K.add σ σ) t) (hX : O.le K.zero X) (hr : O.le (K.mul (LibRing.pw K σ 3) X) K.one)
    (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add K.one (K.add (K.mul (LibRing.pw K σ 3) X) (K.mul (LibRing.pw K σ 3) X)))
      (K.mul (K.mul (om K (K.mul (LibRing.pw K σ 3) X)) (om K (K.mul (LibRing.pw K σ 3) X)))
        (sN K (LibRSChiSq.ws K (fun k => LibSU2Char.chi K t (K.mul σ σ) (3 * k + 0)) X) n)) := by
  have h := res_bnd K O hdec σ t X 3 0 hσ ht hX hr h01 n
  have e : K.add (K.mul (K.mul (LibRing.pw K σ 0) (castN K (0 + 1))) (om K (K.mul (LibRing.pw K σ 3) X)))
      (K.mul (K.mul (LibRing.pw K σ 0) (castN K 3)) (K.mul (LibRing.pw K σ 3) X))
      = K.add K.one (K.add (K.mul (LibRing.pw K σ 3) X) (K.mul (LibRing.pw K σ 3) X)) := by
    show K.add (K.mul (K.mul K.one (K.add K.one K.zero)) (K.add K.one (K.neg (K.mul (LibRing.pw K σ 3) X))))
      (K.mul (K.mul K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) (K.mul (LibRing.pw K σ 3) X)) = _
    lib_ring
  rw [e] at h; exact h

/-- **Euler tail under the Deligne bound.** -/
theorem euler_dl (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t s : R) (hσ : O.le K.zero σ) (ht : Bnd K O (K.add σ σ) t)
    (hs : O.le K.zero s) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add (K.mul (castN K (n + 2)) (LibRing.pw K (K.mul σ s) (n + 1))) (K.mul (castN K (n + 1)) (LibRing.pw K (K.mul σ s) (n + 2))))
      (K.add (K.mul (LibChiEuler.E K t (K.mul σ σ) s) (sN K (LibChiEuler.cs K t (K.mul σ σ) s) (n + 1))) (K.neg K.one)) := by
  rw [LibChiEuler.chi_euler]
  have g1 := bnd_scale K O (pow_nn K O s hs h01 (n + 1)) (ram_lin K O hdec σ t hσ ht h01 (n + 1))
  have g0 := bnd_scale K O (O.mul_nonneg _ _ hσ hσ) (bnd_scale K O (pow_nn K O s hs h01 (n + 2)) (ram_lin K O hdec σ t hσ ht h01 n))
  have h := bnd_add K O (bnd_neg K O g1) g0
  have e1 : K.add (K.mul (LibRing.pw K s (n + 1)) (K.mul (castN K (n + 1 + 1)) (LibRing.pw K σ (n + 1))))
      (K.mul (K.mul σ σ) (K.mul (LibRing.pw K s (n + 2)) (K.mul (castN K (n + 1)) (LibRing.pw K σ n))))
      = K.add (K.mul (castN K (n + 2)) (LibRing.pw K (K.mul σ s) (n + 1))) (K.mul (castN K (n + 1)) (LibRing.pw K (K.mul σ s) (n + 2))) := by
    rw [LibORingRecGeo.pw_mul, LibORingRecGeo.pw_mul]
    show K.add (K.mul (K.mul (LibRing.pw K s n) s) (K.mul (K.add K.one (castN K (n + 1))) (K.mul (LibRing.pw K σ n) σ)))
        (K.mul (K.mul σ σ) (K.mul (K.mul (K.mul (LibRing.pw K s n) s) s) (K.mul (castN K (n + 1)) (LibRing.pw K σ n))))
      = K.add (K.mul (K.add K.one (castN K (n + 1))) (K.mul (K.mul (LibRing.pw K σ n) σ) (K.mul (LibRing.pw K s n) s)))
          (K.mul (castN K (n + 1)) (K.mul (K.mul (K.mul (LibRing.pw K σ n) σ) σ) (K.mul (K.mul (LibRing.pw K s n) s) s)))
    generalize LibRing.pw K s n = P; generalize LibRing.pw K σ n = S; generalize castN K (n + 1) = c
    lib_ring
  have e2 : K.add (K.neg (K.mul (LibRing.pw K s (n + 1)) (LibSU2Char.chi K t (K.mul σ σ) (n + 1))))
      (K.mul (K.mul σ σ) (K.mul (LibRing.pw K s (n + 2)) (LibSU2Char.chi K t (K.mul σ σ) n)))
      = K.add (K.add (K.add K.one (K.neg (K.mul (LibSU2Char.chi K t (K.mul σ σ) (n + 1)) (LibRing.pw K s (n + 1)))))
          (K.mul (K.mul σ σ) (K.mul (LibSU2Char.chi K t (K.mul σ σ) n) (LibRing.pw K s (n + 2))))) (K.neg K.one) := by
    lib_ring
  rw [e1, e2] at h; exact h
end

open LibRat LibRatORing in
theorem qeuler_dl (σ t s : Q) (hσ : ratO.le ratR.zero σ) (ht : Bnd ratR ratO (ratR.add σ σ) t) (hs : ratO.le ratR.zero s) (n : Nat) :
    Bnd ratR ratO (ratR.add (ratR.mul (castN ratR (n + 2)) (LibRing.pw ratR (ratR.mul σ s) (n + 1)))
        (ratR.mul (castN ratR (n + 1)) (LibRing.pw ratR (ratR.mul σ s) (n + 2))))
      (ratR.add (ratR.mul (LibChiEuler.E ratR t (ratR.mul σ σ) s) (sN ratR (LibChiEuler.cs ratR t (ratR.mul σ σ) s) (n + 1))) (ratR.neg ratR.one)) :=
  euler_dl ratR ratO rat_dec σ t s hσ ht hs LibQBnd.q01 n

open LibRat LibRatORing in
theorem qsym2_bnd (t d X : Q) (h : ratO.le (ratR.mul t t) (ratR.add (ratR.add d d) (ratR.add d d))) (hd : ratO.le ratR.zero d)
    (hX : ratO.le ratR.zero X) (hr : ratO.le (ratR.mul d X) ratR.one) (n : Nat) :
    Bnd ratR ratO (ratR.add ratR.one (ratR.mul d X))
      (ratR.mul (ratR.mul (om ratR (ratR.mul d X)) (om ratR (ratR.mul d X))) (sN ratR (LibRSChiSq.ws ratR (fun k => LibSU2Char.chi ratR t d (2 * k)) X) n)) :=
  sym2_bnd ratR ratO t d X h hd hX hr LibQBnd.q01 n

end LibChiLBound2

#print axioms LibChiLBound2.lin_dom
#print axioms LibChiLBound2.sym2_bnd
#print axioms LibChiLBound2.res_bnd
#print axioms LibChiLBound2.sym3_bnd
#print axioms LibChiLBound2.qsym2_bnd
#print axioms LibChiLBound2.euler_dl
#print axioms LibChiLBound2.qeuler_dl

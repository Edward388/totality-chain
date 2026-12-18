/-
  lib/ChiRamLin.lean — T46 shared library: the linear Ramanujan-type bounds for SU(2)/GL2 characters, in an ordered ring
  where equality with zero is decidable (as for the rationals, LibRatORing.rat_dec).
    abs_of_sq     (∀ a, a = 0 ∨ a ≠ 0), 0 ≤ y, x^2 ≤ y^2  ⇒  |x| ≤ y
    disc_of_bnd   |t| ≤ 2σ  ⇒  t^2 ≤ 4 σ^2
    ram_lin       σ ≥ 0, |t| ≤ 2σ  ⇒  |chi_n(t, σ^2)| ≤ (n + 1) σ^n
    pa_lin        σ ≥ 0, |t| ≤ 2σ  ⇒  |p_(n+1)(t, σ^2)| ≤ 2 σ^(n+1)
    qram_lin, qpa_lin   the same over Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiRamanujan

namespace LibChiRamLin
open DetChain YMChain LibORingBnd LibORingGeo LibRing LibChiStepJ LibChiPell LibChiRamanujan

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem up_of_sq (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) {x y : R} (hy : O.le K.zero y)
    (h : O.le (K.mul x x) (K.mul y y)) : O.le x y := by
  cases O.le_total x y with
  | inl hxy => exact hxy
  | inr hyx =>
    have hz : O.le K.zero (K.add x (K.neg y)) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hyx (O.le_refl (K.neg y)))
    have hx : O.le K.zero x := O.le_trans _ _ _ hy hyx
    have hs : O.le K.zero (K.add x y) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)
    have p1 : O.le K.zero (K.mul (K.add x y) (K.add x (K.neg y))) := O.mul_nonneg _ _ hs hz
    have p2 : O.le (K.mul (K.add x y) (K.add x (K.neg y))) K.zero :=
      le_congr K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h (O.le_refl (K.neg (K.mul y y))))
    have e0 : K.mul (K.add x y) (K.add x (K.neg y)) = K.zero := O.le_antisymm _ _ p2 p1
    cases hdec (K.add x y) with
    | inl hxy0 =>
      have ex : x = K.neg y := by
        have : K.add (K.add x y) (K.neg y) = K.add K.zero (K.neg y) := by rw [hxy0]
        exact (show x = K.add (K.add x y) (K.neg y) from by lib_ring).trans (this.trans (by lib_ring))
      rw [ex]
      exact O.le_trans _ _ _ (le_congr K O rfl (by lib_ring) (le_neg K O hy)) hy
    | inr hne =>
      have hz0 : K.add x (K.neg y) = K.zero := O.pos_mul_eq_zero _ _ hs hne e0
      have ex : x = y := by
        have : K.add (K.add x (K.neg y)) y = K.add K.zero y := by rw [hz0]
        exact (show x = K.add (K.add x (K.neg y)) y from by lib_ring).trans (this.trans (by lib_ring))
      rw [ex]; exact O.le_refl y

/-- **|x| ≤ y from x^2 ≤ y^2.** -/
theorem abs_of_sq (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) {x y : R} (hy : O.le K.zero y)
    (h : O.le (K.mul x x) (K.mul y y)) : Bnd K O y x := by
  refine ⟨?_, up_of_sq K O hdec hy h⟩
  have h' : O.le (K.mul (K.neg x) (K.neg x)) (K.mul y y) := le_congr K O (by lib_ring) rfl h
  have u := up_of_sq K O hdec hy h'
  exact le_congr K O rfl (by lib_ring) (le_neg K O u)

theorem disc_of_bnd {σ t : R} (ht : Bnd K O (K.add σ σ) t) :
    O.le (K.mul t t) (K.add (K.add (K.mul σ σ) (K.mul σ σ)) (K.add (K.mul σ σ) (K.mul σ σ))) :=
  le_congr K O rfl (by lib_ring) (bnd_mul K O ht ht).2

/-- **|chi_n(t, σ^2)| ≤ (n + 1) σ^n.** -/
theorem ram_lin (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t : R) (hσ : O.le K.zero σ) (ht : Bnd K O (K.add σ σ) t)
    (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.mul (castN K (n + 1)) (LibRing.pw K σ n)) (LibSU2Char.chi K t (K.mul σ σ) n) := by
  have hs := ram_sq K O t (K.mul σ σ) (disc_of_bnd K O ht) (O.mul_nonneg _ _ hσ hσ) h01 n
  have hy : O.le K.zero (K.mul (castN K (n + 1)) (LibRing.pw K σ n)) :=
    O.mul_nonneg _ _ (LibORingMom.cast_nn K O h01 (n + 1)) (pow_nn K O σ hσ h01 n)
  refine abs_of_sq K O hdec hy (le_congr K O rfl ?_ hs)
  rw [LibORingRecGeo.pw_mul]; lib_ring

/-- **|p_(n+1)(t, σ^2)| ≤ 2 σ^(n+1).** -/
theorem pa_lin (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (σ t : R) (hσ : O.le K.zero σ) (ht : Bnd K O (K.add σ σ) t)
    (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (K.add (LibRing.pw K σ (n + 1)) (LibRing.pw K σ (n + 1))) (pa K t (K.mul σ σ) (n + 1)) := by
  have hs := pell_le K O t (K.mul σ σ) (disc_of_bnd K O ht) n
  have hp := pow_nn K O σ hσ h01 (n + 1)
  have hy : O.le K.zero (K.add (LibRing.pw K σ (n + 1)) (LibRing.pw K σ (n + 1))) :=
    le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hp hp)
  refine abs_of_sq K O hdec hy (le_congr K O rfl ?_ hs)
  rw [LibORingRecGeo.pw_mul]; lib_ring
end

open LibRat LibRatORing in
theorem qram_lin (σ t : Q) (hσ : ratO.le ratR.zero σ) (ht : Bnd ratR ratO (ratR.add σ σ) t) (n : Nat) :
    Bnd ratR ratO (ratR.mul (castN ratR (n + 1)) (LibRing.pw ratR σ n)) (LibSU2Char.chi ratR t (ratR.mul σ σ) n) :=
  ram_lin ratR ratO rat_dec σ t hσ ht LibQBnd.q01 n

open LibRat LibRatORing in
theorem qpa_lin (σ t : Q) (hσ : ratO.le ratR.zero σ) (ht : Bnd ratR ratO (ratR.add σ σ) t) (n : Nat) :
    Bnd ratR ratO (ratR.add (LibRing.pw ratR σ (n + 1)) (LibRing.pw ratR σ (n + 1))) (pa ratR t (ratR.mul σ σ) (n + 1)) :=
  pa_lin ratR ratO rat_dec σ t hσ ht LibQBnd.q01 n

end LibChiRamLin

#print axioms LibChiRamLin.up_of_sq
#print axioms LibChiRamLin.abs_of_sq
#print axioms LibChiRamLin.disc_of_bnd
#print axioms LibChiRamLin.ram_lin
#print axioms LibChiRamLin.pa_lin
#print axioms LibChiRamLin.qram_lin
#print axioms LibChiRamLin.qpa_lin

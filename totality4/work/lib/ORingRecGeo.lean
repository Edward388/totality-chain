/-
  lib/ORingRecGeo.lean — T46 shared library: geometric bounds for three-term recurrences (lib/ORingRec3) and
  SU(2)/GL2 character generating sums.
    maj_geo       A, B ≥ 0, ρ ≥ 0, Aρ + B ≤ ρ^2, y0 ≥ 0, y1 ≤ ρ y0  ⇒  maj n ≤ y0 ρ^n
    rec_geo       x_(n+2) = a x_(n+1) + b x_n, |a| ≤ A, |b| ≤ B, |x_0| ≤ y0, |x_1| ≤ y1  ⇒  |x_n| ≤ y0 ρ^n
    chi_geo       |t| ≤ T ≤ ρ, |d| ≤ D, Tρ + D ≤ ρ^2  ⇒  |chi_n(t, d)| ≤ ρ^n
    chi_gen       moreover 0 ≤ s, ρ s ≤ 1  ⇒  |(1 − ρ s) Σ_(k<n) chi_k s^k| ≤ 1
    qchi_52       over Q: |t| ≤ 2, |d| ≤ 1  ⇒  |chi_n(t, d)| ≤ (5/2)^n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ORingRec3

namespace LibORingRecGeo
open DetChain YMChain LibORingBnd LibORingBnd2 LibORingGeo LibORingRec3 LibRing

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem maj_geo2 (A B y0 y1 ρ : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (hρ : O.le K.zero ρ)
    (hq : O.le (K.add (K.mul A ρ) B) (K.mul ρ ρ)) (h0 : O.le K.zero y0) (h1 : O.le y1 (K.mul y0 ρ))
    (h01 : O.le K.zero K.one) :
    ∀ n, And (O.le (maj K A B y0 y1 n) (K.mul y0 (LibRing.pw K ρ n)))
      (O.le (maj K A B y0 y1 (n + 1)) (K.mul y0 (LibRing.pw K ρ (n + 1))))
  | 0 => ⟨le_congr K O rfl (by show y0 = K.mul y0 K.one; lib_ring) (O.le_refl y0),
          le_congr K O rfl (by show K.mul y0 ρ = K.mul y0 (K.mul K.one ρ); lib_ring) h1⟩
  | n + 1 => by
    have ih := maj_geo2 A B y0 y1 ρ hA hB hρ hq h0 h1 h01 n
    refine ⟨ih.2, ?_⟩
    show O.le (maj K A B y0 y1 (n + 2)) (K.mul y0 (K.mul (K.mul (LibRing.pw K ρ n) ρ) ρ))
    rw [maj_rec]
    have u1 : O.le (K.mul (maj K A B y0 y1 (n + 1)) A) (K.mul (K.mul y0 (LibRing.pw K ρ (n + 1))) A) :=
      O.mul_le_mul_right _ _ _ ih.2 hA
    have u2 : O.le (K.mul (maj K A B y0 y1 n) B) (K.mul (K.mul y0 (LibRing.pw K ρ n)) B) :=
      O.mul_le_mul_right _ _ _ ih.1 hB
    have hy : O.le K.zero (K.mul y0 (LibRing.pw K ρ n)) := O.mul_nonneg _ _ h0 (pow_nn K O ρ hρ h01 n)
    have u3 : O.le (K.mul (K.add (K.mul A ρ) B) (K.mul y0 (LibRing.pw K ρ n))) (K.mul (K.mul ρ ρ) (K.mul y0 (LibRing.pw K ρ n))) :=
      O.mul_le_mul_right _ _ _ hq hy
    have u := O.le_trans _ _ _ (O.add_le_add _ _ _ _ u1 u2)
      (le_congr K O (by show _ = K.add (K.mul (K.mul y0 (K.mul (LibRing.pw K ρ n) ρ)) A) (K.mul (K.mul y0 (LibRing.pw K ρ n)) B); lib_ring) rfl u3)
    exact le_congr K O (by lib_ring) (by lib_ring) u

theorem maj_geo (A B y0 y1 ρ : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (hρ : O.le K.zero ρ)
    (hq : O.le (K.add (K.mul A ρ) B) (K.mul ρ ρ)) (h0 : O.le K.zero y0) (h1 : O.le y1 (K.mul y0 ρ))
    (h01 : O.le K.zero K.one) (n : Nat) : O.le (maj K A B y0 y1 n) (K.mul y0 (LibRing.pw K ρ n)) :=
  (maj_geo2 K O A B y0 y1 ρ hA hB hρ hq h0 h1 h01 n).1

/-- **Geometric bound for three-term recurrences.** -/
theorem rec_geo (A B y0 y1 ρ a b : R) (x : Nat → R) (ha : Bnd K O A a) (hb : Bnd K O B b)
    (hx0 : Bnd K O y0 (x 0)) (hx1 : Bnd K O y1 (x 1))
    (hx : ∀ n, x (n + 2) = K.add (K.mul a (x (n + 1))) (K.mul b (x n)))
    (hρ : O.le K.zero ρ) (hq : O.le (K.add (K.mul A ρ) B) (K.mul ρ ρ)) (h1 : O.le y1 (K.mul y0 ρ))
    (h01 : O.le K.zero K.one) (n : Nat) : Bnd K O (K.mul y0 (LibRing.pw K ρ n)) (x n) :=
  bnd_mono K O (maj_geo K O A B y0 y1 ρ (bnd_nonneg K O ha) (bnd_nonneg K O hb) hρ hq (bnd_nonneg K O hx0) h1 h01 n)
    (rec_bnd K O A B y0 y1 a b x ha hb hx0 hx1 hx n)

/-- **Geometric size of SU(2)/GL2 characters.** -/
theorem chi_geo (T D ρ t d : R) (ht : Bnd K O T t) (hd : Bnd K O D d) (hTρ : O.le T ρ)
    (hq : O.le (K.add (K.mul T ρ) D) (K.mul ρ ρ)) (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O (LibRing.pw K ρ n) (LibSU2Char.chi K t d n) := by
  have hρ : O.le K.zero ρ := O.le_trans _ _ _ (bnd_nonneg K O ht) hTρ
  have h := bnd_mono K O
    (maj_geo K O T D K.one T ρ (bnd_nonneg K O ht) (bnd_nonneg K O hd) hρ hq h01
      (le_congr K O rfl (by lib_ring) hTρ) h01 n)
    (chi_bnd K O T D t d ht hd h01 n)
  have e : K.mul K.one (LibRing.pw K ρ n) = LibRing.pw K ρ n := by lib_ring
  rw [e] at h; exact h

theorem pw_mul (a b : R) : ∀ n, LibRing.pw K (K.mul a b) n = K.mul (LibRing.pw K a n) (LibRing.pw K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (LibRing.pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (LibRing.pw K a n) a) (K.mul (LibRing.pw K b n) b)
    rw [pw_mul a b n]; lib_ring

/-- **Character generating sums.** -/
theorem chi_gen (T D ρ t d s : R) (ht : Bnd K O T t) (hd : Bnd K O D d) (hTρ : O.le T ρ)
    (hq : O.le (K.add (K.mul T ρ) D) (K.mul ρ ρ)) (hs : O.le K.zero s) (hρs : O.le (K.mul ρ s) K.one)
    (h01 : O.le K.zero K.one) (n : Nat) :
    Bnd K O K.one (K.mul (K.add K.one (K.neg (K.mul ρ s))) (sN K (fun k => K.mul (LibSU2Char.chi K t d k) (LibRing.pw K s k)) n)) := by
  have hρ : O.le K.zero ρ := O.le_trans _ _ _ (bnd_nonneg K O ht) hTρ
  have hk : ∀ k, Bnd K O (K.mul K.one (LibRing.pw K (K.mul ρ s) k)) (K.mul (LibSU2Char.chi K t d k) (LibRing.pw K s k)) := by
    intro k
    have h := bnd_scale K O (pow_nn K O s hs h01 k) (chi_geo K O T D ρ t d ht hd hTρ hq h01 k)
    have e1 : K.mul (LibRing.pw K s k) (LibRing.pw K ρ k) = K.mul K.one (LibRing.pw K (K.mul ρ s) k) := by
      rw [pw_mul]; lib_ring
    have e2 : K.mul (LibRing.pw K s k) (LibSU2Char.chi K t d k) = K.mul (LibSU2Char.chi K t d k) (LibRing.pw K s k) := by lib_ring
    rw [e1, e2] at h; exact h
  exact geo_dom K O K.one (K.mul ρ s) _ h01 (O.mul_nonneg _ _ hρ hs) hρs h01 hk n
end

open LibRat LibRatORing LibLDLCheck in
theorem qchi_52 (t d : Q) (ht : Bnd ratR ratO (mkQ 2 0) t) (hd : Bnd ratR ratO ratR.one d) (n : Nat) :
    Bnd ratR ratO (LibRing.pw ratR (mkQ 5 1) n) (LibSU2Char.chi ratR t d n) :=
  chi_geo ratR ratO (mkQ 2 0) ratR.one (mkQ 5 1) t d ht hd (LibQBnd.qle_check _ _ rfl) (LibQBnd.qle_check _ _ rfl)
    LibQBnd.q01 n

end LibORingRecGeo

#print axioms LibORingRecGeo.maj_geo2
#print axioms LibORingRecGeo.maj_geo
#print axioms LibORingRecGeo.rec_geo
#print axioms LibORingRecGeo.chi_geo
#print axioms LibORingRecGeo.pw_mul
#print axioms LibORingRecGeo.chi_gen
#print axioms LibORingRecGeo.qchi_52

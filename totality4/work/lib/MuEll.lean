/-
  lib/MuEll.lean — T46 shared library (G1599, G1600): roots of unity and the ℓ-th power residue character on
  finite-field data (LibKumTower.FFData), when |U| = ℓ·M.

    gen_FD         a generator g of U: g ≠ 0, order |U|, every x ≠ 0 is g^j (j < |U|)
    mu_ell         ∃ ζ of order exactly ℓ:  ζ^ℓ = 1, ζ^i ≠ 1 for 0 < i < ℓ
    chi x := x^M   chi_mul  χ(xy) = χ(x)χ(y);  chi_root  χ(x)^ℓ = 1 (x ≠ 0)
    chi_of_pow     x = y^ℓ ≠ 0 ⇒ χ(x) = 1;   pow_of_chi   x ≠ 0, χ(x) = 1 ⇒ ∃ y, y^ℓ = x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.KumTowerList
import lib.DLog

namespace LibMuEll
open DetChain LibRing LibKumUnits LibKumTower LibKumTowerList LibOrd

theorem pw_mul' {R : Type} (K : CRing R) (a : R) (m n : Nat) : pw K a (m * n) = pw K (pw K a m) n :=
  LibEuler.pw_mul_r K a m n

/-- **A generator of the unit group.** -/
theorem gen_FD {R : Type} (F : FFData R) :
    ∃ g, g ≠ F.K.zero ∧ IsOrd (LibSum.toSemi F.K) g (usz F) ∧
      ∀ x, x ≠ F.K.zero → ∃ j, j < usz F ∧ pw F.K g j = x := by
  letI : DecidableEq R := F.dec
  have hall : ∀ x, x ≠ F.K.zero → x ∈ erase F.dec F.K.zero F.els := fun x hx => mem_erase F.dec F.K.zero hx (F.comp x)
  obtain ⟨g, hgU, hg⟩ := LibPrimRoot.prim_root F.K F.nozd F.one_ne _ (dist_erase F.dec F.K.zero F.dist) hall F.fer
  have hg0 : g ≠ F.K.zero := ne_of_mem_erase F.dec F.K.zero hgU
  exact ⟨g, hg0, hg, fun x hx => LibPrimGen.gen_all F.K F.nozd hg0 hg _ rfl hall x hx⟩

theorem M_pos {R : Type} (F : FFData R) (l M : Nat) (hUM : usz F = l * M) : 0 < M := by
  letI : DecidableEq R := F.dec
  have h1 : F.K.one ∈ erase F.dec F.K.zero F.els := mem_erase F.dec F.K.zero F.one_ne (F.comp _)
  cases M with
  | zero =>
    have hl : (erase F.dec F.K.zero F.els).length = 0 := hUM
    cases hE : erase F.dec F.K.zero F.els with
    | nil => rw [hE] at h1; exact absurd h1 List.not_mem_nil
    | cons _ _ => rw [hE] at hl; exact Nat.noConfusion hl
  | succ M => exact Nat.zero_lt_succ M

theorem lt_mul_left {M i l : Nat} (hM : 0 < M) (h : i < l) : M * i < M * l :=
  Nat.lt_of_lt_of_le (show M * i < M * (i + 1) by rw [Nat.mul_succ]; exact Nat.lt_add_of_pos_right hM)
    (Nat.mul_le_mul_left M h)

/-- **A primitive ℓ-th root of unity.** -/
theorem mu_ell {R : Type} (F : FFData R) (l M : Nat) (hUM : usz F = l * M) :
    ∃ ζ, pw F.K ζ l = F.K.one ∧ ∀ i, 0 < i → i < l → pw F.K ζ i ≠ F.K.one := by
  letI : DecidableEq R := F.dec
  obtain ⟨g, _, hg, _⟩ := gen_FD F
  have hM := M_pos F l M hUM
  refine ⟨pw F.K g M, ?_, fun i hi hil => ?_⟩
  · rw [← pw_mul', Nat.mul_comm, ← hUM, ← LibPrimRoot.pw_eq]; exact hg.2.1
  · rw [← pw_mul', ← LibPrimRoot.pw_eq]
    refine hg.2.2 (M * i) (pos_mul hM hi) ?_
    rw [hUM, Nat.mul_comm l M]; exact lt_mul_left hM hil

/-- the ℓ-th power residue character -/
def chi {R : Type} (F : FFData R) (M : Nat) (x : R) : R := pw F.K x M

theorem chi_mul {R : Type} (F : FFData R) (M : Nat) (x y : R) :
    chi F M (F.K.mul x y) = F.K.mul (chi F M x) (chi F M y) := LibEuler.mul_pw_r F.K x y M

theorem fer_FD {R : Type} (F : FFData R) (x : R) (hx : x ≠ F.K.zero) : pw F.K x (usz F) = F.K.one := by
  letI : DecidableEq R := F.dec
  exact F.fer x (mem_erase F.dec F.K.zero hx (F.comp x))

theorem chi_root {R : Type} (F : FFData R) (l M : Nat) (hUM : usz F = l * M) (x : R) (hx : x ≠ F.K.zero) :
    pw F.K (chi F M x) l = F.K.one := by
  show pw F.K (pw F.K x M) l = F.K.one
  rw [← pw_mul', Nat.mul_comm, ← hUM]; exact fer_FD F x hx

theorem chi_of_pow {R : Type} (F : FFData R) (l M : Nat) (hUM : usz F = l * M) (y : R) (hl : 1 ≤ l)
    (hx : pw F.K y l ≠ F.K.zero) : chi F M (pw F.K y l) = F.K.one := by
  have hy : y ≠ F.K.zero := fun h0 => hx (by
    rw [h0]; obtain ⟨l', hl'⟩ : ∃ l', l = l' + 1 := match l, hl with | l' + 1, _ => ⟨l', rfl⟩
    rw [hl']; show F.K.mul (pw F.K F.K.zero l') F.K.zero = F.K.zero; generalize pw F.K F.K.zero l' = z; lib_ring)
  show pw F.K (pw F.K y l) M = F.K.one
  rw [← pw_mul', ← hUM]; exact fer_FD F y hy

/-- **Residue criterion.** χ(x) = 1 ⇒ x is an ℓ-th power. -/
theorem pow_of_chi {R : Type} (F : FFData R) (l M : Nat) (hUM : usz F = l * M) (x : R) (hx : x ≠ F.K.zero)
    (h : chi F M x = F.K.one) : ∃ y, pw F.K y l = x := by
  letI : DecidableEq R := F.dec
  obtain ⟨g, _, hg, hgen⟩ := gen_FD F
  obtain ⟨j, _, hj⟩ := hgen x hx
  have hM := M_pos F l M hUM
  have h1 : LibSemi.pw (LibSum.toSemi F.K) g (j * M) = F.K.one := by
    rw [LibPrimRoot.pw_eq, pw_mul', hj]; exact h
  obtain ⟨c, hc⟩ := (ord_dvd (LibSum.toSemi F.K) hg (j * M)).1 h1
  rw [hUM, show l * M * c = (l * c) * M by lib_nat] at hc
  have hjc : j = l * c := Nat.eq_of_mul_eq_mul_right hM hc
  refine ⟨pw F.K g c, ?_⟩
  rw [← pw_mul', Nat.mul_comm, ← hjc, hj]

end LibMuEll

#print axioms LibMuEll.gen_FD
#print axioms LibMuEll.mu_ell
#print axioms LibMuEll.chi_mul
#print axioms LibMuEll.chi_root
#print axioms LibMuEll.chi_of_pow
#print axioms LibMuEll.pow_of_chi

#print axioms LibMuEll.pw_mul'
#print axioms LibMuEll.M_pos
#print axioms LibMuEll.lt_mul_left
#print axioms LibMuEll.fer_FD

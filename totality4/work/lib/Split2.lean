/-
  lib/Split2.lean — T46 shared library (G1534): primes of ℤ[√−2] (form x² + 2y²).

    N2 x y = x² + 2y²
    pi_of_root2    p prime, p ∣ t² + 2  ⇒  p = x² + 2y²        (Thue: N(a, b) = p·k, k < 3; k = 2 ⇒ a = 2a', p = b² + 2a'²)
    inert2         p prime with no root of t² + 2 mod p:  p ∣ x² + 2y² ⇒ p ∣ x, p ∣ y
    ram2           2 = N2 0 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split3

namespace LibSplit2
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiB LibNormPiC LibSplit11 LibChi11

def N2 (x y : Int) : Int := x * x + 2 * (y * y)

theorem ram2 : N2 0 1 = 2 := rfl

theorem pi_of_root2 {p : Nat} (hP : LibPrimePow.Prime p) (t : Nat)
    (ht : IDv (p : Int) ((t : Int) * t + 2)) : ∃ u v : Int, N2 u v = (p : Int) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  obtain ⟨a, b, hne, ha, hb, hd⟩ := LibThue.thue p t hp0
  have hs := LibISqrt.isqrt_spec p
  generalize LibISqrt.isqrt p = s at hs ha hb
  have hN : IDv (p : Int) (N2 a b) := idv_eq (idv_lin hd ht (a + (t : Int) * b) (b * b)) (by
    unfold N2; lib_int)
  have eN : N2 a b = ((a.natAbs * a.natAbs + 2 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    show _ = ((a.natAbs * a.natAbs : Nat) : Int) + 2 * ((b.natAbs * b.natAbs : Nat) : Int)
    rw [← sq_natAbs, ← sq_natAbs]; rfl
  generalize hM : a.natAbs * a.natAbs + 2 * (b.natAbs * b.natAbs) = M at eN
  rw [eN] at hN
  have hsp : s * s < p := by
    cases Nat.lt_or_ge (s * s) p with
    | inl h => exact h
    | inr h =>
      exfalso
      have e : s * s = p := Nat.le_antisymm hs.1 h
      cases hP.2 s ⟨s, e.symm⟩ with
      | inl h1 => rw [h1] at e; rw [← e] at hP; exact Nat.lt_irrefl 1 hP.1
      | inr h1 =>
        rw [h1] at e
        have : p = 1 := Nat.eq_of_mul_eq_mul_left hp0 (by rw [e]; lib_nat)
        rw [this] at hP; exact Nat.lt_irrefl 1 hP.1
  have hM3 : M < p * 3 := by
    have b1 : M ≤ 3 * (s * s) := by
      rw [← hM, show 3 * (s * s) = s * s + 2 * (s * s) by lib_nat]
      exact Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb hb))
    exact Nat.lt_of_le_of_lt b1 (by rw [show p * 3 = 3 * p by lib_nat]; exact Nat.mul_lt_mul_of_pos_left hsp (by decide))
  have hM0 : 0 < M := by
    cases M with
    | succ m => exact Nat.zero_lt_succ m
    | zero =>
      exfalso
      have ha0 : a.natAbs * a.natAbs = 0 := by
        cases e : a.natAbs * a.natAbs with
        | zero => rfl
        | succ w => rw [e, show w + 1 + 2 * (b.natAbs * b.natAbs) = (w + 2 * (b.natAbs * b.natAbs)) + 1 by lib_nat] at hM
                    exact Nat.noConfusion hM
      rw [ha0, Nat.zero_add] at hM
      have hb0 : b.natAbs * b.natAbs = 0 := by
        cases e : b.natAbs * b.natAbs with
        | zero => rfl
        | succ w => rw [e, show 2 * (w + 1) = (2 * w + 1) + 1 by lib_nat] at hM; exact Nat.noConfusion hM
      have a0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ ha0)
      have b0 := natAbs_zero (LibTwoSqUniq.zero_of_sq _ hb0)
      cases hne with
      | inl h => exact h a0
      | inr h => exact h b0
  obtain ⟨k, hk⟩ := idv_natAbs hN
  have hk3 : k < 3 := LibSplit3.lt_three (by rw [← show M = p * k from hk]; exact hM3)
  have hMk : N2 a b = (p : Int) * (k : Int) := by
    rw [show N2 a b = ((a.natAbs * a.natAbs + 2 * (b.natAbs * b.natAbs) : Nat) : Int) by
      show _ = ((a.natAbs * a.natAbs : Nat) : Int) + 2 * ((b.natAbs * b.natAbs : Nat) : Int)
      rw [← sq_natAbs, ← sq_natAbs]; rfl, hM, show M = p * k from hk]; rfl
  match k, hk3, hMk with
  | 0, _, _ => exfalso; rw [show M = p * 0 from hk, Nat.mul_zero] at hM0; exact Nat.lt_irrefl 0 hM0
  | 1, _, h1 =>
    have h1 : N2 a b = (p : Int) * 1 := h1
    exact ⟨a, b, by rw [h1]; lib_int⟩
  | 2, _, h2 =>
    have h2 : N2 a b = (p : Int) * 2 := h2
    have h2P : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
    have ha2 : IDv ((2 : Nat) : Int) (a * a) := ⟨(p : Int) - b * b, by
      have : a * a = N2 a b - 2 * (b * b) := by unfold N2; lib_int
      rw [this, h2]; show (p : Int) * 2 - 2 * (b * b) = 2 * ((p : Int) - b * b); lib_int⟩
    obtain ⟨a', ha'⟩ := (euclid_int h2P.2 ha2).elim id id
    refine ⟨b, a', ?_⟩
    have e : (2 : Int) * N2 b a' = 2 * (p : Int) := by
      have : N2 a b = 2 * N2 b a' := by rw [ha']; show (2 : Int) * a' * (2 * a') + 2 * (b * b) = 2 * (b * b + 2 * (a' * a')); lib_int
      rw [← this, h2]; lib_int
    exact cancel_int (natCast_ne (p := 2) (by decide)) e
  | k + 3, h, _ => exact absurd h (fun h' => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h'))

theorem inert2 {p : Nat} (hP : LibPrimePow.Prime p) (hnr : ∀ t : Int, ¬ IDv (p : Int) (t * t + 2)) :
    ∀ x y : Int, IDv (p : Int) (N2 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
    cases e : dB p y
    · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
    · exact Or.inl (dB_true e)) with
  | inl hy =>
    have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(2 * y)))
      (by unfold N2; lib_int)
    exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
  | inr hy =>
    exfalso
    obtain ⟨w, hw⟩ := inv_mod hP.2 hy
    exact hnr (w * x) (LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(2 * (1 + w * y))))
      (by unfold N2; lib_int))

end LibSplit2

#print axioms LibSplit2.ram2
#print axioms LibSplit2.pi_of_root2
#print axioms LibSplit2.inert2

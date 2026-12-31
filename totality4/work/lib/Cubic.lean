/-
  lib/Cubic.lean — T46 shared library, cycle 47: cubic character of 𝔽_p and primitive cube roots of unity (p ≡ 1 mod 3).

  BSD_LOG: "Jacobi-sum evaluation of Σχ(x³ + D) (needs cubic characters)". p = 2m + 3 prime, p − 1 = 3e (k m = 3e), values in 𝔽_p:
    chi3 a := a^e
    chi3_isChar          multiplicative character (LibChar.IsChar, valued in 𝔽_p itself)
    chi3_cube            a ≠ 0 ⇒ χ₃(a)³ = 1
    chi3_nontrivial      ∃ g ≠ 0, χ₃(g) ≠ 1            (x^e − 1 has at most e roots, while there are 3e nonzero elements)
    omega_props          ω = χ₃(g): ω³ = 1, ω ≠ 1, 1 + ω + ω² = 0
    chi3_sum_zero        Σ_a χ₃(a) = 0
  (On top of Fermat, Poly.roots_lt, NonRes.nzs, CharSum.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CharSum
import lib.Wilson

namespace LibCubic
open DetChain LibRing LibSum LibMod LibZp LibPoly LibEulerCrit LibNonRes LibChar LibLegSum

variable (m e : Nat) (hp : Prime1 (k m)) (he : k m = 3 * e)

abbrev F := znR (k m)

def chi3 (a : ZN (k m)) : ZN (k m) := pw (F m) a e

include he in
theorem e_pos : 0 < e := by
  cases e with
  | zero => rw [show 3 * 0 = 0 by rfl] at he; exact absurd he (by show 2 * (m + 1) ≠ 0; rw [show 2 * (m + 1) = (2 * m + 1) + 1 by lib_nat]; exact fun h => Nat.noConfusion h)
  | succ e => exact Nat.succ_le_succ (Nat.zero_le e)

include he in
theorem chi3_isChar : IsChar m (F m) (chi3 m e) where
  mul x y := LibEuler.mul_pw_r (F m) x y e
  zero := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, (Nat.succ_pred_eq_of_pos (e_pos m e he)).symm⟩
    show (F m).mul (pw (F m) (F m).zero e') (F m).zero = (F m).zero
    exact mul_zero (F m) _
  one := LibFermat.pw_one (F m) e

include hp he in
theorem chi3_cube (a : ZN (k m)) (ha : a ≠ (F m).zero) : pw (F m) (chi3 m e a) 3 = (F m).one := by
  show pw (F m) (pw (F m) a e) 3 = (F m).one
  rw [← LibEuler.pw_mul_r, show e * 3 = k m by rw [he]; lib_nat]
  exact LibFermat.fermat_unit (k m) hp a ha

include hp he in
/-- **Nontrivial.** ∃ g ≠ 0, χ₃(g) ≠ 1. -/
theorem chi3_nontrivial : ∃ g : ZN (k m), g ≠ (F m).zero ∧ chi3 m e g ≠ (F m).one := by
  let K := F m
  cases some_or_all (fun x => pw K x e = K.one) (nzs m (k m)) with
  | inr h =>
    obtain ⟨x, hx, hn⟩ := h
    exact ⟨x, nz_of_mem m Nat.le.refl hx, hn⟩
  | inl hall =>
    exfalso
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, (Nat.succ_pred_eq_of_pos (e_pos m e he)).symm⟩
    let P : List (ZN (k m)) := addP K [K.neg K.one] (monoP K (e' + 1))
    have evP : ∀ x, ev K P x = sub K (pw K x (e' + 1)) K.one := by
      intro x
      show ev K (addP K [K.neg K.one] (monoP K (e' + 1))) x = _
      rw [ev_addP, ev_monoP]
      show K.add (K.add (K.neg K.one) (K.mul x K.zero)) (pw K x (e' + 1)) = _
      lib_ring
    have lenP : P.length = e' + 1 + 1 := by
      show (monoP K e').length + 1 = e' + 1 + 1
      rw [len_monoP]
    have notZ : ¬ AllZ K P := by
      intro hz
      have h0 : K.add (K.neg K.one) K.zero = K.zero := hz.1
      have h1 : K.one = K.zero := by
        have : K.one = K.neg (K.add (K.neg K.one) K.zero) := by lib_ring
        rw [this, h0]; lib_ring
      have := congrArg Subtype.val h1
      have e1 : (K.one).val = 1 := val_mk m 1 (one_lt m)
      rw [e1] at this
      exact Nat.noConfusion this
    have hr : ∀ x, x ∈ nzs m (k m) → ev K P x = K.zero := by
      intro x hx; rw [evP, hall x hx]; lib_ring
    have hlt := roots_lt K (zp_noZD (k m) hp) P (nzs m (k m)) notZ (dist_nzs m (k m) Nat.le.refl) hr
    rw [lenP, len_nzs, he] at hlt
    -- 3(e'+1) < e' + 2 is false
    have : e' + 1 + 1 ≤ 3 * (e' + 1) := by
      rw [show 3 * (e' + 1) = (e' + 1 + 1) + (2 * e' + 1) by lib_nat]; exact LibGcd.le_add' _ _
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt this)

include hp he in
/-- **Primitive cube root of unity.** -/
theorem omega_props (g : ZN (k m)) (hg0 : g ≠ (F m).zero) (hg : chi3 m e g ≠ (F m).one) :
    pw (F m) (chi3 m e g) 3 = (F m).one ∧
      (F m).add ((F m).add (F m).one (chi3 m e g)) ((F m).mul (chi3 m e g) (chi3 m e g)) = (F m).zero := by
  let K := F m
  let ω := chi3 m e g
  have h3 := chi3_cube m e hp he g hg0
  refine ⟨h3, ?_⟩
  have e0 : K.mul (sub K ω K.one) (K.add (K.add K.one ω) (K.mul ω ω)) = K.zero := by
    have : K.mul (sub K ω K.one) (K.add (K.add K.one ω) (K.mul ω ω)) = sub K (pw K ω 3) K.one := by
      show _ = sub K (K.mul (K.mul (K.mul K.one ω) ω) ω) K.one; lib_ring
    rw [this, h3]; lib_ring
  cases zp_noZD (k m) hp _ _ e0 with
  | inl h => exact absurd (LibVieta.sub_zero_eq K _ _ h) hg
  | inr h => exact h

include hp he in
/-- **Σ_a χ₃(a) = 0.** -/
theorem chi3_sum_zero : sum (toSemi (F m)) (chi3 m e) (allZN m) = (F m).zero := by
  obtain ⟨g, hg0, hg⟩ := chi3_nontrivial m e hp he
  exact char_sum_zero m hp (F m) (zp_noZD (k m) hp) (chi3 m e) (chi3_isChar m e he) g hg0 hg

end LibCubic

#print axioms LibCubic.chi3_isChar
#print axioms LibCubic.chi3_cube
#print axioms LibCubic.chi3_nontrivial
#print axioms LibCubic.omega_props
#print axioms LibCubic.chi3_sum_zero

#print axioms LibCubic.e_pos

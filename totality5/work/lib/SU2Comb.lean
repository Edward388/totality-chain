/-
  lib/SU2Comb.lean — T46 shared library, cycle 570 (G278, G274): addition theorem for characters, parity of ballot numbers.

  Any commutative ring:
    chi_add     χ_{m+n+2} = χ_{m+1}χ_{n+1} − d χ_m χ_n            (two-step induction)
  Natural numbers:
    pcN_odd     n + k = 2q + 1 ⇒ pcN n k = 0      (Haar ∫tⁿ = pcN n 0 is 0 for odd n)
    pcN_diag    pcN n n = 1                         (χ_n coefficient of tⁿ)
  Lean 4 core only, no axioms.
-/
import lib.SU2Orth

namespace LibSU2Comb
open DetChain LibRing LibSU2Char LibSU2Nat

variable {R : Type} (K : CRing R) (t d : R)

/-- **χ_{m+n+2} = χ_{m+1}χ_{n+1} − dχ_mχ_n.** -/
theorem chi_add : ∀ n, (∀ m, chi K t d (m + n + 2) = K.add (K.mul (chi K t d (m + 1)) (chi K t d (n + 1))) (K.neg (K.mul d (K.mul (chi K t d m) (chi K t d n)))))
    ∧ (∀ m, chi K t d (m + (n + 1) + 2) = K.add (K.mul (chi K t d (m + 1)) (chi K t d (n + 2))) (K.neg (K.mul d (K.mul (chi K t d m) (chi K t d (n + 1))))))
  | 0 => by
    refine ⟨fun m => ?_, fun m => ?_⟩
    · show chi K t d (m + 2) = K.add (K.mul (chi K t d (m + 1)) (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d (K.mul (chi K t d m) K.one)))
      rw [chi_rec]; generalize chi K t d (m + 1) = a; generalize chi K t d m = b; lib_ring
    · have r3 : chi K t d (m + 1 + 2) = K.add (K.mul t (chi K t d (m + 2))) (K.neg (K.mul d (chi K t d (m + 1)))) := rfl
      have r2 : chi K t d (m + 2) = K.add (K.mul t (chi K t d (m + 1))) (K.neg (K.mul d (chi K t d m))) := rfl
      show chi K t d (m + 1 + 2) = K.add (K.mul (chi K t d (m + 1)) (K.add (K.mul t (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d K.one))))
        (K.neg (K.mul d (K.mul (chi K t d m) (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))))))
      rw [r3, r2]; generalize chi K t d (m + 1) = a; generalize chi K t d m = b; lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := chi_add n
    refine ⟨h1, fun m => ?_⟩
    have rL : chi K t d (m + (n + 1 + 1) + 2) = K.add (K.mul t (chi K t d (m + (n + 1) + 2))) (K.neg (K.mul d (chi K t d (m + n + 2)))) := by
      show chi K t d ((m + n + 2) + 2) = K.add (K.mul t (chi K t d ((m + n + 2) + 1))) (K.neg (K.mul d (chi K t d (m + n + 2))))
      exact chi_rec K t d (m + n + 2)
    have rR : chi K t d (n + 1 + 2) = K.add (K.mul t (chi K t d (n + 2))) (K.neg (K.mul d (chi K t d (n + 1)))) := rfl
    have rR' : chi K t d (n + 2) = K.add (K.mul t (chi K t d (n + 1))) (K.neg (K.mul d (chi K t d n))) := rfl
    rw [rL, h1 m, h0 m, rR, rR']
    generalize chi K t d (m + 1) = a; generalize chi K t d m = b; generalize chi K t d (n + 1) = c; generalize chi K t d n = e
    lib_ring

/-- **n + k odd ⇒ pcN n k = 0.** -/
theorem pcN_odd : ∀ n k q, n + k = 2 * q + 1 → pcN n k = 0
  | 0, 0, q, h => by rw [Nat.zero_add] at h; exact Nat.noConfusion h
  | 0, _ + 1, _, _ => rfl
  | n + 1, 0, q, h => by
    show pcN n 1 = 0
    exact pcN_odd n 1 q (by rw [Nat.add_zero] at h; exact h)
  | n + 1, k + 1, q, h => by
    show pcN n k + pcN n (k + 2) = 0
    rw [show n + 1 + (k + 1) = (n + k + 1) + 1 by lib_nat] at h
    have h' : n + k + 1 = 2 * q := Nat.succ.inj h
    cases q with
    | zero => rw [Nat.mul_zero] at h'; exact Nat.noConfusion h'
    | succ q =>
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by lib_nat] at h'
      have h2 : n + k = 2 * q + 1 := Nat.succ.inj h'
      rw [pcN_odd n k q h2, pcN_odd n (k + 2) (q + 1) (by rw [show n + (k + 2) = (n + k) + 2 by lib_nat, h2]; lib_nat)]

/-- **pcN n n = 1.** -/
theorem pcN_diag : ∀ n, pcN n n = 1
  | 0 => rfl
  | n + 1 => by
    show pcN n n + pcN n (n + 2) = 1
    rw [pcN_diag n, pcN_top n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n))]

end LibSU2Comb

#print axioms LibSU2Comb.chi_add
#print axioms LibSU2Comb.pcN_odd
#print axioms LibSU2Comb.pcN_diag

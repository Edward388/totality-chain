/-
  lib/JacMore.lean — T46 shared library (G1840–G1844): Jacobi sums LibJacFF.jac depend only on exponents mod ℓ
  (LibKumTower.FFData, |K^×| = ℓE, ℓ = n + 2).

    chi_mod_l       x ≠ 0 ⇒ (x^E)^(a + ℓc) = (x^E)^a
    jac_shift_a     a > 0 ⇒ J(a + ℓc, b) = J(a, b);   jac_shift_b   b > 0 ⇒ J(a, b + ℓc) = J(a, b)
    jac_zero_r      ℓ ∤ a ⇒ J(a, 0) = 0;   jac_zero_l   ℓ ∤ b ⇒ J(0, b) = 0;   jac_zero_zero   J(0, 0) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacFF

namespace LibJacMore
open DetChain LibRing LibMod LibKumTower LibKumUnits LibSum LibJacFF

variable {T : Type} (G : FFData T) (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E)

include hU in
theorem chi_mod_l (x : T) (hx : x ≠ G.K.zero) (a c : Nat) :
    pw G.K (pw G.K x E) (a + (n + 2) * c) = pw G.K (pw G.K x E) a := by
  have h1 : pw G.K (pw G.K x E) (n + 2) = G.K.one := by
    rw [← LibEuler.pw_mul_r, Nat.mul_comm, ← hU]; exact LibSymCrit.fer' G x hx
  rw [LibEuler.pw_add_r, LibEuler.pw_mul_r, h1, LibFermat.pw_one]
  generalize pw G.K (pw G.K x E) a = u; lib_ring

theorem zpow (k : Nat) (hk : 0 < k) : pw G.K G.K.zero k = G.K.zero := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k' => show G.K.mul (pw G.K G.K.zero k') G.K.zero = G.K.zero; generalize pw G.K G.K.zero k' = u; lib_ring

include hU in
theorem chi_mod_l' (x : T) (a c : Nat) (ha : 0 < a) :
    pw G.K (pw G.K x E) (a + (n + 2) * c) = pw G.K (pw G.K x E) a := by
  letI := G.dec
  by_cases hx : x = G.K.zero
  · have hE0 : 0 < E := by
      cases E with
      | zero =>
        obtain ⟨L, hL⟩ := LibSymFiber.len_pos (mem_erase G.dec G.K.zero G.one_ne (G.comp G.K.one))
        rw [hL] at hU; exact Nat.noConfusion hU
      | succ e => exact Nat.succ_pos e
    rw [hx, zpow G E hE0, zpow G _ ha, zpow G _ (Nat.lt_of_lt_of_le ha (Nat.le_add_right a _))]
  · exact chi_mod_l G n E hU x hx a c

include hU in
theorem jac_shift_a (a b c : Nat) (ha : 0 < a) : jac G E (a + (n + 2) * c) b = jac G E a b := by
  unfold jac
  exact sum_ext_mem (LibSum.toSemi G.K) _ _ G.els (fun x _ => by rw [chi_mod_l' G n E hU x a c ha])

include hU in
theorem jac_shift_b (a b c : Nat) (hb : 0 < b) : jac G E a (b + (n + 2) * c) = jac G E a b := by
  unfold jac
  exact sum_ext_mem (LibSum.toSemi G.K) _ _ G.els (fun x _ => by rw [chi_mod_l' G n E hU _ b c hb])

include hU in
theorem jac_zero_r (a : Nat) (ha : ¬ ∃ d, a = (n + 2) * d) : jac G E a 0 = G.K.zero :=
  LibSymCharTriv.jac_triv G n E hU a ha

include hU in
theorem jac_zero_l (b : Nat) (hb : ¬ ∃ d, b = (n + 2) * d) : jac G E 0 b = G.K.zero := by
  rw [jac_symm]; exact jac_zero_r G n E hU b hb

theorem jac_zero_zero (E : Nat) : jac G E 0 0 = G.K.zero := by
  unfold jac
  rw [sum_ext_mem (LibSum.toSemi G.K) _ (fun x => pw G.K (pw G.K x E) 0) G.els (fun x _ => by
    show G.K.mul G.K.one G.K.one = G.K.one; lib_ring)]
  exact LibSymCharTriv.sym_char_zero G E

end LibJacMore

#print axioms LibJacMore.chi_mod_l
#print axioms LibJacMore.zpow
#print axioms LibJacMore.chi_mod_l'
#print axioms LibJacMore.jac_shift_a
#print axioms LibJacMore.jac_shift_b
#print axioms LibJacMore.jac_zero_r
#print axioms LibJacMore.jac_zero_l
#print axioms LibJacMore.jac_zero_zero

/-
  T330 piece 421. found/Pnp421 -- majority is not in AC0 (route W: sixty-third piece).

  A formula M of depth d + 1 for majority of 2N bits (at least N ones) gives, by
  Pnp420.maj_to_par, a parity formula of depth d + 4 and size at most (N + 1)(2 sz M + 3) + 1 on
  the variables below N; Pnp417.parity_formula rules this out when that size is at most 2^(r+1)
  and N = K r q 1 (2d + 8) + (r + 1) + e (majority_formula). For a polynomial size bound
  (n + 1)^c the size of the parity formula is at most 6 (n + 1)^(c+1) (arith), which is below
  2^(r+1) from some r on as in Pnp419 (majority_not_ac0). The same for circuits with shared gates
  and fan-in below (n + 1)^c, unfolded by Pnp418 (majority_circuit_not_ac0).
    * eM, eC;
    * arith, majority_formula, majority_not_ac0, majority_circuit_not_ac0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp420

namespace Found.Pnp421

open Found.Pnp3 (PE pe)
open Found.Pnp415 (K)
open Found.Pnp416 (pow_le')
open Found.Pnp417 (AC evA sz DpLe dbl parity_formula)
open Found.Pnp419 (bB pw pe_pw le_B)
open Found.Pnp420 (cnt parF maj_to_par)
open Found.Pnp418 (Ref Gate AllG unf dp_unf sz_unf)

/-- No formula of depth d + 1 computes majority of 2N bits when (N + 1)(2 sz M + 3) + 1 is at
  most 2^(r+1) and N = K r q 1 (2(d + 3) + 2) + (r + 1) + e. -/
theorem majority_formula (r q d e : Nat) (M : AC) (hd : DpLe (d + 1) M)
    (hs : (K r q 1 (dbl (d + 3) + 1 + 1) + (r + 1) + e + 1) * (2 * sz M + 3) + 1 <= 2 ^ (r + 1))
    (hf : forall a, evA a M = Nat.ble (K r q 1 (dbl (d + 3) + 1 + 1) + (r + 1) + e)
      (cnt a ((K r q 1 (dbl (d + 3) + 1 + 1) + (r + 1) + e) + (K r q 1 (dbl (d + 3) + 1 + 1) + (r + 1) + e)))) :
    False :=
  have h := maj_to_par (K r q 1 (dbl (d + 3) + 1 + 1) + (r + 1) + e) (sz M) (d + 1) M hf hd (Nat.le_refl _)
  parity_formula r q (d + 3) e (parF _ M) h.2.1 (Nat.le_trans h.2.2.1 hs) h.2.2.2 h.1

/-- N (2s + 3) + 1 <= 6 (P N) when 1 <= P, 1 <= N and s <= P. -/
theorem arith (N s P : Nat) (hP : 1 <= P) (hN : 1 <= N) (hs : s <= P) :
    N * (2 * s + 3) + 1 <= 6 * (P * N) := by
  have h5 : 2 * s + 3 <= 5 * P := by
    have h := Nat.add_le_add (Nat.mul_le_mul_left 2 hs) (Nat.mul_le_mul_left 3 hP)
    rw [(Found.Owf3.add_mul' 2 3 P).symm] at h
    exact h
  have h1 : 1 <= P * N := Nat.mul_le_mul hP hN
  refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left N h5) h1) (Nat.le_of_eq ?_)
  rw [Found.Owf10.mul_comm' N (5 * P), Found.Owf10.mul_assoc' 5 P N]
  exact (Nat.succ_mul 5 (P * N)).symm

/-- The polynomial 6 (16 (x + 1) + 2)^((2d + 9)(c + 1)). -/
def eM (d c : Nat) : PE := .mul (.c 6) (pw (pw bB (dbl (d + 3) + 1 + 1 + 1)) (c + 1))

/-- Majority is not in AC0: for every depth d + 1 and size bound (n + 1)^c there are arbitrarily
  large n such that no formula of that depth and size computes majority of 2n bits. -/
theorem majority_not_ac0 (c d n0 : Nat) : Exists fun n => n0 <= n /\
    forall M : AC, DpLe (d + 1) M -> sz M <= (n + 1) ^ c ->
      Not (forall a, evA a M = Nat.ble n (cnt a (n + n))) := by
  have ⟨R, hR⟩ := Found.Owf17.eventually_pow2 (eM d c)
  refine ⟨K (R + n0) 0 1 (dbl (d + 3) + 1 + 1) + (R + n0 + 1) + 0, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left n0 R) (Nat.le_succ _)) (Nat.le_add_left _ _)
  · intro M hd hs hf
    refine majority_formula (R + n0) 0 d 0 M hd ?_ hf
    have hN := le_B (R + n0) (dbl (d + 3) + 1 + 1)
    have hA := arith (K (R + n0) 0 1 (dbl (d + 3) + 1 + 1) + (R + n0 + 1) + 0 + 1) (sz M)
      ((K (R + n0) 0 1 (dbl (d + 3) + 1 + 1) + (R + n0 + 1) + 0 + 1) ^ c)
      (Found.Pnp418.pow_pos' _ c) (Nat.le_add_left 1 _) hs
    have h2 : 6 * ((K (R + n0) 0 1 (dbl (d + 3) + 1 + 1) + (R + n0 + 1) + 0 + 1) ^ c *
        (K (R + n0) 0 1 (dbl (d + 3) + 1 + 1) + (R + n0 + 1) + 0 + 1)) <= pe (eM d c) (R + n0) := by
      show _ <= 6 * pe (pw (pw bB (dbl (d + 3) + 1 + 1 + 1)) (c + 1)) (R + n0)
      rw [pe_pw, pe_pw]
      exact Nat.mul_le_mul_left 6 (pow_le' _ _ hN (c + 1))
    refine Nat.le_trans hA (Nat.le_trans h2 (Nat.le_trans (hR (R + n0) (Nat.le_add_right R n0)) ?_))
    rw [Found.Owf120.pow2_pow]
    exact Found.Owf17.pow_mono_exp 2 (Nat.le_succ 1) _ _ (Nat.le_succ _)

/-- The polynomial 6 ((16 (x + 1) + 2)^(2d + 9))^(c (d + 1)) (16 (x + 1) + 2)^(2d + 9). -/
def eC (d c : Nat) : PE :=
  .mul (.c 6) (.mul (pw (pw (pw bB (dbl (d + 3) + 1 + 1 + 1)) c) (d + 1)) (pw bB (dbl (d + 3) + 1 + 1 + 1)))

/-- Majority is not computed by circuits of depth d + 1 whose gates have fewer than (n + 1)^c
  inputs, for arbitrarily large n. -/
theorem majority_circuit_not_ac0 (c d n0 : Nat) : Exists fun n => n0 <= n /\
    forall (m : Nat) (G : List Gate) (o : Ref), m + 1 <= (n + 1) ^ c ->
      AllG (fun g => g.2.length <= m) G ->
      Not (forall a, evA a (unf (d + 1) G o) = Nat.ble n (cnt a (n + n))) := by
  have ⟨R, hR⟩ := Found.Owf17.eventually_pow2 (eC d c)
  refine ⟨K (R + n0) 0 1 (dbl (d + 3) + 1 + 1) + (R + n0 + 1) + 0, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left n0 R) (Nat.le_succ _)) (Nat.le_add_left _ _)
  · intro m G o hm hfan hf
    refine majority_formula (R + n0) 0 d 0 (unf (d + 1) G o) (dp_unf (d + 1) G o) ?_ hf
    have hN := le_B (R + n0) (dbl (d + 3) + 1 + 1)
    have hA := arith (K (R + n0) 0 1 (dbl (d + 3) + 1 + 1) + (R + n0 + 1) + 0 + 1) (sz (unf (d + 1) G o))
      ((m + 1) ^ (d + 1)) (Found.Pnp418.pow_pos' m (d + 1)) (Nat.le_add_left 1 _) (sz_unf m G hfan (d + 1) o)
    have h2 : 6 * ((m + 1) ^ (d + 1) *
        (K (R + n0) 0 1 (dbl (d + 3) + 1 + 1) + (R + n0 + 1) + 0 + 1)) <= pe (eC d c) (R + n0) := by
      show _ <= 6 * (pe (pw (pw (pw bB (dbl (d + 3) + 1 + 1 + 1)) c) (d + 1)) (R + n0) *
        pe (pw bB (dbl (d + 3) + 1 + 1 + 1)) (R + n0))
      rw [pe_pw (pw (pw bB (dbl (d + 3) + 1 + 1 + 1)) c) (R + n0) (d + 1), pe_pw (pw bB (dbl (d + 3) + 1 + 1 + 1)) (R + n0) c, pe_pw bB (R + n0) (dbl (d + 3) + 1 + 1 + 1)]
      exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul (pow_le' _ _ (Nat.le_trans hm (pow_le' _ _ hN c)) (d + 1)) hN)
    refine Nat.le_trans hA (Nat.le_trans h2 (Nat.le_trans (hR (R + n0) (Nat.le_add_right R n0)) ?_))
    rw [Found.Owf120.pow2_pow]
    exact Found.Owf17.pow_mono_exp 2 (Nat.le_succ 1) _ _ (Nat.le_succ _)

end Found.Pnp421

#print axioms Found.Pnp421.majority_formula
#print axioms Found.Pnp421.arith
#print axioms Found.Pnp421.majority_not_ac0
#print axioms Found.Pnp421.majority_circuit_not_ac0

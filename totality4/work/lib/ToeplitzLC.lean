/-
  lib/ToeplitzLC.lean — T46 shared library (G976): log-concavity of a convolution through 2×2 Cauchy–Binet.

    tz f r j           Toeplitz entry: f (r − j) if j ≤ r, else 0
    tz_mm              Σ_{j<n} tz a (s+m) j · tz b j s = (b ⋆ a)_m      (n ≥ s+m+1)
    conv_lc            c = b ⋆ a, n ≥ k+3:
                       c_{k+1}² − c_k c_{k+2} = Σ_{j,j′<n} [j<j′] · det₂(T_a)_{(k+1,k+2),(j,j′)} · det₂(T_b)_{(j,j′),(0,1)}
  So nonnegative 2×2 minors of the Toeplitz matrices of a and b (TP2, i.e. log-concavity without internal zeros)
  give log-concavity of the convolution (with LibCauchyBinet2.tp2_mul).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CauchyBinet2
import lib.MacMahon

namespace LibToeplitzLC
open DetChain LibRing LibSum LibSemi LibNewton LibCauchyBinet2 LibMacMahon LibQBinom

variable {R : Type} (K : CRing R)

def tz (f : Nat → R) (r j : Nat) : R := cond (decide (j ≤ r)) (f (r - j)) K.zero

theorem tz_mm (a b : Nat → R) (s m e : Nat) :
    sum (toSemi K) (fun j => K.mul (tz K a (s + m) j) (tz K b j s)) (rng (s + (m + 1) + e)) = cv K b a m := by
  rw [sum_rng_add (toSemi K), sum_rng_add (toSemi K)]
  have h1 : sum (toSemi K) (fun j => K.mul (tz K a (s + m) j) (tz K b j s)) (rng s) = K.zero := by
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun j hj => by
      have hjs : ¬ s ≤ j := Nat.not_le_of_gt (LibBinom.mem_rng hj)
      unfold tz; rw [decide_eq_false hjs]; show K.mul _ K.zero = K.zero; lib_ring)]
    exact sum_zero (toSemi K) _
  have h3 : sum (toSemi K) (fun j => K.mul (tz K a (s + m) (s + (m + 1) + j)) (tz K b (s + (m + 1) + j) s)) (rng e) = K.zero := by
    rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by
      have hj : ¬ s + (m + 1) + j ≤ s + m := by
        intro h; exact Nat.lt_irrefl (s + m) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self (s + m)) (Nat.le_add_right _ j)) h)
      unfold tz; rw [decide_eq_false hj]; show K.mul K.zero _ = K.zero; lib_ring)]
    exact sum_zero (toSemi K) _
  rw [h1, h3]
  have h2 : sum (toSemi K) (fun t => K.mul (tz K a (s + m) (s + t)) (tz K b (s + t) s)) (rng (m + 1))
      = sum (toSemi K) (fun t => K.mul (b t) (a (m - t))) (rng (m + 1)) := by
    refine sum_ext_mem (toSemi K) _ _ _ (fun t ht => ?_)
    have htm : t ≤ m := Nat.le_of_lt_succ (LibBinom.mem_rng ht)
    have hle1 : s + t ≤ s + m := Nat.add_le_add_left htm s
    have hle2 : s ≤ s + t := Nat.le_add_right s t
    unfold tz
    rw [decide_eq_true hle1, decide_eq_true hle2]
    show K.mul (a (s + m - (s + t))) (b (s + t - s)) = _
    obtain ⟨u, rfl⟩ := exists_add htm
    rw [sub_left' s t, show s + (t + u) - (s + t) = u from by rw [← Nat.add_assoc, sub_left'], sub_left' t u]
    exact K.mul_comm _ _
  show K.add (K.add K.zero _) K.zero = _
  rw [h2, cv_as_sum']
  generalize sum (toSemi K) (fun t => K.mul (b t) (a (m - t))) (rng (m + 1)) = X
  lib_ring

/-- **Log-concavity defect of a convolution as a Cauchy–Binet sum.** -/
theorem conv_lc (a b : Nat → R) (k e : Nat) :
    sub K (K.mul (cv K b a (k + 1)) (cv K b a (k + 1))) (K.mul (cv K b a k) (cv K b a (k + 2)))
      = sum (toSemi K) (fun j => sum (toSemi K) (fun j' => K.mul (lt K j j')
          (K.mul (det2A K (tz K a) (k + 1) (k + 2) j j') (det2B K (tz K b) j j' 0 1))) (rng (k + 3 + e))) (rng (k + 3 + e)) := by
  rw [← cauchy_binet2 K (k + 3 + e) (tz K a) (tz K b) (k + 1) (k + 2) 0 1]
  unfold mm
  have m10 := tz_mm K a b 0 (k + 1) (e + 1)
  have m21 := tz_mm K a b 1 (k + 1) e
  have m11 := tz_mm K a b 1 k (e + 1)
  have m20 := tz_mm K a b 0 (k + 2) e
  rw [show 0 + (k + 1 + 1) + (e + 1) = k + 3 + e by lib_nat, show 0 + (k + 1) = k + 1 by lib_nat] at m10
  rw [show 1 + (k + 1 + 1) + e = k + 3 + e by lib_nat, show 1 + (k + 1) = k + 2 by lib_nat] at m21
  rw [show 1 + (k + 1) + (e + 1) = k + 3 + e by lib_nat, show 1 + k = k + 1 by lib_nat] at m11
  rw [show 0 + (k + 2 + 1) + e = k + 3 + e by lib_nat, show 0 + (k + 2) = k + 2 by lib_nat] at m20
  rw [m10, m21, m11, m20]

end LibToeplitzLC

#print axioms LibToeplitzLC.tz_mm
#print axioms LibToeplitzLC.conv_lc

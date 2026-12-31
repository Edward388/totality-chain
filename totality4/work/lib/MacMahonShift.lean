/-
  lib/MacMahonShift.lean — T46 shared library (G1050b): coefficient formula of the shifted finite Jacobi triple product
  (base q, multiplied by q^C), any commutative ring.

    Fs, Gs           the two factors of q-Vandermonde (LibQVander.qvander with x = q, m = n = N)
    key_exp_s        exponent arithmetic (N = b + e)
    shift_scaled     q^C · Σ_{b≤N} q^{tri(b+k) + (b+k) + tri b}[N; b+k]_q[N; b]_q = q^C · q^{tri(k+1)}[2N; N+k]_q
                     (C = tri N + N k, k ≤ N)
  The left sum is the z^k coefficient of Π_{n=1}^{N}(1 + z qⁿ) · Π_{n<N}(1 + w qⁿ) with zw = 1 (rothe twice), i.e. of the
  shifted product Π_{n≥1}(1 + z qⁿ)(1 + z⁻¹ qⁿ⁻¹) = Σ_k q^{k(k+1)/2} zᵏ / (q;q)_∞ in finite form — the base-q triple product
  needed for the quintuple product (G1050). Same scheme as LibMacMahon (base q²). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MacMahon

namespace LibMacMahonShift
open DetChain LibRing LibSum LibSemi LibNewton LibQBinom LibQBinomSym LibQVander LibJTPFinite LibMacMahon

variable {R : Type} (K : CRing R)

def Fs (q : R) (N i : Nat) : R := K.mul (K.mul (pw K q (tri i)) (gb K q N i)) (pw K K.one i)
def Gs (q : R) (N b : Nat) : R := K.mul (K.mul (pw K q (tri b)) (gb K q N b)) (pw K (pw K q N) b)

theorem key_exp_s (b e k : Nat) :
    (tri (b + e) + (b + e) * k) + (tri (b + k) + (b + k) + tri b)
      = k + (tri e + (tri (b + k) + (b + e) * (b + k))) := by
  rw [tri_add b e]
  have e1 : (b + e) * (b + k) = b * b + b * k + e * b + e * k := by lib_nat
  rw [e1, ← tri_sq b]
  lib_nat

theorem term_eq_s (q : R) (b e k : Nat) :
    K.mul (pw K q (tri (b + e) + (b + e) * k))
      (K.mul (pw K q (tri (b + k) + (b + k) + tri b)) (K.mul (gb K q (b + e) (b + k)) (gb K q (b + e) b)))
    = K.mul (pw K q k) (K.mul (Fs K q (b + e) (b + e - b)) (Gs K q (b + e) (b + e + k - (b + e - b)))) := by
  rw [sub_left' b e, show b + e + k - e = b + k by rw [show b + e + k = (b + k) + e by lib_nat, sub_right']]
  unfold Fs Gs
  have hs := gb_symm K q (e + b) e b rfl
  rw [Nat.add_comm e b] at hs
  rw [hs, pw_one', pw_pw]
  generalize gb K q (b + e) (b + k) = g1
  generalize gb K q (b + e) b = g2
  calc K.mul (pw K q (tri (b + e) + (b + e) * k)) (K.mul (pw K q (tri (b + k) + (b + k) + tri b)) (K.mul g1 g2))
      = K.mul (pw K q ((tri (b + e) + (b + e) * k) + (tri (b + k) + (b + k) + tri b))) (K.mul g1 g2) := by
        rw [pw_add' K q (tri (b + e) + (b + e) * k) (tri (b + k) + (b + k) + tri b)]; lib_ring
    _ = K.mul (pw K q (k + (tri e + (tri (b + k) + (b + e) * (b + k))))) (K.mul g1 g2) := by
        rw [key_exp_s b e k]
    _ = _ := by
        rw [pw_add' K q k, pw_add' K q (tri e), pw_add' K q (tri (b + k))]; lib_ring

/-- **Shifted MacMahon coefficient formula (multiplied by q^C).** -/
theorem shift_scaled (q : R) (N k : Nat) (hk : k ≤ N) :
    K.mul (pw K q (tri N + N * k))
      (sum (toSemi K) (fun b => K.mul (pw K q (tri (b + k) + (b + k) + tri b))
        (K.mul (gb K q N (b + k)) (gb K q N b))) (rng (N + 1)))
    = K.mul (pw K q (tri N + N * k)) (K.mul (pw K q (tri (k + 1))) (gb K q (N + N) (N + k))) := by
  have eR : K.mul (pw K q (tri N + N * k)) (K.mul (pw K q (tri (k + 1))) (gb K q (N + N) (N + k)))
      = K.mul (pw K q k) (K.mul (pw K q (tri (N + k))) (gb K q (N + N) (N + k))) := by
    have ex : tri N + N * k + tri (k + 1) = k + tri (N + k) := by
      rw [tri_add N k]; show tri N + N * k + (tri k + k) = _; lib_nat
    have h1 : K.mul (pw K q (tri N + N * k)) (K.mul (pw K q (tri (k + 1))) (gb K q (N + N) (N + k)))
        = K.mul (pw K q (tri N + N * k + tri (k + 1))) (gb K q (N + N) (N + k)) := by
      rw [pw_add' K q _ (tri (k + 1))]; lib_ring
    rw [h1, ex, pw_add']; lib_ring
  have qv : K.mul (pw K q (tri (N + k))) (gb K q (N + N) (N + k)) = cv K (Fs K q N) (Gs K q N) (N + k) :=
    qvander K q N N (N + k) (Nat.add_le_add_left hk N)
  have hz : sum (toSemi K) (fun j => K.mul (Fs K q N (N + 1 + j)) (Gs K q N (N + k - (N + 1 + j)))) (rng k) = K.zero := by
    rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by
      unfold Fs
      rw [gb_above K q N (N + 1 + j) (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_add_right _ _))]; lib_ring)]
    exact sum_zero (toSemi K) _
  have hsum : cv K (Fs K q N) (Gs K q N) (N + k)
      = sum (toSemi K) (fun i => K.mul (Fs K q N i) (Gs K q N (N + k - i))) (rng (N + 1)) := by
    rw [cv_as_sum', show N + k + 1 = (N + 1) + k by lib_nat, sum_rng_add, hz]
    exact (K.add_comm _ _).trans (K.zero_add _)
  rw [eR, qv, hsum, sum_rev K (fun i => K.mul (Fs K q N i) (Gs K q N (N + k - i))) N]
  refine (mul_sum (toSemi K) _ _ _).trans ((sum_ext_mem (toSemi K) _ _ _ (fun b hb => ?_)).trans (mul_sum (toSemi K) _ _ _).symm)
  obtain ⟨e, hN⟩ := le_add_of_lt_succ (LibBinom.mem_rng hb)
  rw [hN]
  exact term_eq_s K q b e k

end LibMacMahonShift

#print axioms LibMacMahonShift.key_exp_s
#print axioms LibMacMahonShift.shift_scaled

#print axioms LibMacMahonShift.term_eq_s

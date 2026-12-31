/-
  lib/MacMahon.lean — T46 shared library (G919c): coefficient formula of MacMahon's finite Jacobi triple product (multiplied by q^C), any commutative ring.

    tri_add           tri (m+n) = tri m + tri n + mn
    cv_as_sum'        cv f g j = Σ_{i≤j} f i · g (j − i)
    sum_rev           Σ_{i≤n} h i = Σ_{i≤n} h (n − i)
    key_exp           exponent arithmetic (N = b + e in terms of b, e, k)
    macmahon_scaled   q^C · Σ_{b≤N} q^{(b+k)²+b²}[N; b+k][N; b] = q^C · q^{k²}[2N; N+k]     (x = q², C = 2tri N + 2Nk, k ≤ N)
  The left sum is jtp_two (LibJTPFinite) with zw = 1, collecting the coefficient of z^k. In the truncated ring with q = X, LibTPShift.cancel_Xpow
  cancels q^C, giving the coefficient formula of the MacMahon form Π_{n≤N}(1 + q^{2n−1}z)(1 + q^{2n−1}/z) = Σ_k q^{k²}[2N; N+k]_{q²} zᵏ (agent3 request).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QVander
import lib.QBinomSym
import lib.Binom

namespace LibMacMahon
open DetChain LibRing LibSum LibSemi LibNewton LibQBinom LibQBinomSym LibQVander LibJTPFinite

variable {R : Type} (K : CRing R)

theorem tri_add (m : Nat) : ∀ n, tri (m + n) = tri m + tri n + m * n
  | 0 => by show tri m = tri m + 0 + m * 0; lib_nat
  | n + 1 => by
    show tri (m + n) + (m + n) = tri m + (tri n + n) + m * (n + 1)
    rw [tri_add m n]; lib_nat

theorem cv_as_sum' : ∀ (k : Nat) (f g : Nat → R), cv K f g k = sum (toSemi K) (fun j => K.mul (f j) (g (k - j))) (rng (k + 1))
  | 0, f, g => by
    show K.mul (f 0) (g 0) = K.add (K.mul (f 0) (g 0)) K.zero; generalize K.mul (f 0) (g 0) = a; lib_ring
  | k + 1, f, g => by
    rw [sum_head K _ (k + 1)]
    show K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k) = _
    rw [cv_as_sum' k (fun i => f (i + 1)) g]
    exact congrArg (K.add _) (sum_ext (toSemi K) _ _ (fun i => by
      show K.mul (f (i + 1)) (g (k - i)) = K.mul (f (i + 1)) (g (k + 1 - (i + 1))); rw [Nat.succ_sub_succ]) _)

/-- Reversal. -/
theorem sum_rev (h : Nat → R) : ∀ n, sum (toSemi K) h (rng (n + 1)) = sum (toSemi K) (fun i => h (n - i)) (rng (n + 1))
  | 0 => rfl
  | n + 1 => by
    rw [sum_head K (fun i => h (n + 1 - i)) (n + 1)]
    have e : sum (toSemi K) (fun j => h (n + 1 - (j + 1))) (rng (n + 1)) = sum (toSemi K) (fun j => h (n - j)) (rng (n + 1)) :=
      sum_ext (toSemi K) _ _ (fun j => by rw [Nat.succ_sub_succ]) _
    rw [e, ← sum_rev h n, sum_rng_succ]
    show K.add (sum (toSemi K) h (rng (n + 1))) (h (n + 1)) = K.add (h (n + 1 - 0)) (sum (toSemi K) h (rng (n + 1)))
    rw [Nat.sub_zero, K.add_comm]

theorem pw_sq (q : R) (n : Nat) : pw K (K.mul q q) n = pw K q (n + n) := by
  rw [pw_mul', pw_add']

theorem pw_pw (a : R) (m : Nat) : ∀ n, pw K (pw K a m) n = pw K a (m * n)
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K (pw K a m) n) (pw K a m) = pw K a (m * n + m)
    rw [pw_pw a m n, pw_add']

theorem pw_one' : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul (pw K K.one n) K.one = K.one; rw [pw_one' n]; lib_ring

/-- Exponent arithmetic (N = b + e). -/
theorem key_exp (b e k : Nat) :
    (tri (b + e) + tri (b + e) + ((b + e) * k + (b + e) * k)) + ((b + k) * (b + k) + b * b)
      = k + ((tri e + tri e) + ((tri (b + k) + tri (b + k)) + ((b + e) * (b + k) + (b + e) * (b + k)))) := by
  rw [tri_add b e, tri_add b k]
  have e1 : (b + k) * (b + k) = b * b + (b * k + b * k) + k * k := by lib_nat
  rw [e1, ← tri_sq k]
  lib_nat

theorem exists_add {b N : Nat} (h : b ≤ N) : ∃ e, N = b + e := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨e, he⟩ := ih; exact ⟨e + 1, by rw [he]; rfl⟩

theorem le_add_of_lt_succ {b N : Nat} (h : b < N + 1) : ∃ e, N = b + e :=
  exists_add (Nat.le_of_lt_succ h)

theorem sub_left' : ∀ b e : Nat, b + e - b = e
  | 0, e => by rw [Nat.zero_add]; rfl
  | b + 1, e => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact sub_left' b e

theorem sub_right' (n : Nat) : ∀ e : Nat, n + e - e = n
  | 0 => rfl
  | e + 1 => by show (n + e) + 1 - (e + 1) = n; rw [Nat.succ_sub_succ]; exact sub_right' n e

def Fq (q : R) (N i : Nat) : R := K.mul (K.mul (pw K (K.mul q q) (tri i)) (gb K (K.mul q q) N i)) (pw K K.one i)
def Gq (q : R) (N b : Nat) : R := K.mul (K.mul (pw K (K.mul q q) (tri b)) (gb K (K.mul q q) N b)) (pw K (pw K (K.mul q q) N) b)

/-- Termwise (N = b + e). -/
theorem term_eq (q : R) (b e k : Nat) :
    K.mul (pw K q (tri (b + e) + tri (b + e) + ((b + e) * k + (b + e) * k)))
      (K.mul (pw K q ((b + k) * (b + k) + b * b)) (K.mul (gb K (K.mul q q) (b + e) (b + k)) (gb K (K.mul q q) (b + e) b)))
    = K.mul (pw K q k) (K.mul (Fq K q (b + e) (b + e - b)) (Gq K q (b + e) (b + e + k - (b + e - b)))) := by
  rw [sub_left' b e, show b + e + k - e = b + k by rw [show b + e + k = (b + k) + e by lib_nat, sub_right']]
  unfold Fq Gq
  have hs := gb_symm K (K.mul q q) (e + b) e b rfl
  rw [Nat.add_comm e b] at hs
  rw [hs, pw_one', pw_pw, pw_sq, pw_sq, pw_sq]
  generalize gb K (K.mul q q) (b + e) (b + k) = g1
  generalize gb K (K.mul q q) (b + e) b = g2
  calc K.mul (pw K q (tri (b + e) + tri (b + e) + ((b + e) * k + (b + e) * k))) (K.mul (pw K q ((b + k) * (b + k) + b * b)) (K.mul g1 g2))
      = K.mul (pw K q ((tri (b + e) + tri (b + e) + ((b + e) * k + (b + e) * k)) + ((b + k) * (b + k) + b * b))) (K.mul g1 g2) := by
        rw [pw_add' K q (tri (b + e) + tri (b + e) + ((b + e) * k + (b + e) * k)) ((b + k) * (b + k) + b * b)]; lib_ring
    _ = K.mul (pw K q (k + ((tri e + tri e) + ((tri (b + k) + tri (b + k)) + ((b + e) * (b + k) + (b + e) * (b + k)))))) (K.mul g1 g2) := by
        rw [key_exp b e k]
    _ = _ := by
        rw [pw_add' K q k, pw_add' K q (tri e + tri e), pw_add' K q (tri (b + k) + tri (b + k))]; lib_ring

/-- **MacMahon coefficient formula (multiplied by q^C).** -/
theorem macmahon_scaled (q : R) (N k : Nat) (hk : k ≤ N) :
    K.mul (pw K q (tri N + tri N + (N * k + N * k)))
      (sum (toSemi K) (fun b => K.mul (pw K q ((b + k) * (b + k) + b * b))
        (K.mul (gb K (K.mul q q) N (b + k)) (gb K (K.mul q q) N b))) (rng (N + 1)))
    = K.mul (pw K q (tri N + tri N + (N * k + N * k))) (K.mul (pw K q (k * k)) (gb K (K.mul q q) (N + N) (N + k))) := by
  have eR : K.mul (pw K q (tri N + tri N + (N * k + N * k))) (K.mul (pw K q (k * k)) (gb K (K.mul q q) (N + N) (N + k)))
      = K.mul (pw K q k) (K.mul (pw K (K.mul q q) (tri (N + k))) (gb K (K.mul q q) (N + N) (N + k))) := by
    rw [pw_sq]
    have ex : tri N + tri N + (N * k + N * k) + k * k = k + (tri (N + k) + tri (N + k)) := by
      rw [tri_add N k, ← tri_sq k]; lib_nat
    have h1 : K.mul (pw K q (tri N + tri N + (N * k + N * k))) (K.mul (pw K q (k * k)) (gb K (K.mul q q) (N + N) (N + k)))
        = K.mul (pw K q (tri N + tri N + (N * k + N * k) + k * k)) (gb K (K.mul q q) (N + N) (N + k)) := by
      rw [pw_add' K q _ (k * k)]; lib_ring
    rw [h1, ex, pw_add']; lib_ring
  have qv : K.mul (pw K (K.mul q q) (tri (N + k))) (gb K (K.mul q q) (N + N) (N + k)) = cv K (Fq K q N) (Gq K q N) (N + k) :=
    qvander K (K.mul q q) N N (N + k) (Nat.add_le_add_left hk N)
  have hz : sum (toSemi K) (fun j => K.mul (Fq K q N (N + 1 + j)) (Gq K q N (N + k - (N + 1 + j)))) (rng k) = K.zero := by
    rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by
      unfold Fq
      rw [gb_above K (K.mul q q) N (N + 1 + j) (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_add_right _ _))]; lib_ring)]
    exact sum_zero (toSemi K) _
  have hsum : cv K (Fq K q N) (Gq K q N) (N + k)
      = sum (toSemi K) (fun i => K.mul (Fq K q N i) (Gq K q N (N + k - i))) (rng (N + 1)) := by
    rw [cv_as_sum', show N + k + 1 = (N + 1) + k by lib_nat, sum_rng_add, hz]
    exact (K.add_comm _ _).trans (K.zero_add _)
  rw [eR, qv, hsum, sum_rev K (fun i => K.mul (Fq K q N i) (Gq K q N (N + k - i))) N]
  refine (mul_sum (toSemi K) _ _ _).trans ((sum_ext_mem (toSemi K) _ _ _ (fun b hb => ?_)).trans (mul_sum (toSemi K) _ _ _).symm)
  obtain ⟨e, hN⟩ := le_add_of_lt_succ (LibBinom.mem_rng hb)
  rw [hN]
  exact term_eq K q b e k

end LibMacMahon

#print axioms LibMacMahon.tri_add
#print axioms LibMacMahon.cv_as_sum'
#print axioms LibMacMahon.sum_rev
#print axioms LibMacMahon.key_exp
#print axioms LibMacMahon.term_eq
#print axioms LibMacMahon.exists_add
#print axioms LibMacMahon.le_add_of_lt_succ
#print axioms LibMacMahon.macmahon_scaled

#print axioms LibMacMahon.pw_sq
#print axioms LibMacMahon.pw_pw
#print axioms LibMacMahon.pw_one'
#print axioms LibMacMahon.sub_left'
#print axioms LibMacMahon.sub_right'

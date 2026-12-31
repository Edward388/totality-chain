/-
  lib/QVander.lean — T46 shared library (G918): q-Vandermonde (convolution form), by comparing coefficients in the truncated polynomial ring.

    prodF_split     Π_{i<m+n} f = Π_{i<m} f · Π_{i<n} f(m+i)
    P_split         P(m+n)(t) = P(m)(t)·P(n)(xᵐt)
    iota_pw, iota_gb   the constant embedding ι commutes with powers and Gaussian binomials
    coeff_above     coefficients beyond N of a truncated ring element are 0
    S_eval          Σ_{j<L} c_j δ_{jk} = c_k (c is 0 from L on)
    qvander         x^{tri k}[m+n; k] = Σ_{a+b=k} (x^{tri a}[m;a])·(x^{tri b}[n;b](xᵐ)ᵇ)    (k ≤ m+n; cv form)
  Method: Rothe (LibQBinom.rothe) holds in any commutative ring, so set t := X in the truncated ring R[X]/(X^{m+n+1}) and compare the Xᵏ coefficients of both sides of P_split.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JTPFinite
import lib.TPChar

namespace LibQVander
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibNewton LibCvAlg LibTPoly LibTPChar

variable {R : Type} (K : CRing R)

theorem prodF_split (f : Nat → R) (m : Nat) : ∀ n, prodF K f (m + n) = K.mul (prodF K f m) (prodF K (fun i => f (m + i)) n)
  | 0 => by show prodF K f m = K.mul (prodF K f m) K.one; lib_ring
  | n + 1 => by
    show K.mul (prodF K f (m + n)) (f (m + n)) = K.mul (prodF K f m) (K.mul (prodF K (fun i => f (m + i)) n) (f (m + n)))
    rw [prodF_split f m n]; lib_ring

/-- **Product splitting.** -/
theorem P_split (x : R) (m n : Nat) (t : R) : P K x (m + n) t = K.mul (P K x m t) (P K x n (K.mul (pw K x m) t)) := by
  rw [P_eq_prodF, P_eq_prodF, P_eq_prodF, prodF_split]
  refine congrArg (K.mul _) (prodF_ext K _ _ (fun i => ?_) n)
  show K.add K.one (K.mul (pw K x (m + i)) t) = K.add K.one (K.mul (pw K x i) (K.mul (pw K x m) t))
  rw [pw_add' K x m i]; lib_ring

variable (N : Nat)

theorem iota_pw (x : R) : ∀ j, iota K N (pw K x j) = pw (tpR K N) (iota K N x) j
  | 0 => iota_one K N
  | j + 1 => by
    show iota K N (K.mul (pw K x j) x) = (tpR K N).mul (pw (tpR K N) (iota K N x) j) (iota K N x)
    rw [iota_mul, iota_pw x j]

theorem iota_gb (x : R) : ∀ m j, gb (tpR K N) (iota K N x) m j = iota K N (gb K x m j)
  | 0, 0 => (iota_one K N).symm
  | 0, _ + 1 => (iota_zero K N).symm
  | m + 1, 0 => iota_gb x m 0
  | m + 1, j + 1 => by
    show (tpR K N).add ((tpR K N).mul (pw (tpR K N) (iota K N x) (j + 1)) (gb (tpR K N) (iota K N x) m (j + 1)))
        (gb (tpR K N) (iota K N x) m j)
      = iota K N (K.add (K.mul (pw K x (j + 1)) (gb K x m (j + 1))) (gb K x m j))
    rw [iota_gb x m (j + 1), iota_gb x m j, ← iota_pw, ← iota_mul, ← iota_add]

theorem coeff_above : ∀ (N : Nat) (A : TP R N) (i : Nat), N < i → coeff K N A i = K.zero
  | 0, _, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _, _ + 1, _ => rfl
  | _ + 1, _, 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, A, i + 1, h => coeff_above N A.2 i (Nat.lt_of_succ_lt_succ h)

/-- Σ_{j<L} c_j δ_{jk}. -/
def S (c : Nat → R) (L k : Nat) : R := sum (toSemi K) (fun j => K.mul (c j) (dj K j k)) (rng L)

theorem dj_self (k : Nat) : dj K k k = K.one := by
  show LibLegSum.indK (toSemi K) (decide (k = k)) = K.one
  rw [decide_eq_true (rfl : k = k)]; rfl

theorem dj_ne (j k : Nat) (h : k ≠ j) : dj K j k = K.zero := by
  show LibLegSum.indK (toSemi K) (decide (k = j)) = K.zero
  rw [decide_eq_false h]; rfl

theorem S_low (c : Nat → R) (k : Nat) : ∀ L, L ≤ k → S K c L k = K.zero
  | 0, _ => rfl
  | L + 1, h => by
    unfold S; rw [sum_rng_succ]
    show (toSemi K).add (S K c L k) (K.mul (c L) (dj K L k)) = K.zero
    rw [S_low c k L (Nat.le_of_succ_le h), dj_ne K L k (fun e => Nat.lt_irrefl L (e ▸ h))]
    show K.add K.zero (K.mul (c L) K.zero) = K.zero; lib_ring

theorem S_high (c : Nat → R) (k : Nat) : ∀ L, k < L → S K c L k = c k
  | 0, h => absurd h (Nat.not_lt_zero k)
  | L + 1, h => by
    unfold S; rw [sum_rng_succ]
    show (toSemi K).add (S K c L k) (K.mul (c L) (dj K L k)) = c k
    cases Nat.lt_or_ge k L with
    | inl hl =>
      rw [S_high c k L hl, dj_ne K L k (fun e => Nat.lt_irrefl L (e ▸ hl))]
      show K.add (c k) (K.mul (c L) K.zero) = c k; lib_ring
    | inr hg =>
      have e : k = L := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [S_low K c k L (e ▸ Nat.le_refl k), e, dj_self]
      show K.add K.zero (K.mul (c L) K.one) = c L; lib_ring

/-- A c that is 0 from L on passes through S unchanged. -/
theorem S_eval (c : Nat → R) (L : Nat) (hc : ∀ i, L ≤ i → c i = K.zero) (k : Nat) : S K c L k = c k := by
  cases Nat.lt_or_ge k L with
  | inl h => exact S_high K c k L h
  | inr h => rw [S_low K c k L h, hc k h]

/-- Reading coefficients: coeff (Σ_{j<L} ι(c_j) Xʲ) k = S c L k. -/
theorem coeff_poly (c : Nat → R) (L k : Nat) (hk : k ≤ N) :
    coeff K N (sum (toSemi (tpR K N)) (fun j => (tpR K N).mul (iota K N (c j)) (pw (tpR K N) (X K N) j)) (rng L)) k
      = S K c L k := by
  rw [coeff_sum K N _ k hk]
  exact sum_ext (toSemi K) _ _ (fun j => by rw [coeff_iota_mul K N _ _ k hk, coeff_X_pow K N j k hk]) _

/-- Rothe in the truncated ring with t = ι(u)·X. -/
theorem rothe_iota (x u : R) (M : Nat) :
    P (tpR K N) (iota K N x) M ((tpR K N).mul (iota K N u) (X K N))
      = sum (toSemi (tpR K N)) (fun j => (tpR K N).mul (iota K N (K.mul (K.mul (pw K x (tri j)) (gb K x M j)) (pw K u j)))
          (pw (tpR K N) (X K N) j)) (rng (M + 1)) := by
  rw [rothe]
  refine sum_ext (toSemi (tpR K N)) _ _ (fun j => ?_) _
  rw [pw_mul' (tpR K N), ← iota_pw, ← iota_pw, iota_gb, iota_mul, iota_mul]
  lib_ring

/-- The Gaussian binomial coefficient sequence is 0 from M+1 on. -/
theorem coef_vanish (x u : R) (M : Nat) :
    ∀ i, M + 1 ≤ i → K.mul (K.mul (pw K x (tri i)) (gb K x M i)) (pw K u i) = K.zero := by
  intro i hi
  rw [gb_above K x M i hi]; lib_ring

theorem pw_one : ∀ k, pw K K.one k = K.one
  | 0 => rfl
  | k + 1 => by show K.mul (pw K K.one k) K.one = K.one; rw [pw_one k]; lib_ring

/-- **q-Vandermonde (convolution form).** -/
theorem qvander (x : R) (m n k : Nat) (hk : k ≤ m + n) :
    K.mul (pw K x (tri k)) (gb K x (m + n) k)
      = cv K (fun a => K.mul (K.mul (pw K x (tri a)) (gb K x m a)) (pw K K.one a))
          (fun b => K.mul (K.mul (pw K x (tri b)) (gb K x n b)) (pw K (pw K x m) b)) k := by
  let T := tpR K (m + n)
  have hsplit := P_split T (iota K (m + n) x) m n (T.mul (iota K (m + n) K.one) (X K (m + n)))
  have h2 : T.mul (pw T (iota K (m + n) x) m) (T.mul (iota K (m + n) K.one) (X K (m + n)))
      = T.mul (iota K (m + n) (pw K x m)) (X K (m + n)) := by
    rw [← iota_pw, ← T.mul_assoc, ← iota_mul]
    show T.mul (iota K (m + n) (K.mul (pw K x m) K.one)) _ = _
    rw [show K.mul (pw K x m) K.one = pw K x m by lib_ring]
  rw [h2, rothe_iota, rothe_iota, rothe_iota] at hsplit
  have hc := congrArg (fun A => coeff K (m + n) A k) hsplit
  rw [coeff_poly K (m + n) _ _ k hk, coeff_mul K (m + n) _ _ k hk] at hc
  rw [S_eval K _ _ (coef_vanish K x K.one (m + n)) k] at hc
  have e1 : K.mul (K.mul (pw K x (tri k)) (gb K x (m + n) k)) (pw K K.one k) = K.mul (pw K x (tri k)) (gb K x (m + n) k) := by
    rw [pw_one K k]
    lib_ring
  rw [← e1, hc]
  refine cv_ext K k _ _ _ _ (fun i => ?_) (fun i => ?_)
  · cases Nat.lt_or_ge (m + n) i with
    | inl h => rw [coeff_above K (m + n) _ i h, (coef_vanish K x K.one m i (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right m n)) h))]
    | inr h => rw [coeff_poly K (m + n) _ _ i h, S_eval K _ _ (coef_vanish K x K.one m) i]
  · cases Nat.lt_or_ge (m + n) i with
    | inl h => rw [coeff_above K (m + n) _ i h, (coef_vanish K x (pw K x m) n i (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left n m)) h))]
    | inr h => rw [coeff_poly K (m + n) _ _ i h, S_eval K _ _ (coef_vanish K x (pw K x m) n) i]

end LibQVander

#print axioms LibQVander.prodF_split
#print axioms LibQVander.P_split
#print axioms LibQVander.iota_gb
#print axioms LibQVander.coeff_above
#print axioms LibQVander.S_eval
#print axioms LibQVander.rothe_iota
#print axioms LibQVander.qvander

#print axioms LibQVander.iota_pw
#print axioms LibQVander.dj_self
#print axioms LibQVander.dj_ne
#print axioms LibQVander.S_low
#print axioms LibQVander.S_high
#print axioms LibQVander.coeff_poly
#print axioms LibQVander.coef_vanish
#print axioms LibQVander.pw_one

/-
  ym/SU2CharExp — T45, S3: the character expansion of the SU(2) Wilson weight e^{β χ₁/2} and rational bounds on its
  coefficients.

  With t = β/2 and y = χ₁ = tr U: I(e^{t y} χ_n) = Σ_m t^m/m! · I(y^m χ_n) = Σ_m t^m/m! · P(m, 0, n) (S2: walk_chi);
  only m = n + 2k contribute (P(m,0,n) = 0 for m < n or m − n odd). So the character coefficient is
      c_n = Σ_k t^{n+2k}/(n+2k)! · P(n+2k, 0, n)          (truncated at k < K below; c_n = (n+1)·2I_{n+1}(β)/β).
  Combinatorics (ℕ):
    ch_fact       C(a+b, b) · a! · b! = (a+b)!
    fact_mul_le   a! · b! ≤ (a+b)!
    P_le_ch       P(n+2k, 0, n) ≤ C(n+2k, k)           (walks staying ≥ 0 are among all walks)
    key_nat       P(n+2k, 0, n) · n! · k! · k! ≤ (n+2k)!
  Ordered field (division by factorials):
    c_nonneg      0 ≤ c_n
    c0_ge_one     c_0 ≥ 1
    moment_chi    I(y^m χ_n) = P(m, 0, n)    (so c_n is the Haar integral of e^{ty} χ_n, term by term)
    c_bound       c_n ≤ Σ_k t^{n+2k}/(n! k! k!)   ( = (t^n/n!) Σ_k t^{2k}/(k!)², a truncated I₀(2t) )
    ratio_bound   0 ≤ c_n / c_0 ≤ Σ_k t^{n+2k}/(n! k! k!)  — the strong-coupling bound c_n/c_0 = O((β/2)^n/n!)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.SU2Char

namespace SU2CharExp

open DetChain SU2Haar SU2Char

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch n k + ch n (k + 1)

theorem ch_zero_r : ∀ n, ch n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem succ_ne (a : Nat) : a + 1 ≠ 0 := fun h => Nat.noConfusion h

theorem ch_self : ∀ n, ch n n = 1
  | 0 => rfl
  | n + 1 => by
    show ch n n + ch n (n + 1) = 1
    rw [ch_self n, ch_zero_gt n]
where
  ch_zero_gt : ∀ n, ch n (n + 1) = 0
    | 0 => rfl
    | n + 1 => by show ch n (n + 1) + ch n (n + 2) = 0; rw [ch_zero_gt n, ch_gt2 n]
  ch_gt2 : ∀ n, ch n (n + 2) = 0
    | 0 => rfl
    | n + 1 => by show ch n (n + 2) + ch n (n + 3) = 0; rw [ch_gt2 n, ch_gt3 n]
  ch_gt3 : ∀ n, ch n (n + 3) = 0 := fun n => ch_gt n 3 (Nat.succ_pos 2)
  ch_gt : ∀ n j, 0 < j → ch n (n + j) = 0
    | 0, 0, h => absurd h (Nat.lt_irrefl 0)
    | 0, _ + 1, _ => rfl
    | n + 1, j, h => by
      have e1 : n + 1 + j = (n + j) + 1 := by lib_nat
      rw [e1]
      cases j with
      | zero => exact absurd h (Nat.lt_irrefl 0)
      | succ j =>
        show ch n (n + (j + 1)) + ch n (n + (j + 1) + 1) = 0
        rw [ch_gt n (j + 1) h, show n + (j + 1) + 1 = n + (j + 2) by lib_nat, ch_gt n (j + 2) (Nat.succ_pos _)]

/-- one step of `C(a+b, b) · a! · b! = (a+b)!`, given the identity one level down -/
theorem ch_fact_step (N : Nat) (ih : ∀ a b, a + b = N → ch (a + b) b * fact a * fact b = fact (a + b)) :
    ∀ a b, a + b = N + 1 → ch (a + b) b * fact a * fact b = fact (a + b)
  | a, 0, _ => by
    rw [Nat.add_zero, ch_zero_r]; show 1 * fact a * 1 = fact a; lib_nat
  | 0, b + 1, _ => by
    rw [Nat.zero_add, ch_self]
    show 1 * 1 * fact (b + 1) = fact (b + 1); lib_nat
  | a + 1, b + 1, h => by
    have hN : a + b + 1 = N := by
      have : a + 1 + (b + 1) = (a + b + 1) + 1 := by lib_nat
      rw [this] at h; exact Nat.succ.inj h
    have h1 : (a + 1) + b = a + b + 1 := by lib_nat
    have h2 : a + (b + 1) = a + b + 1 := by lib_nat
    have f1 := ih (a + 1) b (by rw [h1]; exact hN)
    have f2 := ih a (b + 1) (by rw [h2]; exact hN)
    rw [h1] at f1
    rw [h2] at f2
    have e : a + 1 + (b + 1) = a + b + 1 + 1 := by lib_nat
    rw [e]
    show (ch (a + b + 1) b + ch (a + b + 1) (b + 1)) * (fact a * (a + 1)) * (fact b * (b + 1))
      = fact (a + b + 1) * (a + b + 1 + 1)
    have g1 : ch (a + b + 1) b * (fact a * (a + 1)) * (fact b * (b + 1)) = fact (a + b + 1) * (b + 1) := by
      rw [← f1]; show _ = ch (a + b + 1) b * (fact a * (a + 1)) * fact b * (b + 1); lib_nat
    have g2 : ch (a + b + 1) (b + 1) * (fact a * (a + 1)) * (fact b * (b + 1)) = fact (a + b + 1) * (a + 1) := by
      rw [← f2]; show _ = ch (a + b + 1) (b + 1) * fact a * (fact b * (b + 1)) * (a + 1); lib_nat
    have dist : ∀ x y A B : Nat, (x + y) * A * B = x * A * B + y * A * B := fun x y A B => by lib_nat
    rw [dist, g1, g2]
    lib_nat

/-- `C(a+b, b) · a! · b! = (a+b)!` -/
theorem ch_fact (N : Nat) : ∀ a b, a + b = N → ch (a + b) b * fact a * fact b = fact (a + b) := by
  induction N with
  | zero =>
    intro a b h
    cases b with
    | zero => rw [Nat.add_zero, ch_zero_r]; show 1 * fact a * 1 = fact a; lib_nat
    | succ b => exact absurd (show a + b + 1 = 0 by rw [← h]; lib_nat) (succ_ne _)
  | succ N ih => exact ch_fact_step N ih

theorem ch_pos : ∀ n k, k ≤ n → 1 ≤ ch n k
  | n, 0, _ => by rw [ch_zero_r]; exact Nat.le_refl 1
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, k + 1, h => by
    show 1 ≤ ch n k + ch n (k + 1)
    exact Nat.le_trans (ch_pos n k (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

theorem fact_mul_le (a b : Nat) : fact a * fact b ≤ fact (a + b) := by
  rw [← ch_fact (a + b) a b rfl]
  have := ch_pos (a + b) b (Nat.le_add_left b a)
  have h := Nat.mul_le_mul_right (fact a * fact b) this
  rw [Nat.one_mul] at h
  have e : ch (a + b) b * fact a * fact b = ch (a + b) b * (fact a * fact b) := by lib_nat
  rw [e]; exact h

/-- **I(y^m χ_n) = P(m, 0, n)**: the Haar moments of y^m against the characters are walk counts. -/
theorem moment_chi {R : Type} (K : CRing R) (m n : Nat) : Im K m (chiC K n) = cN K (P m 0 n) := by
  have h : ∀ m (p : List R), Im K m p = dot K m p (fun i => cN K (P i 0 0)) := by
    intro m p
    induction p generalizing m with
    | nil => rfl
    | cons c p ih => show K.add _ (Im K (m + 1) p) = K.add _ (dot K (m + 1) p _); rw [ih (m + 1)]; rfl
  rw [h, walk_chi K 0 n m]

/-- walks cannot go further than their length -/
theorem P_far : ∀ m t, m < t → P m 0 t = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | m + 1, t, h => by
    cases t with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ t =>
      rw [(last_step m 0).1 t, P_far m t (Nat.lt_of_succ_lt_succ h),
        P_far m (t + 2) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_of_lt (Nat.lt_succ_self t)))]

/-- **Walks staying ≥ 0 are among all walks:** P(n+2k, 0, n) ≤ C(n+2k, k). -/
theorem P_le_ch : ∀ m n k, n + 2 * k = m → P m 0 n ≤ ch m k
  | 0, n, k, h => by
    cases n with
    | succ n => exact absurd (show n + 2 * k + 1 = 0 by rw [← h]; lib_nat) (succ_ne _)
    | zero =>
      cases k with
      | succ k => exact absurd (show 2 * k + 1 + 1 = 0 by rw [← h]; lib_nat) (succ_ne _)
      | zero => exact Nat.le_refl _
  | m + 1, 0, k, h => by
    -- P(m+1, 0, 0) = P(m, 0, 1), m = 1 + 2(k−1)
    rw [(last_step m 0).2]
    cases k with
    | zero => exact absurd (show m + 1 = 0 by rw [← h]) (succ_ne m)
    | succ k =>
      have hm : 1 + 2 * k = m := by
        have : 0 + 2 * (k + 1) = (1 + 2 * k) + 1 := by lib_nat
        rw [this] at h; exact Nat.succ.inj h
      have := P_le_ch m 1 k hm
      show P m 0 1 ≤ ch m k + ch m (k + 1)
      exact Nat.le_trans this (Nat.le_add_right _ _)
  | m + 1, n + 1, k, h => by
    rw [(last_step m 0).1 n]
    have hm : n + 2 * k = m := by
      have : n + 1 + 2 * k = (n + 2 * k) + 1 := by lib_nat
      rw [this] at h; exact Nat.succ.inj h
    have a1 := P_le_ch m n k hm
    cases k with
    | zero =>
      have z : P m 0 (n + 2) = 0 := P_far m (n + 2) (by rw [← hm]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _))
      rw [z, Nat.add_zero]
      show P m 0 n ≤ 1
      have := a1; rw [ch_zero_r] at this; exact this
    | succ k =>
      have a2 := P_le_ch m (n + 2) k (by rw [← hm]; lib_nat)
      show P m 0 n + P m 0 (n + 2) ≤ ch m k + ch m (k + 1)
      rw [Nat.add_comm (ch m k)]
      exact Nat.add_le_add a1 a2

/-- **P(n+2k, 0, n) · n! · k! · k! ≤ (n+2k)!** -/
theorem key_nat (n k : Nat) : P (n + 2 * k) 0 n * fact n * fact k * fact k ≤ fact (n + 2 * k) := by
  have e : n + 2 * k = (n + k) + k := by lib_nat
  have cf := ch_fact ((n + k) + k) (n + k) k rfl
  rw [← e] at cf
  have p1 := P_le_ch (n + 2 * k) n k rfl
  have m1 := fact_mul_le n k
  -- P n! k! k! ≤ P (n+k)! k! ≤ C (n+k)! k! = (n+2k)!
  have s1 : P (n + 2 * k) 0 n * fact n * fact k * fact k ≤ P (n + 2 * k) 0 n * fact (n + k) * fact k := by
    have e2 : P (n + 2 * k) 0 n * fact n * fact k * fact k = P (n + 2 * k) 0 n * (fact n * fact k) * fact k := by lib_nat
    rw [e2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m1)
  have s2 : P (n + 2 * k) 0 n * fact (n + k) * fact k ≤ ch (n + 2 * k) k * fact (n + k) * fact k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ p1)
  rw [cf] at s2
  exact Nat.le_trans s1 s2

/-! ## Coefficients in an ordered field -/

section Field
variable {R : Type} (K : CRing R) (O : YMChain.ORing K) (F : OField.OF K O)

open LinkIntegral

theorem cN_nn (h1 : O.le K.zero K.one) : ∀ n, O.le K.zero (cN K n)
  | 0 => O.le_refl _
  | n + 1 => by
    show O.le K.zero (K.add K.one (cN K n))
    have := O.add_le_add _ _ _ _ h1 (cN_nn h1 n); rw [K.zero_add] at this; exact this

theorem cN_mono (h1 : O.le K.zero K.one) (a b : Nat) (h : a ≤ b) : O.le (cN K a) (cN K b) := by
  obtain ⟨c, e⟩ := Nat.le.dest h
  rw [← e, cN_add]
  have := O.add_le_add _ _ _ _ (O.le_refl (cN K a)) (cN_nn K O h1 c)
  rw [add_zero'] at this; exact this

theorem cN_mul (a : Nat) : ∀ b, cN K (a * b) = K.mul (cN K a) (cN K b)
  | 0 => by show K.zero = K.mul (cN K a) K.zero; rw [mul_zero]
  | b + 1 => by
    show cN K (a * b + a) = K.mul (cN K a) (K.add K.one (cN K b))
    rw [cN_add, cN_mul a b]; lib_ring

theorem cN_one : cN K 1 = K.one := by show K.add K.one K.zero = K.one; rw [add_zero']

theorem fact_pos : ∀ n, 1 ≤ fact n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    show 1 ≤ fact n * (n + 1)
    exact Nat.mul_le_mul (fact_pos n) (Nat.succ_le_succ (Nat.zero_le n))

theorem pos_of_ge_one (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) (h : 1 ≤ n) :
    O.le K.zero (cN K n) ∧ cN K n ≠ K.zero := by
  have g := cN_mono K O h1 1 n h
  rw [cN_one] at g
  exact ⟨O.le_trans _ _ _ h1 g, fun e => h10 (O.le_antisymm _ _ (by rw [← e]; exact g) h1)⟩

/-- inverse uniqueness: `x y = 1 ⇒ y = x⁻¹` -/
theorem inv_uniq (x y : R) (hx : x ≠ K.zero) (h : K.mul x y = K.one) : y = F.inv x := by
  have e := F.mul_inv x hx
  calc y = K.mul y (K.mul x (F.inv x)) := by rw [e, K.mul_comm, K.one_mul]
    _ = K.mul (K.mul x y) (F.inv x) := by lib_ring
    _ = F.inv x := by rw [h, K.one_mul]

/-- `a·A⁻¹ ≤ b·B⁻¹` from `a·B ≤ b·A` (A, B > 0) -/
theorem frac_le (a b A B : R) (hA : O.le K.zero A) (hA0 : A ≠ K.zero) (hB : O.le K.zero B) (hB0 : B ≠ K.zero)
    (h : O.le (K.mul a B) (K.mul b A)) : O.le (K.mul a (F.inv A)) (K.mul b (F.inv B)) := by
  have m := O.mul_le_mul_right _ _ _ h (O.mul_nonneg _ _ (F.inv_pos A hA hA0) (F.inv_pos B hB hB0))
  have eL : K.mul (K.mul a B) (K.mul (F.inv A) (F.inv B)) = K.mul (K.mul a (F.inv A)) (K.mul B (F.inv B)) := by lib_ring
  have eR : K.mul (K.mul b A) (K.mul (F.inv A) (F.inv B)) = K.mul (K.mul b (F.inv B)) (K.mul A (F.inv A)) := by lib_ring
  rw [eL, eR, F.mul_inv B hB0, F.mul_inv A hA0, K.mul_comm _ K.one, K.one_mul, K.mul_comm _ K.one, K.one_mul] at m
  exact m

/-- `t^n / n!` -/
def w (t : R) (n : Nat) : R := K.mul (pwR K t n) (F.inv (cN K (fact n)))

/-- the k-th term of the character coefficient c_n -/
def term (t : R) (n k : Nat) : R := K.mul (w K O F t (n + 2 * k)) (cN K (P (n + 2 * k) 0 n))

/-- its bound `t^{n+2k} / (n! k! k!)` -/
def bnd (t : R) (n k : Nat) : R := K.mul (pwR K t (n + 2 * k)) (F.inv (cN K (fact n * fact k * fact k)))

/-- `c_n` truncated: Σ_{k<Kk} t^{n+2k}/(n+2k)! · P(n+2k, 0, n) -/
def cS (t : R) (n : Nat) : Nat → R
  | 0 => K.zero
  | Kk + 1 => K.add (cS t n Kk) (term K O F t n Kk)

def bS (t : R) (n : Nat) : Nat → R
  | 0 => K.zero
  | Kk + 1 => K.add (bS t n Kk) (bnd K O F t n Kk)

theorem term_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n k : Nat) :
    O.le K.zero (term K O F t n k) := by
  have pf := pos_of_ge_one K O h1 h10 _ (fact_pos (n + 2 * k))
  exact O.mul_nonneg _ _ (O.mul_nonneg _ _ (AreaLower.pw_nn K O t ht h1 _) (F.inv_pos _ pf.1 pf.2)) (cN_nn K O h1 _)

/-- **Termwise bound.** -/
theorem term_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n k : Nat) :
    O.le (term K O F t n k) (bnd K O F t n k) := by
  let m := n + 2 * k
  have e : term K O F t n k = K.mul (K.mul (pwR K t m) (cN K (P m 0 n))) (F.inv (cN K (fact m))) := by
    show K.mul (K.mul (pwR K t m) (F.inv (cN K (fact m)))) (cN K (P m 0 n)) = _
    lib_ring
  rw [e]
  have pA := pos_of_ge_one K O h1 h10 _ (fact_pos m)
  have pB := pos_of_ge_one K O h1 h10 (fact n * fact k * fact k)
    (Nat.mul_le_mul (Nat.mul_le_mul (fact_pos n) (fact_pos k)) (fact_pos k))
  apply frac_le K O F _ _ _ _ pA.1 pA.2 pB.1 pB.2
  -- t^m P · (n!k!k!) ≤ t^m · m!
  have kn := cN_mono K O h1 _ _ (key_nat n k)
  have en : P m 0 n * fact n * fact k * fact k = P m 0 n * (fact n * fact k * fact k) := by lib_nat
  rw [en, cN_mul] at kn
  have := O.mul_le_mul_right _ _ _ kn (AreaLower.pw_nn K O t ht h1 m)
  rw [K.mul_comm _ (pwR K t m), K.mul_comm (cN K (fact m)) (pwR K t m), ← K.mul_assoc] at this
  exact this

theorem cS_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n : Nat) :
    ∀ Kk, O.le K.zero (cS K O F t n Kk)
  | 0 => O.le_refl _
  | Kk + 1 => by
    have := O.add_le_add _ _ _ _ (cS_nn h1 h10 t ht n Kk) (term_nn K O F h1 h10 t ht n Kk)
    rw [K.zero_add] at this; exact this

/-- **c_n ≤ Σ_k t^{n+2k}/(n! k! k!).** -/
theorem c_bound (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n : Nat) :
    ∀ Kk, O.le (cS K O F t n Kk) (bS K O F t n Kk)
  | 0 => O.le_refl _
  | Kk + 1 => O.add_le_add _ _ _ _ (c_bound h1 h10 t ht n Kk) (term_le K O F h1 h10 t ht n Kk)

/-- **c_0 ≥ 1.** -/
theorem c0_ge_one (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) :
    ∀ Kk, O.le K.one (cS K O F t 0 (Kk + 1))
  | 0 => by
    have e : term K O F t 0 0 = K.one := by
      show K.mul (K.mul K.one (F.inv (cN K 1))) (cN K 1) = K.one
      rw [cN_one, ← inv_uniq K O F K.one K.one h10 (K.one_mul K.one), K.one_mul, K.one_mul]
    show O.le K.one (K.add K.zero (term K O F t 0 0))
    rw [e, K.zero_add]; exact O.le_refl _
  | Kk + 1 => by
    have := O.add_le_add _ _ _ _ (c0_ge_one h1 h10 t ht Kk) (term_nn K O F h1 h10 t ht 0 (Kk + 1))
    rw [add_zero'] at this; exact this

/-- **c_n / c_0 ≤ Σ_k t^{n+2k}/(n! k! k!) = (t^n/n!) · Σ_k t^{2k}/(k!)².** -/
theorem ratio_bound (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n Kk : Nat) :
    O.le K.zero (K.mul (cS K O F t n (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) ∧
    O.le (K.mul (cS K O F t n (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) (bS K O F t n (Kk + 1)) := by
  have c0 := c0_ge_one K O F h1 h10 t ht Kk
  have c0p : O.le K.zero (cS K O F t 0 (Kk + 1)) := O.le_trans _ _ _ h1 c0
  have c0n : cS K O F t 0 (Kk + 1) ≠ K.zero := fun e => h10 (O.le_antisymm _ _ (by rw [← e]; exact c0) h1)
  have ip := F.inv_pos _ c0p c0n
  have cn := cS_nn K O F h1 h10 t ht n (Kk + 1)
  refine ⟨O.mul_nonneg _ _ cn ip, ?_⟩
  -- c0⁻¹ ≤ 1
  have i1 : O.le (F.inv (cS K O F t 0 (Kk + 1))) K.one := by
    have m := O.mul_le_mul_right _ _ _ c0 ip
    rw [K.one_mul, F.mul_inv _ c0n] at m; exact m
  have s := O.mul_le_mul_right _ _ _ i1 cn
  rw [K.one_mul, K.mul_comm] at s
  exact O.le_trans _ _ _ s (c_bound K O F h1 h10 t ht n (Kk + 1))

end Field

end SU2CharExp

#print axioms SU2CharExp.ch_fact
#print axioms SU2CharExp.P_le_ch
#print axioms SU2CharExp.key_nat
#print axioms SU2CharExp.moment_chi
#print axioms SU2CharExp.term_le
#print axioms SU2CharExp.c0_ge_one
#print axioms SU2CharExp.ratio_bound

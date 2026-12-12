/-
  hodge/FermatPrime.lean — T41 cycle 3: Hodge characters of Fermat varieties of prime degree are
  paired, in every dimension (the linear part of Ran's theorem), for m = 3, 5, 7, 11, 13.

  Lean 4 core plus FTAChain / FrobChain (sumTo, sum_add, sum_ext, nadd_*, nmul_*). Hand proofs;
  certificates checked by `rfl`.

  Setting. A character of X_m^n (m odd prime) has multiplicities n_c of the residues c = 1..m−1;
  write x_c = n_c and y_c = n_{m−c} for c = 1..k, k = (m−1)/2. Since ⟨t(m−c)⟩ = m − ⟨tc⟩ for a unit t,
  the Hodge condition Σ_i ⟨t a_i⟩ = (n/2 + 1) m, together with Σ_i 1 = n + 2, becomes, for every unit t,
      E_t :  Σ_c 2⟨tc⟩ x_c + Σ_c m y_c  =  Σ_c 2⟨tc⟩ y_c + Σ_c m x_c ,
  a linear system that does not depend on n. "Paired" means x_c = y_c for every c.

  Proved here:
    sum_scale, sum_swap, sum_indicator    linear algebra of finite sums in ℕ
    combine                               Nat-weighted combinations of the E_t (and of their mirror
                                          images) are again of the form S·x + S'·y = S·y + S'·x
    extract                               if S = S' + D·e_b with D > 0, then x_b = y_b
    paired_3, paired_5, paired_7, paired_11, paired_13
                                          for m = 3, 5, 7, 11, 13 and every multiplicity vector
                                          (hence every dimension n): E_t for all units t ⇒ x = y.
                                          The certificates ℓ with ℓᵀM' = D e_b (M'_{tc} = 2⟨tc⟩ − m,
                                          D = 2m) were found by exact elimination (Python) and are
                                          checked here by rfl.
  Remaining (OPEN_LEMMAS_HODGE): the reduction from characters to E_t (the identity
  ⟨t(m−c)⟩ = m − ⟨tc⟩ and the regrouping), and every prime m (rank of M' = k: equivalent to
  B_{1,χ} ≠ 0 for the odd Dirichlet characters χ mod m).
-/
import FrobChain

namespace FermatPrime
open FTAChain FrobChain

/-! ## Finite sums -/

theorem rdistrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nmul_comm, Nat.left_distrib, nmul_comm c a, nmul_comm c b]

theorem sum_scale (a : Nat) : ∀ (n : Nat) (f : Nat → Nat), sumTo n (fun c => a * f c) = a * sumTo n f
  | 0, _ => (Nat.mul_zero a).symm
  | n + 1, f => by
    show sumTo n (fun c => a * f c) + a * f n = a * (sumTo n f + f n)
    rw [sum_scale a n f, Nat.left_distrib]

/-- Sum over a list of indices. -/
def lsum (T : List Nat) (g : Nat → Nat) : Nat := T.foldr (fun t acc => g t + acc) 0

theorem sum_swap (k : Nat) (g : Nat → Nat → Nat) : ∀ T : List Nat,
    sumTo k (fun c => lsum T (fun t => g t c)) = lsum T (fun t => sumTo k (fun c => g t c))
  | [] => by
    show sumTo k (fun _ => 0) = 0
    exact ESChainFree.sum_zero' k
  | t :: T => by
    show sumTo k (fun c => g t c + lsum T (fun t => g t c)) = sumTo k (fun c => g t c) + lsum T (fun t => sumTo k (fun c => g t c))
    rw [sum_add, sum_swap k g T]
where
  ESChainFree.sum_zero' : ∀ n, sumTo n (fun _ => 0) = 0
    | 0 => rfl
    | n + 1 => by show sumTo n (fun _ => 0) + 0 = 0; rw [ESChainFree.sum_zero' n]

def ind (b D c : Nat) : Nat := if c = b then D else 0

theorem sum_indicator (b D : Nat) (x : Nat → Nat) : ∀ k, b < k → sumTo k (fun c => ind b D c * x c) = D * x b
  | 0, h => absurd h (Nat.not_lt_zero b)
  | k + 1, h => by
    show sumTo k (fun c => ind b D c * x c) + ind b D k * x k = D * x b
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hl =>
      rw [sum_indicator b D x k hl]
      have : ind b D k = 0 := by
        unfold ind
        exact ite_eq_right (fun (e : k = b) => Nat.lt_irrefl b (e ▸ hl))
      rw [this, Nat.zero_mul]
      rfl
    | inr he =>
      have z : sumTo k (fun c => ind b D c * x c) = 0 := by
        apply zero_below
        intro c hc
        have : ind b D c = 0 := ite_eq_right (fun (e : c = b) => by
          have ck : c = k := e.trans he
          exact Nat.lt_irrefl k (ck ▸ hc))
        rw [this, Nat.zero_mul]
      rw [z, Nat.zero_add, he]
      unfold ind
      rw [ite_eq_left rfl]
where
  zero_below : ∀ {n : Nat} {f : Nat → Nat}, (∀ c, c < n → f c = 0) → sumTo n f = 0
    | 0, _, _ => rfl
    | n + 1, f, h => by
      show sumTo n f + f n = 0
      rw [zero_below (fun c hc => h c (Nat.lt_succ_of_lt hc)), h n (Nat.lt_succ_self n)]

def dot (k : Nat) (v x : Nat → Nat) : Nat := sumTo k (fun c => v c * x c)

/-! ## Combining the equations -/

/-- S c = Σ_t (λ_t q_t c + μ_t r_t c),  S' c = Σ_t (λ_t r_t c + μ_t q_t c). -/
def S (T : List Nat) (lam mu : Nat → Nat) (q r : Nat → Nat → Nat) (c : Nat) : Nat :=
  lsum T (fun t => lam t * q t c + mu t * r t c)

theorem dot_lsum (k : Nat) (T : List Nat) (g : Nat → Nat → Nat) (x : Nat → Nat) :
    dot k (fun c => lsum T (fun t => g t c)) x = lsum T (fun t => dot k (g t) x) := by
  unfold dot
  have e : ∀ c, lsum T (fun t => g t c) * x c = lsum T (fun t => g t c * x c) := by
    intro c
    induction T with
    | nil => exact Nat.zero_mul _
    | cons t T ih =>
      show (g t c + lsum T (fun t => g t c)) * x c = g t c * x c + lsum T (fun t => g t c * x c)
      rw [rdistrib, ih]
  rw [sum_ext _ _ _ (fun c _ => e c)]
  exact sum_swap k (fun t c => g t c * x c) T

theorem dot_add_scale (k a b : Nat) (u v x : Nat → Nat) :
    dot k (fun c => a * u c + b * v c) x = a * dot k u x + b * dot k v x := by
  unfold dot
  have e : ∀ c, (a * u c + b * v c) * x c = a * (u c * x c) + b * (v c * x c) := by
    intro c
    rw [rdistrib, nmul_assoc, nmul_assoc]
  rw [sum_ext _ _ _ (fun c _ => e c), sum_add, sum_scale, sum_scale]

/-- Each pair of weights preserves the symmetric form of the equations. -/
theorem combine (k : Nat) (q r : Nat → Nat → Nat) (x y lam mu : Nat → Nat) : ∀ T : List Nat,
    (∀ t, t ∈ T → dot k (q t) x + dot k (r t) y = dot k (q t) y + dot k (r t) x) →
    dot k (S T lam mu q r) x + dot k (S T lam mu r q) y = dot k (S T lam mu q r) y + dot k (S T lam mu r q) x
  | [] => fun _ => by
    show dot k (fun _ => 0) x + dot k (fun _ => 0) y = dot k (fun _ => 0) y + dot k (fun _ => 0) x
    exact nadd_comm _ _
  | t :: T => fun h => by
    have ih := combine k q r x y lam mu T (fun t' ht' => h t' (List.Mem.tail t ht'))
    have ht := h t (List.Mem.head T)
    unfold S at ih ⊢
    rw [dot_lsum, dot_lsum, dot_lsum, dot_lsum] at ih ⊢
    show (dot k (fun c => lam t * q t c + mu t * r t c) x + lsum T (fun t => dot k (fun c => lam t * q t c + mu t * r t c) x))
        + (dot k (fun c => lam t * r t c + mu t * q t c) y + lsum T (fun t => dot k (fun c => lam t * r t c + mu t * q t c) y))
      = (dot k (fun c => lam t * q t c + mu t * r t c) y + lsum T (fun t => dot k (fun c => lam t * q t c + mu t * r t c) y))
        + (dot k (fun c => lam t * r t c + mu t * q t c) x + lsum T (fun t => dot k (fun c => lam t * r t c + mu t * q t c) x))
    rw [dot_add_scale, dot_add_scale, dot_add_scale, dot_add_scale]
    -- local part: λ(qx + ry) + μ(rx + qy) = λ(qy + rx) + μ(ry + qx)
    have loc : lam t * dot k (q t) x + mu t * dot k (r t) x + (lam t * dot k (r t) y + mu t * dot k (q t) y)
        = lam t * dot k (q t) y + mu t * dot k (r t) y + (lam t * dot k (r t) x + mu t * dot k (q t) x) := by
      have h1 : lam t * dot k (q t) x + lam t * dot k (r t) y = lam t * dot k (q t) y + lam t * dot k (r t) x := by
        rw [← Nat.left_distrib, ← Nat.left_distrib, ht]
      have h2 : mu t * dot k (r t) x + mu t * dot k (q t) y = mu t * dot k (r t) y + mu t * dot k (q t) x := by
        rw [← Nat.left_distrib, ← Nat.left_distrib, nadd_comm (dot k (r t) x), ← ht, nadd_comm]
      rw [mid4 (lam t * dot k (q t) x), h1, h2, ← mid4]
    rw [mid4 _ (lsum T _), loc, ih, ← mid4]
where
  mid4 (a b c d : Nat) : a + b + (c + d) = a + c + (b + d) := by
    rw [nadd_assoc, ← nadd_assoc b, nadd_comm b c, nadd_assoc c, ← nadd_assoc a]

theorem cancel_l {a u v : Nat} : a + u = a + v → u = v := by
  intro e
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add] at e; exact e
  | succ a ih =>
    apply ih
    rw [Nat.succ_add, Nat.succ_add] at e
    exact Nat.succ.inj e

/-- If S = S' + D e_b (D > 0) and S·x + S'·y = S·y + S'·x, then x_b = y_b. -/
theorem extract (k b D : Nat) (hb : b < k) (hD : 0 < D) (s s' x y : Nat → Nat)
    (hs : ∀ c, c < k → s c = s' c + ind b D c)
    (h : dot k s x + dot k s' y = dot k s y + dot k s' x) : x b = y b := by
  have ex : ∀ z : Nat → Nat, dot k s z = dot k s' z + D * z b := by
    intro z
    unfold dot
    rw [sum_ext _ _ (fun c => s' c * z c + ind b D c * z c) (fun c hc => by rw [hs c hc, rdistrib]),
      sum_add, sum_indicator b D z k hb]
  rw [ex x, ex y] at h
  -- s'x + Dx_b + s'y = s'y + Dy_b + s'x
  have h' : dot k s' x + dot k s' y + D * x b = dot k s' x + dot k s' y + D * y b := by
    rw [nadd_right_comm, h, nadd_right_comm (dot k s' y), nadd_comm (dot k s' y) (dot k s' x)]
  exact Nat.eq_of_mul_eq_mul_left hD (cancel_l h')

/-! ## The instances -/

def nthD : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n + 1 => nthD l n

def pos (z : Int) : Nat := match z with
  | Int.ofNat n => n
  | Int.negSucc _ => 0
def negp (z : Int) : Nat := match z with
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

def units (m : Nat) : List Nat := (List.range m).filter (fun t => Nat.beq (Nat.gcd t m) 1)

/-- q_t(c) = 2⟨t(c+1)⟩,  r_t(c) = m  (c = 0..k−1 stands for the residue c + 1). -/
def qm (m t c : Nat) : Nat := 2 * (t * (c + 1) % m)
def rm (m _ _ : Nat) : Nat := m

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allBelow f k && f k

def certOK (m k b D : Nat) (l : List Int) : Bool :=
  allBelow (fun c =>
    Nat.beq (S (units m) (fun t => pos (nthD l (t - 1))) (fun t => negp (nthD l (t - 1))) (qm m) (rm m) c)
      (S (units m) (fun t => pos (nthD l (t - 1))) (fun t => negp (nthD l (t - 1))) (rm m) (qm m) c + ind b D c)) k

theorem and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

theorem all_range (f : Nat → Bool) : ∀ k, allBelow f k = true → ∀ c, c < k → f c = true
  | 0, _, c, hc => absurd hc (Nat.not_lt_zero c)
  | k + 1, h, c, hc => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with
    | inl hl => exact all_range f k (and_left h) c hl
    | inr he => rw [he]; exact and_right h

theorem beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

def Hodge (m k : Nat) (x y : Nat → Nat) : Prop :=
  ∀ t, t ∈ units m → dot k (qm m t) x + dot k (rm m t) y = dot k (qm m t) y + dot k (rm m t) x

/-- From one certificate: x_b = y_b. -/
theorem paired_one (m k b D : Nat) (l : List Int) (hb : b < k) (hD : 0 < D) (hc : certOK m k b D l = true)
    (x y : Nat → Nat) (hE : Hodge m k x y) : x b = y b :=
  extract k b D hb hD _ _ x y (fun c hcK => beq_eq (all_range _ k hc c hcK))
    (combine k (qm m) (rm m) x y _ _ (units m) hE)

theorem paired_3 (x y : Nat → Nat) (h : Hodge 3 1 x y) : x 0 = y 0 :=
  paired_one 3 1 0 1 [-1, 0] (Nat.lt_succ_self 0) (Nat.lt_succ_self 0) rfl x y h

theorem paired_5 (x y : Nat → Nat) (h : Hodge 5 2 x y) : x 0 = y 0 ∧ x 1 = y 1 :=
  ⟨paired_one 5 2 0 10 [-3, -1, 0, 0] (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 9) rfl x y h,
   paired_one 5 2 1 10 [-1, 3, 0, 0] (Nat.lt_succ_self 1) (Nat.zero_lt_succ 9) rfl x y h⟩

theorem cert7_0 : certOK 7 3 0 14 [-2, -1, -1, 0, 0, 0] = true := rfl
theorem cert7_1 : certOK 7 3 1 14 [-1, 1, 2, 0, 0, 0] = true := rfl
theorem cert7_2 : certOK 7 3 2 14 [-1, 2, -1, 0, 0, 0] = true := rfl

theorem paired_7 (x y : Nat → Nat) (h : Hodge 7 3 x y) :
    x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 :=
  ⟨paired_one 7 3 0 14 [-2, -1, -1, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert7_0 x y h,
   paired_one 7 3 1 14 [-1, 1, 2, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert7_1 x y h,
   paired_one 7 3 2 14 [-1, 2, -1, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert7_2 x y h⟩

theorem cert11_0 : certOK 11 5 0 22 [-1, -1, -1, 0, -1, 0, 0, 0, 0, 0] = true := rfl
theorem cert11_1 : certOK 11 5 1 22 [-1, 0, 1, 1, 1, 0, 0, 0, 0, 0] = true := rfl
theorem cert11_2 : certOK 11 5 2 22 [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0] = true := rfl
theorem cert11_3 : certOK 11 5 3 22 [0, 1, -1, -1, 1, 0, 0, 0, 0, 0] = true := rfl
theorem cert11_4 : certOK 11 5 4 22 [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0] = true := rfl

theorem paired_11 (x y : Nat → Nat) (h : Hodge 11 5 x y) :
    x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 ∧ x 4 = y 4 :=
  ⟨paired_one 11 5 0 22 [-1, -1, -1, 0, -1, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert11_0 x y h,
   paired_one 11 5 1 22 [-1, 0, 1, 1, 1, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert11_1 x y h,
   paired_one 11 5 2 22 [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert11_2 x y h,
   paired_one 11 5 3 22 [0, 1, -1, -1, 1, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert11_3 x y h,
   paired_one 11 5 4 22 [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert11_4 x y h⟩

theorem cert13_0 : certOK 13 6 0 26 [-1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0] = true := rfl
theorem cert13_1 : certOK 13 6 1 26 [0, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] = true := rfl
theorem cert13_2 : certOK 13 6 2 26 [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0] = true := rfl
theorem cert13_3 : certOK 13 6 3 26 [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
theorem cert13_4 : certOK 13 6 4 26 [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0] = true := rfl
theorem cert13_5 : certOK 13 6 5 26 [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0] = true := rfl

theorem paired_13 (x y : Nat → Nat) (h : Hodge 13 6 x y) :
    x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 ∧ x 4 = y 4 ∧ x 5 = y 5 :=
  ⟨paired_one 13 6 0 26 [-1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert13_0 x y h,
   paired_one 13 6 1 26 [0, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert13_1 x y h,
   paired_one 13 6 2 26 [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert13_2 x y h,
   paired_one 13 6 3 26 [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert13_3 x y h,
   paired_one 13 6 4 26 [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert13_4 x y h,
   paired_one 13 6 5 26 [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) cert13_5 x y h⟩

end FermatPrime

#print axioms FermatPrime.rdistrib
#print axioms FermatPrime.sum_scale
#print axioms FermatPrime.sum_swap
#print axioms FermatPrime.sum_indicator
#print axioms FermatPrime.dot_lsum
#print axioms FermatPrime.dot_add_scale
#print axioms FermatPrime.combine
#print axioms FermatPrime.cancel_l
#print axioms FermatPrime.extract
#print axioms FermatPrime.and_left
#print axioms FermatPrime.and_right
#print axioms FermatPrime.all_range
#print axioms FermatPrime.beq_eq
#print axioms FermatPrime.paired_one
#print axioms FermatPrime.paired_3
#print axioms FermatPrime.paired_5
#print axioms FermatPrime.cert7_0
#print axioms FermatPrime.cert7_1
#print axioms FermatPrime.cert7_2
#print axioms FermatPrime.paired_7
#print axioms FermatPrime.cert11_0
#print axioms FermatPrime.cert11_1
#print axioms FermatPrime.cert11_2
#print axioms FermatPrime.cert11_3
#print axioms FermatPrime.cert11_4
#print axioms FermatPrime.paired_11
#print axioms FermatPrime.cert13_0
#print axioms FermatPrime.cert13_1
#print axioms FermatPrime.cert13_2
#print axioms FermatPrime.cert13_3
#print axioms FermatPrime.cert13_4
#print axioms FermatPrime.cert13_5
#print axioms FermatPrime.paired_13

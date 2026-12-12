/-
  hodge/FermatFull.lean — T41 cycle 6: from Shioda's condition on a character to "paired",
  directly on the list of exponents, for m = 3, 5, 7, 11, 13 and every dimension.

  Lean 4 core plus hodge/FermatPrime (sum_scale, sum_indicator, rdistrib, dot, lsum, S, ind,
  allBelow, all_range, nthD, pos, negp, units, and_left/right, beq_eq, cancel_l).

  A character of X_m^n is a list a of exponents in 1..m−1 (length n + 2, sum ≡ 0). Shioda's
  condition at a unit t, with Σ_i 1 = n + 2 = 2(n/2 + 1), reads
      Σ_i 2⟨t a_i⟩ = Σ_i m                                            (H_t)
  Writing x_c = #{i : a_i = c + 1} (c < m − 1), H_t is the linear equation q_t · x = m · x with
  q_t(c) = 2⟨t(c+1)⟩ (regroup). Weighted sums of the H_t give S·x = S'·x (combine1); a certificate
  S + D e_{b'} = S' + D e_b (b' = m − 2 − b, the index of the residue m − (b+1)) gives x_b = x_{b'}
  (extract1). The certificates are those of FermatPrime (ℓᵀA = D(e_b − e_{b'}) for the full matrix
  A_{tv} = 2⟨tv⟩ − m), checked here by rfl.

    regroup               Σ_i g(a_i) = Σ_{c<M} x_c g(c+1) for entries in 1..M
    combine1, extract1    the linear algebra in ℕ
    paired_char_3 … paired_char_13
                          every list a with entries in 1..m−1 satisfying H_t for all units t has
                          #{a_i = b+1} = #{a_i = m−(b+1)} for b < (m−1)/2: every Hodge character
                          of every Fermat variety X_m^n (m = 3, 5, 7, 11, 13, every even n) is paired,
                          i.e. its Hodge class is a combination of classes of linear subspaces
                          (with HodgeChain.paired_sum for the converse).
-/
import hodge.FermatPrime

namespace FermatFull
open FTAChain FrobChain FermatPrime

/-! ## Counting -/

/-- #{i : a_i = v}. -/
def cnt (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: a => ind x 1 v + cnt v a

def lsumL (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: a => g x + lsumL g a

def AllIn (M : Nat) : List Nat → Prop
  | [] => True
  | x :: a => (0 < x ∧ x ≤ M) ∧ AllIn M a

theorem sum_zero'' : ∀ n, sumTo n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by show sumTo n (fun _ => 0) + 0 = 0; rw [sum_zero'' n]

/-- Regrouping a sum over the list by values. -/
theorem regroup (M : Nat) (g : Nat → Nat) : ∀ a : List Nat, AllIn M a →
    lsumL g a = sumTo M (fun c => cnt (c + 1) a * g (c + 1))
  | [], _ => by
    show 0 = sumTo M (fun c => 0 * g (c + 1))
    rw [sum_ext _ _ (fun _ => 0) (fun c _ => Nat.zero_mul _), sum_zero'']
  | x :: a, h => by
    show g x + lsumL g a = sumTo M (fun c => (ind x 1 (c + 1) + cnt (c + 1) a) * g (c + 1))
    rw [sum_ext _ _ _ (fun c _ => rdistrib _ _ _), sum_add, ← regroup M g a h.2]
    cases x with
    | zero => exact absurd h.1.1 (Nat.lt_irrefl 0)
    | succ j =>
      have e : ∀ c, ind (j + 1) 1 (c + 1) * g (c + 1) = ind j 1 c * g (c + 1) := by
        intro c
        unfold ind
        cases Nat.decEq c j with
        | isTrue hc => rw [hc, ite_eq_left rfl, ite_eq_left rfl]
        | isFalse hc =>
          rw [ite_eq_right (fun e => hc (Nat.succ.inj e)), ite_eq_right hc]
      rw [sum_ext _ _ _ (fun c _ => e c), sum_indicator j 1 (fun c => g (c + 1)) M h.1.2, Nat.one_mul]

/-! ## One-sided linear algebra -/

def S1 (T : List Nat) (lam mu : Nat → Nat) (q r : Nat → Nat → Nat) (c : Nat) : Nat :=
  lsum T (fun t => lam t * q t c + mu t * r t c)

theorem combine1 (M : Nat) (q r : Nat → Nat → Nat) (x lam mu : Nat → Nat) : ∀ T : List Nat,
    (∀ t, t ∈ T → dot M (q t) x = dot M (r t) x) →
    dot M (S1 T lam mu q r) x = dot M (S1 T lam mu r q) x
  | [] => fun _ => rfl
  | t :: T => fun h => by
    have ih := combine1 M q r x lam mu T (fun t' ht' => h t' (List.Mem.tail t ht'))
    have ht := h t (List.Mem.head T)
    unfold S1 at ih ⊢
    rw [dot_lsum, dot_lsum] at ih ⊢
    show dot M (fun c => lam t * q t c + mu t * r t c) x + lsum T (fun t => dot M (fun c => lam t * q t c + mu t * r t c) x)
      = dot M (fun c => lam t * r t c + mu t * q t c) x + lsum T (fun t => dot M (fun c => lam t * r t c + mu t * q t c) x)
    rw [dot_add_scale, dot_add_scale, ih, ht]

theorem extract1 (M b b' D : Nat) (hb : b < M) (hb' : b' < M) (hD : 0 < D) (s s' x : Nat → Nat)
    (hs : ∀ c, c < M → s c + ind b' D c = s' c + ind b D c)
    (h : dot M s x = dot M s' x) : x b = x b' := by
  have e1 : dot M s x + D * x b' = dot M s' x + D * x b := by
    unfold dot
    rw [← sum_indicator b' D x M hb', ← sum_indicator b D x M hb, ← sum_add, ← sum_add]
    exact sum_ext _ _ _ (fun c hc => by rw [← rdistrib, ← rdistrib, hs c hc])
  rw [h] at e1
  exact (Nat.eq_of_mul_eq_mul_left hD (cancel_l e1)).symm

/-! ## Instances -/

def qf (m t c : Nat) : Nat := 2 * (t * (c + 1) % m)
def rf (m _ _ : Nat) : Nat := m

def certF (m b D : Nat) (l : List Int) : Bool :=
  allBelow (fun c =>
    Nat.beq (S1 (units m) (fun t => pos (nthD l (t - 1))) (fun t => negp (nthD l (t - 1))) (qf m) (rf m) c
        + ind (m - 2 - b) D c)
      (S1 (units m) (fun t => pos (nthD l (t - 1))) (fun t => negp (nthD l (t - 1))) (rf m) (qf m) c
        + ind b D c)) (m - 1)

def HodgeList (m : Nat) (a : List Nat) : Prop :=
  ∀ t, t ∈ units m → lsumL (fun i => 2 * (t * i % m)) a = lsumL (fun _ => m) a

theorem pair_one (m b D : Nat) (l : List Int) (hb : b < m - 1) (hb' : m - 2 - b < m - 1) (hD : 0 < D)
    (hc : certF m b D l = true) (a : List Nat) (hin : AllIn (m - 1) a) (h : HodgeList m a) :
    cnt (b + 1) a = cnt (m - 2 - b + 1) a := by
  let x : Nat → Nat := fun c => cnt (c + 1) a
  have hx : ∀ t, t ∈ units m → dot (m - 1) (qf m t) x = dot (m - 1) (rf m t) x := by
    intro t ht
    have e := h t ht
    rw [regroup (m - 1) _ a hin, regroup (m - 1) _ a hin] at e
    unfold dot
    rw [sum_ext _ _ _ (fun c _ => nmul_comm (qf m t c) (x c)),
      sum_ext _ _ _ (fun c _ => nmul_comm (rf m t c) (x c))]
    exact e
  exact extract1 (m - 1) b (m - 2 - b) D hb hb' hD _ _ x
    (fun c hcM => beq_eq (all_range _ (m - 1) hc c hcM))
    (combine1 (m - 1) (qf m) (rf m) x _ _ (units m) hx)

theorem certF3_0 : certF 3 0 1 [-1, 0] = true := rfl

/-- X_3^n, every n: a Hodge character is paired. -/
theorem paired_char_3 (a : List Nat) (hin : AllIn 2 a) (h : HodgeList 3 a) :
    cnt 1 a = cnt 2 a :=
  pair_one 3 0 1 [-1, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF3_0 a hin h

theorem certF5_0 : certF 5 0 10 [-3, -1, 0, 0] = true := rfl
theorem certF5_1 : certF 5 1 10 [-1, 3, 0, 0] = true := rfl

/-- X_5^n, every n: a Hodge character is paired. -/
theorem paired_char_5 (a : List Nat) (hin : AllIn 4 a) (h : HodgeList 5 a) :
    cnt 1 a = cnt 4 a ∧ cnt 2 a = cnt 3 a :=
  ⟨pair_one 5 0 10 [-3, -1, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF5_0 a hin h,
   pair_one 5 1 10 [-1, 3, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF5_1 a hin h⟩

theorem certF7_0 : certF 7 0 14 [-2, -1, -1, 0, 0, 0] = true := rfl
theorem certF7_1 : certF 7 1 14 [-1, 1, 2, 0, 0, 0] = true := rfl
theorem certF7_2 : certF 7 2 14 [-1, 2, -1, 0, 0, 0] = true := rfl

/-- X_7^n, every n: a Hodge character is paired. -/
theorem paired_char_7 (a : List Nat) (hin : AllIn 6 a) (h : HodgeList 7 a) :
    cnt 1 a = cnt 6 a ∧ cnt 2 a = cnt 5 a ∧ cnt 3 a = cnt 4 a :=
  ⟨pair_one 7 0 14 [-2, -1, -1, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF7_0 a hin h,
   pair_one 7 1 14 [-1, 1, 2, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF7_1 a hin h,
   pair_one 7 2 14 [-1, 2, -1, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF7_2 a hin h⟩

theorem certF11_0 : certF 11 0 22 [-1, -1, -1, 0, -1, 0, 0, 0, 0, 0] = true := rfl
theorem certF11_1 : certF 11 1 22 [-1, 0, 1, 1, 1, 0, 0, 0, 0, 0] = true := rfl
theorem certF11_2 : certF 11 2 22 [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0] = true := rfl
theorem certF11_3 : certF 11 3 22 [0, 1, -1, -1, 1, 0, 0, 0, 0, 0] = true := rfl
theorem certF11_4 : certF 11 4 22 [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0] = true := rfl

/-- X_11^n, every n: a Hodge character is paired. -/
theorem paired_char_11 (a : List Nat) (hin : AllIn 10 a) (h : HodgeList 11 a) :
    cnt 1 a = cnt 10 a ∧ cnt 2 a = cnt 9 a ∧ cnt 3 a = cnt 8 a ∧ cnt 4 a = cnt 7 a ∧ cnt 5 a = cnt 6 a :=
  ⟨pair_one 11 0 22 [-1, -1, -1, 0, -1, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF11_0 a hin h,
   pair_one 11 1 22 [-1, 0, 1, 1, 1, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF11_1 a hin h,
   pair_one 11 2 22 [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF11_2 a hin h,
   pair_one 11 3 22 [0, 1, -1, -1, 1, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF11_3 a hin h,
   pair_one 11 4 22 [-1, 1, 0, 1, -1, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF11_4 a hin h⟩

theorem certF13_0 : certF 13 0 26 [-1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0] = true := rfl
theorem certF13_1 : certF 13 1 26 [0, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] = true := rfl
theorem certF13_2 : certF 13 2 26 [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0] = true := rfl
theorem certF13_3 : certF 13 3 26 [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0] = true := rfl
theorem certF13_4 : certF 13 4 26 [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0] = true := rfl
theorem certF13_5 : certF 13 5 26 [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0] = true := rfl

/-- X_13^n, every n: a Hodge character is paired. -/
theorem paired_char_13 (a : List Nat) (hin : AllIn 12 a) (h : HodgeList 13 a) :
    cnt 1 a = cnt 12 a ∧ cnt 2 a = cnt 11 a ∧ cnt 3 a = cnt 10 a ∧ cnt 4 a = cnt 9 a ∧ cnt 5 a = cnt 8 a ∧ cnt 6 a = cnt 7 a :=
  ⟨pair_one 13 0 26 [-1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF13_0 a hin h,
   pair_one 13 1 26 [0, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF13_1 a hin h,
   pair_one 13 2 26 [-1, 0, 1, 1, 0, -1, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF13_2 a hin h,
   pair_one 13 3 26 [-1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF13_3 a hin h,
   pair_one 13 4 26 [-1, 1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF13_4 a hin h,
   pair_one 13 5 26 [0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0, 0] (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) certF13_5 a hin h⟩

end FermatFull

#print axioms FermatFull.sum_zero''
#print axioms FermatFull.regroup
#print axioms FermatFull.combine1
#print axioms FermatFull.extract1
#print axioms FermatFull.pair_one
#print axioms FermatFull.certF3_0
#print axioms FermatFull.paired_char_3
#print axioms FermatFull.certF5_0
#print axioms FermatFull.certF5_1
#print axioms FermatFull.paired_char_5
#print axioms FermatFull.certF7_0
#print axioms FermatFull.certF7_1
#print axioms FermatFull.certF7_2
#print axioms FermatFull.paired_char_7
#print axioms FermatFull.certF11_0
#print axioms FermatFull.certF11_1
#print axioms FermatFull.certF11_2
#print axioms FermatFull.certF11_3
#print axioms FermatFull.certF11_4
#print axioms FermatFull.paired_char_11
#print axioms FermatFull.certF13_0
#print axioms FermatFull.certF13_1
#print axioms FermatFull.certF13_2
#print axioms FermatFull.certF13_3
#print axioms FermatFull.certF13_4
#print axioms FermatFull.certF13_5
#print axioms FermatFull.paired_char_13

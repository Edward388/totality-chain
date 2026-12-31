/-
  lib/AShellSum — shell sums and the polymer expansion over a commutative ring (YMChain sumK).

  Standalone version of totality3 ym/ShellSum and the sum lemmas of ym/Polymer (requested by agent2
  for grouping dyadic-shell contributions), depending only on YMChain:
    tele_var       |a_{k+1} - a_k| <= d_k for k < n  =>  |a_n - a_0| <= sum_{k<n} d_k
    rng N          [0, ..., N-1];  mem_rng, sel_rng
    group_sum      sum_{y in ys} f(sh y) = sum_{k<N} f(k) * #{y in ys : sh y = k}   (all shells < N)
    shell_count    if every y with sh y = k lies in the mask B, then #{y in ys : sh y = k} <= cnt B   (ys distinct)
    count_inj      counting by injection
    sumK_app, sumK_map', prod_one_add (prod (1 + x) = sum over sublists of prod x), len_subs, expand_through

  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain

namespace LibAShellSum

open YMChain

theorem ip {α : Type} {c : Prop} [inst : Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem ineg {α : Type} {c : Prop} [inst : Decidable c] (h : ¬c) {a b : α} : (if c then a else b) = b := by
  cases inst with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

/-! ### Lists -/

def cnt : List Bool → Nat
  | [] => 0
  | true :: x => cnt x + 1
  | false :: x => cnt x

def nthB : List Bool → Nat → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: x, k + 1 => nthB x k

def nodupL {A : Type} : List A → Prop
  | [] => True
  | a :: l => ¬ memL a l ∧ nodupL l

def eraseL {B : Type} [DecidableEq B] (b : B) : List B → List B
  | [] => []
  | c :: l => if c = b then l else c :: eraseL b l

theorem memL_app {A : Type} (r : A) : ∀ P1 P2 : List A, memL r (P1 ++ P2) → memL r P1 ∨ memL r P2
  | [], _, h => Or.inr h
  | _ :: P1, P2, h => by
    cases h with
    | inl e => exact Or.inl (Or.inl e)
    | inr h => cases memL_app r P1 P2 h with
      | inl h' => exact Or.inl (Or.inr h')
      | inr h' => exact Or.inr h'

theorem len_erase {B : Type} [DecidableEq B] (b : B) : ∀ l : List B, memL b l → (eraseL b l).length + 1 = l.length
  | [], h => h.elim
  | c :: l, h => by
    show (if c = b then l else c :: eraseL b l).length + 1 = l.length + 1
    by_cases e : c = b
    · rw [ip e]
    · rw [ineg e]
      cases h with
      | inl h' => exact absurd h'.symm e
      | inr h' => show (eraseL b l).length + 1 + 1 = l.length + 1; rw [len_erase b l h']

theorem mem_erase {B : Type} [DecidableEq B] (b x : B) (hx : x ≠ b) : ∀ l : List B, memL x l → memL x (eraseL b l)
  | [], h => h.elim
  | c :: l, h => by
    show memL x (if c = b then l else c :: eraseL b l)
    by_cases e : c = b
    · rw [ip e]
      cases h with
      | inl h' => rw [h', e] at hx; exact absurd rfl hx
      | inr h' => exact h'
    · rw [ineg e]
      cases h with
      | inl h' => exact Or.inl h'
      | inr h' => exact Or.inr (mem_erase b x hx l h')

/-- **Counting by injection.** -/
theorem count_inj {A B : Type} [DecidableEq B] (φ : A → Bool) (κ : A → B) :
    ∀ (P : List A) (ks : List B), nodupL P →
      (∀ p, memL p P → φ p = true → memL (κ p) ks) →
      (∀ p p', memL p P → memL p' P → φ p = true → φ p' = true → κ p = κ p' → p = p') →
      cnt (P.map φ) ≤ ks.length
  | [], _, _, _, _ => Nat.zero_le _
  | p :: P, ks, hnd, hin, hinj => by
    show cnt (φ p :: P.map φ) ≤ ks.length
    cases e : φ p with
    | false =>
      exact count_inj φ κ P ks hnd.2 (fun q hq => hin q (Or.inr hq))
        (fun q q' hq hq' => hinj q q' (Or.inr hq) (Or.inr hq'))
    | true =>
      have hk := hin p (Or.inl rfl) e
      have ih := count_inj φ κ P (eraseL (κ p) ks) hnd.2
        (fun q hq hφ => mem_erase (κ p) (κ q) (fun h => hnd.1 (by
          rw [hinj q p (Or.inr hq) (Or.inl rfl) hφ e h] at hq; exact hq)) ks (hin q (Or.inr hq) hφ))
        (fun q q' hq hq' => hinj q q' (Or.inr hq) (Or.inr hq'))
      show cnt (P.map φ) + 1 ≤ ks.length
      rw [← len_erase (κ p) ks hk]
      exact Nat.succ_le_succ ih

/-! ### Sums over a commutative ring -/

variable {R : Type} (K : DetChain.CRing R)

def natR : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (natR k) K.one

theorem sum_zero {A : Type} : ∀ l : List A, sumK K (fun _ => K.zero) l = K.zero
  | [] => rfl
  | _ :: l => by show K.add K.zero (sumK K (fun _ => K.zero) l) = K.zero; rw [sum_zero l, K.zero_add]

theorem sumK_app {A : Type} (f : A → R) : ∀ l m : List A, sumK K f (l ++ m) = K.add (sumK K f l) (sumK K f m)
  | [], m => (K.zero_add _).symm
  | a :: l, m => by
    show K.add (f a) (sumK K f (l ++ m)) = K.add (K.add (f a) (sumK K f l)) (sumK K f m)
    rw [sumK_app f l m, K.add_assoc]

theorem sumK_map' {A B : Type} (f : B → R) (g : A → B) : ∀ l : List A, sumK K f (l.map g) = sumK K (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by
    show K.add (f (g a)) (sumK K f (l.map g)) = K.add (f (g a)) (sumK K (fun a => f (g a)) l)
    rw [sumK_map' f g l]

theorem sumK_ext_mem {A : Type} (f g : A → R) : ∀ l : List A, (∀ a, memL a l → f a = g a) → sumK K f l = sumK K g l
  | [], _ => rfl
  | a :: l, h => by
    show K.add (f a) (sumK K f l) = K.add (g a) (sumK K g l)
    rw [h a (Or.inl rfl), sumK_ext_mem f g l (fun b hb => h b (Or.inr hb))]

theorem uniq_neg (x y : R) (h : K.add x y = K.zero) : y = K.neg x := by
  have : K.add (K.neg x) (K.add x y) = K.neg x := by rw [h, DetChain.add_zero']
  rw [← K.add_assoc, K.add_comm (K.neg x) x, K.add_neg, K.zero_add] at this
  exact this

theorem neg_add' (a b : R) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) = K.zero := by
    rw [DetChain.add_mid4, K.add_neg, K.add_neg, K.zero_add]
  exact (uniq_neg K _ _ h).symm

/-! ### Shells -/

def rng : Nat → List Nat
  | 0 => []
  | n + 1 => rng n ++ [n]

theorem mem_rng : ∀ (N k : Nat), memL k (rng N) → k < N
  | 0, _, h => h.elim
  | N + 1, k, h => by
    cases memL_app k (rng N) [N] h with
    | inl h' => exact Nat.lt_succ_of_lt (mem_rng N k h')
    | inr h' => cases h' with
      | inl e => rw [e]; exact Nat.lt_succ_self N
      | inr e => exact e.elim

/-- selecting one index from `rng N` -/
theorem sel_rng (f : Nat → R) : ∀ (N j : Nat), j < N →
    sumK K (fun k => if j = k then f k else K.zero) (rng N) = f j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, j, h => by
    show sumK K _ (rng N ++ [N]) = f j
    rw [sumK_app]
    show K.add _ (K.add (if j = N then f N else K.zero) K.zero) = f j
    rw [DetChain.add_zero']
    by_cases e : j = N
    · rw [ip e, e]
      rw [(sumK_ext_mem K _ (fun _ => K.zero) (rng N) (fun k hk =>
          ineg (fun h' => Nat.lt_irrefl N (by have := mem_rng N k hk; rw [← h'] at this; exact this)))).trans (sum_zero K _), K.zero_add]
    · rw [ineg e, DetChain.add_zero']
      exact sel_rng f N j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)

def ccount (sh : Nat → Nat) (k : Nat) (ys : List Nat) : Nat := cnt (ys.map (fun y => decide (sh y = k)))

/-- **Grouping by shells.** -/
theorem group_sum (f : Nat → R) (sh : Nat → Nat) (N : Nat) : ∀ ys : List Nat, (∀ y, memL y ys → sh y < N) →
    sumK K (fun y => f (sh y)) ys = sumK K (fun k => K.mul (f k) (natR K (ccount sh k ys))) (rng N)
  | [], _ => by
    show K.zero = _
    exact ((sumK_ext K _ (fun _ => K.zero) (fun k => DetChain.mul_zero K _) _).trans (sum_zero K _)).symm
  | y :: ys, h => by
    show K.add (f (sh y)) (sumK K (fun y => f (sh y)) ys) = _
    rw [group_sum f sh N ys (fun y' hy' => h y' (Or.inr hy'))]
    have e : ∀ k, K.mul (f k) (natR K (ccount sh k (y :: ys)))
        = K.add (if sh y = k then f k else K.zero) (K.mul (f k) (natR K (ccount sh k ys))) := by
      intro k
      show K.mul (f k) (natR K (cnt (decide (sh y = k) :: ys.map (fun y => decide (sh y = k))))) = _
      by_cases c : sh y = k
      · rw [ip c, decide_eq_true c]
        show K.mul (f k) (K.add (natR K (ccount sh k ys)) K.one) = _
        rw [K.distrib, K.mul_comm (f k) K.one, K.one_mul, K.add_comm]
      · rw [ineg c, decide_eq_false c, K.zero_add]; rfl
    rw [sumK_ext K _ _ e, sumK_add, sel_rng K f N (sh y) (h y (Or.inl rfl))]

def tI : List Bool → Nat → List Nat
  | [], _ => []
  | true :: B, o => o :: tI B (o + 1)
  | false :: B, o => tI B (o + 1)

theorem len_tI : ∀ (B : List Bool) (o : Nat), (tI B o).length = cnt B
  | [], _ => rfl
  | true :: B, o => congrArg Nat.succ (len_tI B (o + 1))
  | false :: B, o => len_tI B (o + 1)

theorem mem_tI : ∀ (B : List Bool) (o y : Nat), nthB B y = true → memL (o + y) (tI B o)
  | [], _, _, h => absurd h Bool.noConfusion
  | true :: _, o, 0, _ => Or.inl rfl
  | false :: _, _, 0, h => absurd h Bool.noConfusion
  | true :: B, o, y + 1, h => Or.inr (by have := mem_tI B (o + 1) y h; rw [Nat.add_assoc, Nat.add_comm 1 y] at this; exact this)
  | false :: B, o, y + 1, h => by have := mem_tI B (o + 1) y h; rw [Nat.add_assoc, Nat.add_comm 1 y] at this; exact this

/-- **Counting one shell.** -/
theorem shell_count (sh : Nat → Nat) (k : Nat) (B : List Bool) (ys : List Nat) (hnd : nodupL ys)
    (h : ∀ y, memL y ys → sh y = k → nthB B y = true) : ccount sh k ys ≤ cnt B := by
  rw [← len_tI B 0]
  exact count_inj (fun y => decide (sh y = k)) (fun y => y) ys (tI B 0) hnd
    (fun y hy hφ => by have := mem_tI B 0 y (h y hy (of_decide_eq_true hφ)); rw [Nat.zero_add] at this; exact this)
    (fun _ _ _ _ _ _ e => e)

/-! ### Ordered rings: telescoping with variable steps -/

theorem bnd_add (O : ORing K) (a b α β : R) (ha : O.le (K.neg α) a ∧ O.le a α) (hb : O.le (K.neg β) b ∧ O.le b β) :
    O.le (K.neg (K.add α β)) (K.add a b) ∧ O.le (K.add a b) (K.add α β) := by
  rw [neg_add' K]
  exact ⟨O.add_le_add _ _ _ _ ha.1 hb.1, O.add_le_add _ _ _ _ ha.2 hb.2⟩

/-- **Telescoping with variable steps.** -/
theorem tele_var (O : ORing K) (a δ : Nat → R) : ∀ n, (∀ k, k < n → O.le (K.neg (δ k)) (K.add (a (k + 1)) (K.neg (a k))) ∧
      O.le (K.add (a (k + 1)) (K.neg (a k))) (δ k)) →
    O.le (K.neg (sumK K δ (rng n))) (K.add (a n) (K.neg (a 0))) ∧
      O.le (K.add (a n) (K.neg (a 0))) (sumK K δ (rng n))
  | 0, _ => by
    show O.le (K.neg K.zero) (K.add (a 0) (K.neg (a 0))) ∧ O.le (K.add (a 0) (K.neg (a 0))) K.zero
    rw [K.add_neg]
    have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
    rw [e]; exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1, h => by
    have ih := tele_var O a δ n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have st := h n (Nat.lt_succ_self n)
    have e : K.add (a (n + 1)) (K.neg (a 0)) = K.add (K.add (a (n + 1)) (K.neg (a n))) (K.add (a n) (K.neg (a 0))) := by
      rw [K.add_assoc, ← K.add_assoc (K.neg (a n)), K.add_comm (K.neg (a n)) (a n), K.add_neg, K.zero_add]
    have es : sumK K δ (rng (n + 1)) = K.add (δ n) (sumK K δ (rng n)) := by
      show sumK K δ (rng n ++ [n]) = _
      rw [sumK_app]
      show K.add (sumK K δ (rng n)) (K.add (δ n) K.zero) = _
      rw [DetChain.add_zero', K.add_comm]
    rw [e, es]
    exact bnd_add K O _ _ _ _ st ih

/-! ### The polymer expansion -/

def subs {A : Type} : List A → List (List A)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (List.cons a)

def prodX {A : Type} (x : A → R) : List A → R
  | [] => K.one
  | a :: l => K.mul (x a) (prodX x l)

/-- **The polymer expansion**: prod (1 + x_p) = sum over sublists S of prod_{p in S} x_p. -/
theorem prod_one_add {A : Type} (x : A → R) : ∀ l : List A,
    prodX K (fun p => K.add K.one (x p)) l = sumK K (prodX K x) (subs l)
  | [] => by
    show K.one = K.add K.one K.zero
    rw [DetChain.add_zero']
  | a :: l => by
    show K.mul (K.add K.one (x a)) (prodX K (fun p => K.add K.one (x p)) l)
      = sumK K (prodX K x) (subs l ++ (subs l).map (List.cons a))
    rw [sumK_app, sumK_map', prod_one_add x l, DetChain.right_distrib, K.one_mul]
    exact congrArg (K.add _) (mul_sumK K (x a) (prodX K x) (subs l))

theorem len_app' {A : Type} : ∀ l m : List A, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | a :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [len_app' l m, Nat.add_right_comm]

theorem len_map'' {A B : Type} (g : A → B) : ∀ l : List A, (l.map g).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map'' g l)

theorem len_subs {A : Type} : ∀ l : List A, (subs l).length = 2 ^ l.length
  | [] => rfl
  | a :: l => by
    show (subs l ++ (subs l).map (List.cons a)).length = 2 ^ (l.length + 1)
    rw [len_app', len_map'', len_subs l, Nat.pow_succ, Nat.mul_two]

/-- **Polymers through a fixed element**: the terms containing `p0` sum to `x p0 * prod_rest (1 + x)`. -/
theorem expand_through {A : Type} (x : A → R) (p0 : A) (l : List A) :
    sumK K (prodX K x) ((subs l).map (List.cons p0)) = K.mul (x p0) (prodX K (fun p => K.add K.one (x p)) l) := by
  rw [sumK_map', prod_one_add K x l, mul_sumK]
  rfl

end LibAShellSum

#print axioms LibAShellSum.count_inj
#print axioms LibAShellSum.sel_rng
#print axioms LibAShellSum.group_sum
#print axioms LibAShellSum.shell_count
#print axioms LibAShellSum.tele_var
#print axioms LibAShellSum.prod_one_add
#print axioms LibAShellSum.len_subs
#print axioms LibAShellSum.expand_through

#print axioms LibAShellSum.ip
#print axioms LibAShellSum.ineg
#print axioms LibAShellSum.memL_app
#print axioms LibAShellSum.len_erase
#print axioms LibAShellSum.mem_erase
#print axioms LibAShellSum.sum_zero
#print axioms LibAShellSum.sumK_app
#print axioms LibAShellSum.sumK_map'
#print axioms LibAShellSum.sumK_ext_mem
#print axioms LibAShellSum.uniq_neg
#print axioms LibAShellSum.neg_add'
#print axioms LibAShellSum.mem_rng
#print axioms LibAShellSum.len_tI
#print axioms LibAShellSum.mem_tI
#print axioms LibAShellSum.bnd_add
#print axioms LibAShellSum.len_app'
#print axioms LibAShellSum.len_map''

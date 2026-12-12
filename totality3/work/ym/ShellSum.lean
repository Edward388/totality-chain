/-
  ym/ShellSum — T45, cycle 86 (Lad5 step 5): summing volume steps by shells.

    tele_var       |a_{k+1} − a_k| ≤ δ_k for k < n  ⇒  |a_n − a_0| ≤ Σ_{k<n} δ_k
    rng N          [0, …, N−1]
    group_sum      Σ_{y ∈ ys} f(sh y) = Σ_{k < N} f(k) · #{y ∈ ys : sh y = k}      (all shells < N)
    trueIdx        the positions where a mask is true; its length is cnt
    shell_count    if every y with sh y = k lies in the mask B_k, then #{y ∈ ys : sh y = k} ≤ cnt B_k   (ys distinct)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.BallSize

namespace ShellSum

open YMChain Closure Seeds InjCount Signed

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def rng : Nat → List Nat
  | 0 => []
  | n + 1 => rng n ++ [n]

/-- **Telescoping with variable steps.** -/
theorem tele_var (a δ : Nat → R) : ∀ n, (∀ k, k < n → O.le (K.neg (δ k)) (K.add (a (k + 1)) (K.neg (a k))) ∧
      O.le (K.add (a (k + 1)) (K.neg (a k))) (δ k)) →
    O.le (K.neg (sumK K δ (rng n))) (K.add (a n) (K.neg (a 0))) ∧
      O.le (K.add (a n) (K.neg (a 0))) (sumK K δ (rng n))
  | 0, _ => by
    show O.le (K.neg K.zero) (K.add (a 0) (K.neg (a 0))) ∧ O.le (K.add (a 0) (K.neg (a 0))) K.zero
    rw [K.add_neg]
    have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
    rw [e]; exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1, h => by
    have ih := tele_var a δ n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have st := h n (Nat.lt_succ_self n)
    have e : K.add (a (n + 1)) (K.neg (a 0)) = K.add (K.add (a (n + 1)) (K.neg (a n))) (K.add (a n) (K.neg (a 0))) := by
      rw [K.add_assoc, ← K.add_assoc (K.neg (a n)), K.add_comm (K.neg (a n)) (a n), K.add_neg, K.zero_add]
    have es : sumK K δ (rng (n + 1)) = K.add (δ n) (sumK K δ (rng n)) := by
      show sumK K δ (rng n ++ [n]) = _
      rw [MaskSum.sumK_app]
      show K.add (sumK K δ (rng n)) (K.add (δ n) K.zero) = _
      rw [DetChain.add_zero', K.add_comm]
    rw [e, es]
    exact GapG.bnd_add K O _ _ _ _ st ih

theorem mem_rng : ∀ (N k : Nat), memL k (rng N) → k < N
  | 0, _, h => h.elim
  | N + 1, k, h => by
    cases GPerm.memL_app k (rng N) [N] h with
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
    rw [MaskSum.sumK_app]
    show K.add _ (K.add (if j = N then f N else K.zero) K.zero) = f j
    rw [DetChain.add_zero']
    by_cases e : j = N
    · rw [MaskSum.ip e, e]
      rw [(MaskSum.sumK_ext_mem K _ (fun _ => K.zero) (rng N) (fun k hk =>
          MaskSum.ineg (fun h' => Nat.lt_irrefl N (by have := mem_rng N k hk; rw [← h'] at this; exact this)))).trans (MaskSum.sum_zero K _), K.zero_add]
    · rw [MaskSum.ineg e, DetChain.add_zero']
      exact sel_rng f N j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e)

def ccount (sh : Nat → Nat) (k : Nat) (ys : List Nat) : Nat := cnt (ys.map (fun y => decide (sh y = k)))

/-- **Grouping by shells.** -/
theorem group_sum (f : Nat → R) (sh : Nat → Nat) (N : Nat) : ∀ ys : List Nat, (∀ y, memL y ys → sh y < N) →
    sumK K (fun y => f (sh y)) ys = sumK K (fun k => K.mul (f k) (Indep.natR K (ccount sh k ys))) (rng N)
  | [], _ => by
    show K.zero = _
    exact ((sumK_ext K _ (fun _ => K.zero) (fun k => DetChain.mul_zero K _) _).trans (MaskSum.sum_zero K _)).symm
  | y :: ys, h => by
    show K.add (f (sh y)) (sumK K (fun y => f (sh y)) ys) = _
    rw [group_sum f sh N ys (fun y' hy' => h y' (Or.inr hy'))]
    have e : ∀ k, K.mul (f k) (Indep.natR K (ccount sh k (y :: ys)))
        = K.add (if sh y = k then f k else K.zero) (K.mul (f k) (Indep.natR K (ccount sh k ys))) := by
      intro k
      show K.mul (f k) (Indep.natR K (cnt (decide (sh y = k) :: ys.map (fun y => decide (sh y = k))))) = _
      by_cases c : sh y = k
      · rw [MaskSum.ip c, decide_eq_true c]
        show K.mul (f k) (K.add (Indep.natR K (ccount sh k ys)) K.one) = _
        rw [K.distrib, K.mul_comm (f k) K.one, K.one_mul, K.add_comm]
      · rw [MaskSum.ineg c, decide_eq_false c, K.zero_add]; rfl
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

end ShellSum

#print axioms ShellSum.tele_var
#print axioms ShellSum.sel_rng
#print axioms ShellSum.group_sum
#print axioms ShellSum.shell_count

import lib.acc.AccWalsh5
/-
  lib/acc/AccWalshCount5.lean — T46 shared library, P vs NP cell 5' (round 305, W37). Counting step after AccWalsh5.
  AllB n lists {0,1}^n; nzc n counts the sets T ⊆ [n] (as membership lists) whose residue-0 Walsh sum
  Σ_{|x| ≡ 0 mod 5} χ_T(x) is nonzero mod 3. cnt_ge: if a predicate holds on every list with a zeros and b ones, it holds
  on at least C(a+b, b) lists (ch = Pascal binomial). nz_count: for n = a + b + 4, nzc n ≥ C(n, b+i) for some i ∈ {1,2,3,4}.
  With nz_sum/sq_bound (window 5, Pnp2466–2467) and lin_zero (AccMod2Affine) this gives (s+1)^2 ≥ C(n, ⌊n/2⌋ − 2) gates
  for MOD_6 ∘ MOD_2 computing MOD_5 (round 301 chain).
    ch, ch_succ_zero, ch_zero, AllB, cntL, cntL_app, cntL_map, cnt_ge, nzW, nzc, or4, nz_count
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccWalshCount5
open LibAccWin5
open LibAccWalsh5

/-- binomial coefficients by Pascal's rule. -/
def ch : Nat → Nat → Nat
  | 0 => fun k => match k with
    | 0 => 1
    | _ + 1 => 0
  | n + 1 => fun k => match k with
    | 0 => 1
    | k + 1 => ch n k + ch n (k + 1)

theorem ch_succ_zero : ∀ n k, ch n (n + 1 + k) = 0
  | 0, k => by
    show ch 0 (0 + 1 + k) = 0
    rw [show 0 + 1 + k = k + 1 by lib_nat]; rfl
  | n + 1, k => by
    rw [show n + 1 + 1 + k = (n + 1 + k) + 1 by lib_nat]
    show ch n (n + 1 + k) + ch n (n + 1 + k + 1) = 0
    rw [ch_succ_zero n k, show n + 1 + k + 1 = n + 1 + (k + 1) by lib_nat, ch_succ_zero n (k + 1)]

theorem ch_zero : ∀ n, ch n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

def AllB : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (AllB n).map (fun x => false :: x) ++ (AllB n).map (fun x => true :: x)

def cntL (q : List Bool → Bool) : List (List Bool) → Nat
  | [] => 0
  | x :: L => cond (q x) (cntL q L + 1) (cntL q L)

theorem cntL_app (q : List Bool → Bool) : ∀ A B, cntL q (A ++ B) = cntL q A + cntL q B
  | [], B => (Nat.zero_add _).symm
  | x :: A, B => by
    show cond (q x) (cntL q (A ++ B) + 1) (cntL q (A ++ B)) = cond (q x) (cntL q A + 1) (cntL q A) + cntL q B
    rw [cntL_app q A B]
    cases q x
    · rfl
    · show cntL q A + cntL q B + 1 = cntL q A + 1 + cntL q B
      lib_nat

theorem cntL_map (q : List Bool → Bool) (f : List Bool → List Bool) :
    ∀ L, cntL q (L.map f) = cntL (fun x => q (f x)) L
  | [] => rfl
  | x :: L => by
    show cond (q (f x)) (cntL q (L.map f) + 1) (cntL q (L.map f)) = cond (q (f x)) (cntL _ L + 1) (cntL _ L)
    rw [cntL_map q f L]

theorem cnt_split (q : List Bool → Bool) (n : Nat) :
    cntL q (AllB (n + 1)) = cntL (fun x => q (false :: x)) (AllB n) + cntL (fun x => q (true :: x)) (AllB n) := by
  show cntL q ((AllB n).map (fun x => false :: x) ++ (AllB n).map (fun x => true :: x)) = _
  rw [cntL_app, cntL_map, cntL_map]

theorem cnt_ge : ∀ n a b, a + b = n → ∀ q : List Bool → Bool,
    (∀ ts, cntF ts = a → cntT ts = b → q ts = true) → ch n b ≤ cntL q (AllB n)
  | 0, a, b, e, q, h => by
    match a, b, e with
    | 0, 0, _ =>
      show 1 ≤ cond (q []) (0 + 1) 0
      rw [h [] rfl rfl]; exact Nat.le_refl 1
    | a' + 1, b', e => exact absurd e (fun h' => Nat.noConfusion ((show a' + 1 + b' = (a' + b') + 1 by lib_nat).symm.trans h'))
    | 0, b' + 1, e => exact absurd e (fun h' => Nat.noConfusion ((show 0 + (b' + 1) = b' + 1 by lib_nat).symm.trans h'))
  | n + 1, a, b, e, q, h => by
    rw [cnt_split]
    match a, b, e with
    | 0, 0, e => exact absurd e (by intro h'; exact Nat.noConfusion h')
    | a + 1, 0, e =>
      have e' : a + 0 = n := Nat.succ.inj ((show a + 0 + 1 = a + 1 + 0 by lib_nat).trans e)
      have r := cnt_ge n a 0 e' (fun x => q (false :: x)) (fun ts h1 h2 => h (false :: ts) (congrArg (· + 1) h1) h2)
      rw [ch_zero] at r
      exact Nat.le_trans r (Nat.le_add_right _ _)
    | 0, b + 1, e =>
      have e' : 0 + b = n := Nat.succ.inj ((show 0 + b + 1 = 0 + (b + 1) by lib_nat).trans e)
      have r := cnt_ge n 0 b e' (fun x => q (true :: x)) (fun ts h1 h2 => h (true :: ts) h1 (congrArg (· + 1) h2))
      have z : ch n (b + 1) = 0 := by
        have e2 : n = b := by rw [← e']; lib_nat
        rw [e2, show b + 1 = b + 1 + 0 by rfl]; exact ch_succ_zero b 0
      show ch n b + ch n (b + 1) ≤ _
      rw [z, Nat.add_zero]
      exact Nat.le_trans r (Nat.le_add_left _ _)
    | a + 1, b + 1, e =>
      have e1 : a + (b + 1) = n := Nat.succ.inj ((show a + (b + 1) + 1 = a + 1 + (b + 1) by lib_nat).trans e)
      have e2 : a + 1 + b = n := Nat.succ.inj ((show a + 1 + b + 1 = a + 1 + (b + 1) by lib_nat).trans e)
      have r1 := cnt_ge n a (b + 1) e1 (fun x => q (false :: x)) (fun ts h1 h2 => h (false :: ts) (congrArg (· + 1) h1) h2)
      have r2 := cnt_ge n (a + 1) b e2 (fun x => q (true :: x)) (fun ts h1 h2 => h (true :: ts) h1 (congrArg (· + 1) h2))
      show ch n b + ch n (b + 1) ≤ _
      rw [Nat.add_comm (ch n b)]
      exact Nat.add_le_add r1 r2

/-- the residue-0 Walsh sum of T is nonzero mod 3. -/
def nzW (ts : List Bool) : Bool := nz (L (sumR ((allX ts).map (term ts))))

/-- number of T ⊆ [n] with nonzero residue-0 Walsh sum. -/
def nzc (n : Nat) : Nat := cntL nzW (AllB n)

theorem or4 (p q r s : Bool) (h : (p || q || r || s) = true) :
    p = true ∨ q = true ∨ r = true ∨ s = true := by
  cases p <;> cases q <;> cases r <;> cases s
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr rfl))
    | exact absurd h (fun h' => Bool.noConfusion h')

theorem lev (n a b : Nat) (e : a + b = n) (h : nz (L (Q a b)) = true) : ch n b ≤ nzc n :=
  cnt_ge n a b e nzW (fun ts h1 h2 => by
    show nz (L (sumR ((allX ts).map (term ts)))) = true
    rw [wsum_eq, h1, h2]; exact h)

/-- **For n = a + b + 4, at least C(n, b + i) sets T have nonzero residue-0 Walsh sum, for some i ∈ {1, 2, 3, 4}.** -/
theorem nz_count (a b : Nat) :
    ch (a + b + 4) (b + 1) ≤ nzc (a + b + 4) ∨ ch (a + b + 4) (b + 1 + 1) ≤ nzc (a + b + 4)
      ∨ ch (a + b + 4) (b + 2 + 1) ≤ nzc (a + b + 4) ∨ ch (a + b + 4) (b + 3 + 1) ≤ nzc (a + b + 4) := by
  match or4 _ _ _ _ (walsh_win5 a b) with
  | Or.inl h => exact Or.inl (lev _ _ _ (by lib_nat) h)
  | Or.inr (Or.inl h) => exact Or.inr (Or.inl (lev _ _ _ (by lib_nat) h))
  | Or.inr (Or.inr (Or.inl h)) => exact Or.inr (Or.inr (Or.inl (lev _ _ _ (by lib_nat) h)))
  | Or.inr (Or.inr (Or.inr h)) => exact Or.inr (Or.inr (Or.inr (lev _ _ _ (by lib_nat) h)))

end LibAccWalshCount5

#print axioms LibAccWalshCount5.ch_succ_zero
#print axioms LibAccWalshCount5.ch_zero
#print axioms LibAccWalshCount5.cntL_app
#print axioms LibAccWalshCount5.cntL_map
#print axioms LibAccWalshCount5.cnt_split
#print axioms LibAccWalshCount5.cnt_ge
#print axioms LibAccWalshCount5.or4
#print axioms LibAccWalshCount5.lev
#print axioms LibAccWalshCount5.nz_count

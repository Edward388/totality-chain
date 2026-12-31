/-
  lib/acc/AccSpars.lean — T46 shared library, P vs NP cell 5' (round 1175, ladder X5a of W66xm3).
  Sparse expansions over F_3 in the eps basis: evL L x = sum of c * eps T x over the entries (T, c) of L.
    coef_zero: the Walsh coefficient of evL L at a mask with no entry in L is 0 (orth);
    supp_hit: if g agrees with evL L mod 3 and its Walsh coefficient at m is 1 or 2 mod 3, L has an entry at m;
    cnt_bound / spars_bound: if this holds at every mask except z and u, then 2^n <= |L| + 2
      (counting by Nat sums over all masks: sumN_delta, sumN_cnt, sumN_one).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Aff
namespace LibAccSpars
open LibAccFpDeg LibAccWalsh3

/-- A sparse expansion: sum of c * eps T x over the entries (T, c). -/
def evL : List (List Bool × Int) → List Bool → Int
  | [], _ => 0
  | (T, c) :: L, x => c * eps T x + evL L x

/-- Number of entries with mask m. -/
def cntM : List (List Bool × Int) → List Bool → Nat
  | [], _ => 0
  | (T, _) :: L, m => cond (eqB T m) 1 0 + cntM L m

def lenOK (n : Nat) : List (List Bool × Int) → Prop
  | [] => True
  | (T, _) :: L => T.length = n ∧ lenOK n L

theorem coef_zero (n : Nat) (m : List Bool) (hm : m.length = n) :
    ∀ L : List (List Bool × Int), lenOK n L → cntM L m = 0 → sumV n (fun x => evL L x * eps m x) = 0
  | [], _, _ => by
    rw [sumV_congr n (fun x => evL [] x * eps m x) (fun _ => (0 : Int)) (fun x _ => by
      show 0 * eps m x = 0; generalize eps m x = e; lib_int)]
    exact sumV_zero n
  | (T, c) :: L, hL, h => by
    have hT : T.length = n := hL.1
    have hc : eqB T m = false ∧ cntM L m = 0 := by
      have h' : cond (eqB T m) 1 0 + cntM L m = 0 := h
      revert h'
      generalize eqB T m = b
      generalize cntM L m = k
      cases b <;> cases k <;> intro h' <;> first | exact ⟨rfl, rfl⟩ | exact Nat.noConfusion h'
    rw [sumV_congr n (fun x => evL ((T, c) :: L) x * eps m x) (fun x => c * (eps T x * eps m x) + evL L x * eps m x)
      (fun x _ => by
        show (c * eps T x + evL L x) * eps m x = c * (eps T x * eps m x) + evL L x * eps m x
        generalize eps T x = a; generalize evL L x = b; generalize eps m x = e; lib_int)]
    rw [sumV_add, sumV_mul, orth n T m hT hm, hc.1, coef_zero n m hm L hL.2 hc.2]
    show c * 0 + 0 = 0
    lib_int

/-- 3k + 1 and 3k + 2 are never multiples of 3. -/
theorem res_ne (a k : Int) (h : a = 3 * k + 1 ∨ a = 3 * k + 2) (h0 : CongM 3 a 0) : False := by
  obtain ⟨j, hj⟩ := h0
  have key : ∀ r : Int, (r = 1 ∨ r = 2) → 3 * (j - k) = r → False := by
    intro r hr e
    revert e
    generalize j - k = d
    intro e
    match d, hr with
    | Int.ofNat 0, Or.inl hr => rw [hr] at e; exact Int.noConfusion e (fun e => Nat.noConfusion e)
    | Int.ofNat 0, Or.inr hr => rw [hr] at e; exact Int.noConfusion e (fun e => Nat.noConfusion e)
    | Int.ofNat (d + 1), Or.inl hr =>
      rw [hr] at e; exact Int.noConfusion e (fun e => Nat.noConfusion (Nat.succ.inj e))
    | Int.ofNat (d + 1), Or.inr hr =>
      rw [hr] at e; exact Int.noConfusion e (fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e)))
    | Int.negSucc d, Or.inl hr => rw [hr] at e; exact Int.noConfusion e
    | Int.negSucc d, Or.inr hr => rw [hr] at e; exact Int.noConfusion e
  cases h with
  | inl h => exact key 1 (Or.inl rfl) (by
      calc 3 * (j - k) = (a - 0) - 3 * k := by rw [hj]; lib_int
        _ = 1 := by rw [h]; lib_int)
  | inr h => exact key 2 (Or.inr rfl) (by
      calc 3 * (j - k) = (a - 0) - 3 * k := by rw [hj]; lib_int
        _ = 2 := by rw [h]; lib_int)

/-- **Support.** If g agrees mod 3 with the expansion L on every input of length n, and the Walsh coefficient of g
    at m is 1 or 2 mod 3, then some entry of L has mask m. -/
theorem supp_hit (n : Nat) (g : List Bool → Int) (L : List (List Bool × Int)) (hL : lenOK n L)
    (hg : ∀ x, x.length = n → CongM 3 (g x) (evL L x)) (m : List Bool) (hm : m.length = n)
    (hc : ∃ k : Int, sumV n (fun x => g x * eps m x) = 3 * k + 1 ∨ sumV n (fun x => g x * eps m x) = 3 * k + 2) :
    1 ≤ cntM L m := by
  obtain ⟨k, hk⟩ := hc
  have hcm : CongM 3 (sumV n (fun x => g x * eps m x)) (sumV n (fun x => evL L x * eps m x)) :=
    sumV_cm 3 n _ _ (fun x hx => cm_mul (hg x hx) (cm_refl 3 (eps m x)))
  revert hcm
  generalize hq : cntM L m = q
  intro hcm
  match q, hq with
  | 0, hq =>
    rw [coef_zero n m hm L hL hq] at hcm
    exact absurd (res_ne _ k hk hcm) id
  | q + 1, _ => exact Nat.succ_le_succ (Nat.zero_le q)

/-- Nat-valued sum over all inputs of length n. -/
def sumN : Nat → (List Bool → Nat) → Nat
  | 0, F => F []
  | n + 1, F => sumN n (fun x => F (false :: x)) + sumN n (fun x => F (true :: x))

theorem sumN_le : ∀ (n : Nat) (F G : List Bool → Nat), (∀ x, x.length = n → F x ≤ G x) → sumN n F ≤ sumN n G
  | 0, _, _, h => h [] rfl
  | n + 1, _, _, h => Nat.add_le_add (sumN_le n _ _ (fun x hx => h (false :: x) (congrArg (· + 1) hx)))
      (sumN_le n _ _ (fun x hx => h (true :: x) (congrArg (· + 1) hx)))

theorem sumN_add : ∀ (n : Nat) (F G : List Bool → Nat), sumN n (fun x => F x + G x) = sumN n F + sumN n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    show sumN n (fun x => F (false :: x) + G (false :: x)) + sumN n (fun x => F (true :: x) + G (true :: x)) =
      (sumN n (fun x => F (false :: x)) + sumN n (fun x => F (true :: x))) +
      (sumN n (fun x => G (false :: x)) + sumN n (fun x => G (true :: x)))
    rw [sumN_add n, sumN_add n]
    generalize sumN n (fun x => F (false :: x)) = a
    generalize sumN n (fun x => F (true :: x)) = b
    generalize sumN n (fun x => G (false :: x)) = c
    generalize sumN n (fun x => G (true :: x)) = d
    lib_nat

theorem sumN_congr : ∀ (n : Nat) (F G : List Bool → Nat), (∀ x, x.length = n → F x = G x) → sumN n F = sumN n G
  | 0, _, _, h => h [] rfl
  | n + 1, F, G, h => by
    show sumN n (fun x => F (false :: x)) + sumN n (fun x => F (true :: x)) =
      sumN n (fun x => G (false :: x)) + sumN n (fun x => G (true :: x))
    rw [sumN_congr n (fun x => F (false :: x)) (fun x => G (false :: x)) (fun x hx => h (false :: x) (congrArg (· + 1) hx)),
      sumN_congr n (fun x => F (true :: x)) (fun x => G (true :: x)) (fun x hx => h (true :: x) (congrArg (· + 1) hx))]

theorem sumN_zero : ∀ n : Nat, sumN n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by show sumN n (fun _ => 0) + sumN n (fun _ => 0) = 0; rw [sumN_zero n]

theorem sumN_delta : ∀ (n : Nat) (T : List Bool), T.length = n → sumN n (fun m => cond (eqB T m) 1 0) = 1
  | 0, [], _ => rfl
  | 0, _ :: _, h => Nat.noConfusion h
  | n + 1, [], h => Nat.noConfusion h
  | n + 1, false :: T, h => by
    show sumN n (fun m => cond (eqB T m) 1 0) + sumN n (fun m => cond ((false == true) && eqB T m) 1 0) = 1
    rw [sumN_delta n T (Nat.succ.inj h)]
    show 1 + sumN n (fun _ => 0) = 1
    rw [sumN_zero]
  | n + 1, true :: T, h => by
    show sumN n (fun m => cond ((true == false) && eqB T m) 1 0) + sumN n (fun m => cond (eqB T m) 1 0) = 1
    rw [sumN_delta n T (Nat.succ.inj h)]
    show sumN n (fun _ => 0) + 1 = 1
    rw [sumN_zero]

theorem sumN_cnt (n : Nat) : ∀ L : List (List Bool × Int), lenOK n L → sumN n (fun m => cntM L m) = L.length
  | [], _ => sumN_zero n
  | (T, c) :: L, hL => by
    show sumN n (fun m => cond (eqB T m) 1 0 + cntM L m) = L.length + 1
    rw [sumN_add, sumN_delta n T hL.1, sumN_cnt n L hL.2, Nat.add_comm]

theorem sumN_one : ∀ n : Nat, sumN n (fun _ => 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show sumN n (fun _ => 1) + sumN n (fun _ => 1) = 2 ^ n * 2
    rw [sumN_one n]
    generalize 2 ^ n = z
    lib_nat

/-- **Counting.** If every mask m of length n other than z and u has an entry in L, then 2^n <= |L| + 2. -/
theorem cnt_bound (n : Nat) (L : List (List Bool × Int)) (hL : lenOK n L) (z u : List Bool) (hz : z.length = n)
    (hu : u.length = n) (h : ∀ m, m.length = n → eqB z m = false → eqB u m = false → 1 ≤ cntM L m) :
    2 ^ n ≤ L.length + 2 := by
  have hp : ∀ m, m.length = n → 1 ≤ cond (eqB z m) 1 0 + cond (eqB u m) 1 0 + cntM L m := by
    intro m hm
    have hh := h m hm
    revert hh
    generalize eqB z m = a
    generalize eqB u m = b
    cases a <;> cases b <;> intro hh
    · exact Nat.le_trans (hh rfl rfl) (Nat.le_add_left _ _)
    · exact Nat.le_trans (Nat.le_refl 1) (Nat.le_add_right _ _)
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (Nat.le_add_right 1 1) (Nat.le_add_right _ _)
  have hs := sumN_le n (fun _ => 1) _ hp
  rw [sumN_one, sumN_add, sumN_add, sumN_delta n z hz, sumN_delta n u hu, sumN_cnt n L hL] at hs
  rw [Nat.add_comm (List.length L) 2]
  exact hs

/-- **Sparsity bound.** If g agrees mod 3 with an expansion L on all inputs of length n and the Walsh coefficient of
    g at every mask other than z and u is 1 or 2 mod 3, then 2^n <= |L| + 2. -/
theorem spars_bound (n : Nat) (g : List Bool → Int) (L : List (List Bool × Int)) (hL : lenOK n L)
    (hg : ∀ x, x.length = n → CongM 3 (g x) (evL L x)) (z u : List Bool) (hz : z.length = n) (hu : u.length = n)
    (hc : ∀ m, m.length = n → eqB z m = false → eqB u m = false →
      ∃ k : Int, sumV n (fun x => g x * eps m x) = 3 * k + 1 ∨ sumV n (fun x => g x * eps m x) = 3 * k + 2) :
    2 ^ n ≤ L.length + 2 :=
  cnt_bound n L hL z u hz hu (fun m hm h1 h2 => supp_hit n g L hL hg m hm (hc m hm h1 h2))

end LibAccSpars

#print axioms LibAccSpars.spars_bound
#print axioms LibAccSpars.cnt_bound
#print axioms LibAccSpars.supp_hit
#print axioms LibAccSpars.coef_zero
#print axioms LibAccSpars.res_ne
#print axioms LibAccSpars.sumN_le
#print axioms LibAccSpars.sumN_add
#print axioms LibAccSpars.sumN_congr
#print axioms LibAccSpars.sumN_zero
#print axioms LibAccSpars.sumN_delta
#print axioms LibAccSpars.sumN_cnt
#print axioms LibAccSpars.sumN_one

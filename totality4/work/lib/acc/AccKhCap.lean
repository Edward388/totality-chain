/-
  lib/acc/AccKhCap.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 185 (wall W35b, the
  Khrapchenko barrier): the edge measure can never exceed n^2. If every edge joins points that differ at one of the
  variables 0..n-1 and each point has at most one neighbour across at any given variable (HA, HB), then each point has
  at most n neighbours across (deg_le), so E(A,B) ≤ n·|A|, E(A,B) ≤ n·|B| and E^2 ≤ n^2·|A|·|B| (kh_cap): Khrapchenko's
  method gives at most quadratic bounds.
    sN, sN_add, sN_const, sN_mono, one_le_sN, cnt_le_sN, deg_le, kh_cap
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKou

namespace LibAccKhCap
open LibAccSubbot LibAccSubbotDepth LibAccKhrap LibAccKhrapPar LibAccKou

/-- Σ_{j<n} f j. -/
def sN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sN f n + f n

theorem sN_add (f g : Nat → Nat) : ∀ n, sN (fun j => f j + g j) n = sN f n + sN g n
  | 0 => rfl
  | n + 1 => by
    show sN (fun j => f j + g j) n + (f n + g n) = sN f n + f n + (sN g n + g n)
    rw [sN_add f g n]
    generalize sN f n = a
    generalize sN g n = b
    lib_nat

theorem sN_const (c : Nat) : ∀ n, sN (fun _ => c) n = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show sN (fun _ => c) n + c = (n + 1) * c
    rw [sN_const c n, Nat.succ_mul]

theorem sN_mono (f g : Nat → Nat) (h : ∀ j, f j ≤ g j) : ∀ n, sN f n ≤ sN g n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sN_mono f g h n) (h n)

theorem one_le_sN (q : Nat → Bool) : ∀ n j, j < n → q j = true → 1 ≤ sN (fun i => b2n (q i)) n
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj, hq => by
    show 1 ≤ sN (fun i => b2n (q i)) n + b2n (q n)
    match Nat.lt_or_ge j n with
    | Or.inl hlt => exact Nat.le_trans (one_le_sN q n j hlt hq) (Nat.le_add_right _ _)
    | Or.inr hge =>
      have hjn : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) hge
      rw [← hjn, hq]
      exact Nat.le_add_left 1 _

section
variable {V : Type}

theorem cnt_le_sN (p : V → Bool) (q : Nat → V → Bool) (n : Nat) (hpq : ∀ y, p y = true → ∃ j, j < n ∧ q j y = true) :
    ∀ B : List V, cnt p B ≤ sN (fun j => cnt (fun y => p y && q j y) B) n
  | [] => by
    show 0 ≤ _
    exact Nat.zero_le _
  | y :: B => by
    show b2n (p y) + cnt p B ≤ sN (fun j => b2n (p y && q j y) + cnt (fun y => p y && q j y) B) n
    rw [sN_add]
    refine Nat.add_le_add ?_ (cnt_le_sN p q n hpq B)
    match hp : p y with
    | false => exact Nat.zero_le _
    | true =>
      match hpq y hp with
      | ⟨j, hj, hq⟩ =>
        exact Nat.le_trans (one_le_sN (fun i => q i y) n j hj hq) (Nat.le_of_eq rfl)

end

section
variable {V : Type} (val : V → Nat → Bool) (e : V → V → Bool)

theorem deg_le (n : Nat) (hn : ∀ x y, e x y = true → ∃ j, j < n ∧ bne (val x j) (val y j) = true)
    (B : List V) (hb : HB val e B) (x : V) : cnt (e x) B ≤ n :=
  Nat.le_trans (cnt_le_sN (e x) (fun j y => bne (val x j) (val y j)) n (fun y h => hn x y h) B)
    (Nat.le_trans (sN_mono _ _ (fun j => hb x j) n) (Nat.le_of_eq ((sN_const 1 n).trans (Nat.mul_one n))))

/-- **Khrapchenko barrier**: the edge measure is at most n^2. -/
theorem kh_cap (n : Nat) (hn : ∀ x y, e x y = true → ∃ j, j < n ∧ bne (val x j) (val y j) = true)
    (A B : List V) (ha : HA val e A) (hb : HB val e B) :
    EE e A B * EE e A B ≤ (n * n) * (sz A * sz B) := by
  have h1 : EE e A B ≤ n * sz A := by
    show sm (fun x => cnt (e x) B) A ≤ n * sz A
    rw [← sm_const]
    exact sm_le (fun _ => True) _ _ (fun x _ => deg_le val e n hn B hb x) A (allT A)
  have h2 : EE e A B ≤ n * sz B := by
    show sm (fun x => cnt (e x) B) A ≤ n * sz B
    rw [swap, ← sm_const]
    refine sm_le (fun _ => True) _ _ (fun y _ => ?_) B (allT B)
    exact Nat.le_trans (cnt_le_sN (fun x => e x y) (fun j x => bne (val x j) (val y j)) n (fun x h => hn x y h) A)
      (Nat.le_trans (sN_mono _ _ (fun j => ha y j) n) (Nat.le_of_eq ((sN_const 1 n).trans (Nat.mul_one n))))
  refine Nat.le_trans (Nat.mul_le_mul h1 h2) (Nat.le_of_eq ?_)
  generalize sz A = a
  generalize sz B = b
  lib_nat

end

end LibAccKhCap

#print axioms LibAccKhCap.sN_add
#print axioms LibAccKhCap.sN_const
#print axioms LibAccKhCap.sN_mono
#print axioms LibAccKhCap.one_le_sN
#print axioms LibAccKhCap.cnt_le_sN
#print axioms LibAccKhCap.deg_le
#print axioms LibAccKhCap.kh_cap

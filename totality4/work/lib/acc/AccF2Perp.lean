/-
  lib/acc/AccF2Perp.lean — T46 shared library, P vs NP cell 5' (round 1378, ladder Z2b for zs4_z2). Counting the
  orthogonal complement over GF(2) by double counting. Vectors V 0, ..., V (k-1) (Boolean functions, first N
  coordinates) are independent when the only XOR combination comb k c V vanishing below N is c = 0 (below k). The
  syndrome of x is syn N V x j = dot N x (V j). perp_count: for independent V, 2^k * Z = 2^N, where Z is the number of
  x in {0,1}^N whose syndrome vanishes below k (x orthogonal to every V j). Proof: count pairs (x, c) with
  dot N x (comb c) = 0 in both orders (bilin: dot N x (comb k c V) = dot k c (syn N V x); fsum_swap), using the balance
  law ecnt_half / ecnt_zero on each side and that the cube has exactly one zero vector (zeros_one).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2Enum
namespace LibAccF2Perp
set_option autoImplicit false
open LibAccF2Enum (fsum fsum_app fsum_map fsum_congr fsum_add upd allB dot dot_agree upd_lt upd_self dot_upd ecnt ecnt_half
  ecnt_zero len_allB)

/-- XOR combination of the vectors V j (j < k) with coefficients c. -/
def comb (k : Nat) (c : Nat → Bool) (V : Nat → Nat → Bool) : Nat → Bool := fun i => dot k c (fun j => V j i)

/-- the syndrome of x. -/
def syn (N : Nat) (V : Nat → Nat → Bool) (x : Nat → Bool) : Nat → Bool := fun j => dot N x (V j)

theorem dot_xor (c : Nat → Bool) (a b : Nat → Bool) : ∀ k, dot k c (fun j => xor (a j) (b j)) = xor (dot k c a) (dot k c b)
  | 0 => rfl
  | k + 1 => by
    show xor (dot k c (fun j => xor (a j) (b j))) (c k && xor (a k) (b k)) =
      xor (xor (dot k c a) (c k && a k)) (xor (dot k c b) (c k && b k))
    rw [dot_xor c a b k]
    generalize dot k c a = p; generalize dot k c b = q
    cases c k <;> cases a k <;> cases b k <;> cases p <;> cases q <;> rfl

theorem dot_and (c : Nat → Bool) (t : Bool) (w : Nat → Bool) : ∀ k, dot k c (fun j => t && w j) = (t && dot k c w)
  | 0 => by cases t <;> rfl
  | k + 1 => by
    show xor (dot k c (fun j => t && w j)) (c k && (t && w k)) = (t && xor (dot k c w) (c k && w k))
    rw [dot_and c t w k]
    generalize dot k c w = p
    cases t <;> cases c k <;> cases w k <;> cases p <;> rfl

theorem dot_zero (c : Nat → Bool) : ∀ k, dot k c (fun _ => false) = false
  | 0 => rfl
  | k + 1 => by
    show xor (dot k c (fun _ => false)) (c k && false) = false
    rw [dot_zero c k]; cases c k <;> rfl

theorem dot_congr2 (c : Nat → Bool) (a b : Nat → Bool) : ∀ k, (∀ j, a j = b j) → dot k c a = dot k c b
  | 0, _ => rfl
  | k + 1, h => by
    show xor (dot k c a) (c k && a k) = xor (dot k c b) (c k && b k)
    rw [dot_congr2 c a b k h, h k]

/-- **bilinearity**. -/
theorem bilin (k : Nat) (c : Nat → Bool) (V : Nat → Nat → Bool) (x : Nat → Bool) :
    ∀ N, dot N x (comb k c V) = dot k c (syn N V x)
  | 0 => (dot_congr2 c _ _ k (fun _ => rfl)).trans (dot_zero c k) ▸ rfl
  | N + 1 => by
    show xor (dot N x (comb k c V)) (x N && dot k c (fun j => V j N)) = dot k c (fun j => xor (dot N x (V j)) (x N && V j N))
    rw [bilin k c V x N, dot_xor c _ _ k, dot_and c (x N) _ k]
    rfl

theorem fsum_swap {A C : Type} (f : A → C → Nat) (m : List C) : ∀ l : List A,
    fsum l (fun a => fsum m (fun c => f a c)) = fsum m (fun c => fsum l (fun a => f a c))
  | [] => by
    show 0 = fsum m (fun _ => 0)
    exact (zero_sum m).symm
  | a :: l => by
    show fsum m (fun c => f a c) + fsum l (fun a => fsum m (fun c => f a c)) = fsum m (fun c => f a c + fsum l (fun a => f a c))
    rw [fsum_swap f m l, fsum_add]
where
  zero_sum : ∀ m : List C, fsum m (fun _ => 0) = 0
    | [] => rfl
    | _ :: m => by show 0 + fsum m (fun _ => 0) = 0; rw [zero_sum m]

theorem fsum_mul_l {A : Type} (f : A → Nat) (t : Nat) : ∀ l : List A, fsum l (fun a => t * f a) = t * fsum l f
  | [] => rfl
  | a :: l => by
    show t * f a + fsum l (fun a => t * f a) = t * (f a + fsum l f)
    rw [fsum_mul_l f t l, Nat.left_distrib]

/-- zero test below k. -/
def zeroB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, s => !s k && zeroB k s

theorem zeroB_t (s : Nat → Bool) : ∀ k, zeroB k s = true → ∀ i, i < k → s i = false
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | k + 1, h, i, hi => by
    have h' : (!s k && zeroB k s) = true := h
    cases e1 : s k with
    | true => rw [e1] at h'; exact nomatch h'
    | false =>
      rw [e1] at h'
      cases Nat.lt_or_ge i k with
      | inl hl => exact zeroB_t s k h' i hl
      | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) hg]; exact e1

theorem zeroB_f (s : Nat → Bool) : ∀ k, zeroB k s = false → Exists fun i => i < k ∧ s i = true
  | 0, h => nomatch h
  | k + 1, h => by
    have h' : (!s k && zeroB k s) = false := h
    cases e1 : s k with
    | true => exact ⟨k, Nat.lt_succ_self k, e1⟩
    | false =>
      rw [e1] at h'
      have ⟨i, hi, hs⟩ := zeroB_f s k h'
      exact ⟨i, Nat.lt_succ_of_lt hi, hs⟩

theorem zeroB_of (s : Nat → Bool) : ∀ k, (∀ i, i < k → s i = false) → zeroB k s = true
  | 0, _ => rfl
  | k + 1, h => by
    show (!s k && zeroB k s) = true
    rw [h k (Nat.lt_succ_self k), zeroB_of s k (fun i hi => h i (Nat.lt_succ_of_lt hi))]; rfl

/-- 2 * (number of c with dot k c s = 0) = 2^k + [s = 0] 2^k. -/
theorem two_ecnt (s : Nat → Bool) (k : Nat) : 2 * ecnt k s false = 2 ^ k + cond (zeroB k s) (2 ^ k) 0 := by
  cases e : zeroB k s with
  | true =>
    rw [ecnt_zero s k (zeroB_t s k e)]; show 2 * 2 ^ k = 2 ^ k + 2 ^ k; lib_nat
  | false =>
    rw [ecnt_half s k (zeroB_f s k e) false]; show 2 ^ k = 2 ^ k + 0; rfl

theorem zeroB_upd (k : Nat) (b : Bool) (c : Nat → Bool) : zeroB (k + 1) (upd k b c) = (!b && zeroB k c) := by
  show (!upd k b c k && zeroB k (upd k b c)) = (!b && zeroB k c)
  rw [upd_self, agree k (fun i hi => upd_lt k b c i hi)]
where
  agree : ∀ k, (∀ i, i < k → upd k b c i = c i) → zeroB k (upd k b c) = zeroB k c := fun k h => by
    exact ag k (upd k b c) c h
  ag : ∀ m (s t : Nat → Bool), (∀ i, i < m → s i = t i) → zeroB m s = zeroB m t
    | 0, _, _, _ => rfl
    | m + 1, s, t, h => by
      show (!s m && zeroB m s) = (!t m && zeroB m t)
      rw [h m (Nat.lt_succ_self m), ag m s t (fun i hi => h i (Nat.lt_succ_of_lt hi))]

/-- the cube has exactly one zero vector. -/
theorem zeros_one : ∀ k, fsum (allB k) (fun c => cond (zeroB k c) 1 0) = 1
  | 0 => rfl
  | k + 1 => by
    show fsum ((allB k).map (upd k false) ++ (allB k).map (upd k true)) (fun c => cond (zeroB (k + 1) c) 1 0) = 1
    rw [fsum_app, fsum_map, fsum_map]
    have e1 : ∀ c : Nat → Bool, cond (zeroB (k + 1) (upd k false c)) 1 0 = cond (zeroB k c) 1 0 := fun c => by
      rw [zeroB_upd]; rfl
    have e2 : ∀ c : Nat → Bool, cond (zeroB (k + 1) (upd k true c)) 1 0 = 0 := fun c => by
      rw [zeroB_upd]; rfl
    rw [fsum_congr _ _ _ e1, fsum_congr _ _ _ e2, zeros_one k, LibAccF2Perp.fsum_swap.zero_sum]

/-- search for a 1 below N. -/
def search : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | N + 1, s => s N || search N s

theorem search_t : ∀ N (s : Nat → Bool), search N s = true → Exists fun i => i < N ∧ s i = true
  | 0, _, h => nomatch h
  | N + 1, s, h => by
    cases e : s N with
    | true => exact ⟨N, Nat.lt_succ_self N, e⟩
    | false =>
      have h' : (s N || search N s) = true := h
      rw [e] at h'
      have ⟨i, hi, hs⟩ := search_t N s h'
      exact ⟨i, Nat.lt_succ_of_lt hi, hs⟩

theorem search_f : ∀ N (s : Nat → Bool), search N s = false → ∀ i, i < N → s i = false
  | 0, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | N + 1, s, h, i, hi => by
    have h' : (s N || search N s) = false := h
    cases e : s N with
    | true => rw [e] at h'; exact nomatch h'
    | false =>
      rw [e] at h'
      cases Nat.lt_or_ge i N with
      | inl hl => exact search_f N s h' i hl
      | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) hg]; exact e

/-- independence: the only combination vanishing below N is the zero one. -/
def Indep (N k : Nat) (V : Nat → Nat → Bool) : Prop :=
  ∀ c : Nat → Bool, (∀ i, i < N → comb k c V i = false) → ∀ j, j < k → c j = false

/-- **perp_count**: 2^k Z = 2^N. -/
theorem perp_count (N k : Nat) (V : Nat → Nat → Bool) (hI : Indep N k V) :
    2 ^ k * fsum (allB N) (fun x => cond (zeroB k (syn N V x)) 1 0) = 2 ^ N := by
  -- P = number of pairs (x, c) with dot N x (comb c) = false
  have hx : 2 * fsum (allB N) (fun x => ecnt k (syn N V x) false) =
      2 ^ k * 2 ^ N + 2 ^ k * fsum (allB N) (fun x => cond (zeroB k (syn N V x)) 1 0) := by
    rw [← fsum_mul_l, fsum_congr _ (fun x => 2 ^ k + 2 ^ k * cond (zeroB k (syn N V x)) 1 0) _
      (fun x => by
        rw [two_ecnt]
        cases zeroB k (syn N V x) with
        | true => exact congrArg (2 ^ k + ·) (Nat.mul_one _).symm
        | false => exact congrArg (2 ^ k + ·) (Nat.mul_zero _).symm),
      fsum_add, fsum_congr (fun _ => 2 ^ k) (fun _ => 2 ^ k * 1) _ (fun _ => (Nat.mul_one _).symm), fsum_mul_l, len_allB,
      fsum_mul_l]
  have hc : 2 * fsum (allB k) (fun c => ecnt N (comb k c V) false) = 2 ^ N * 2 ^ k + 2 ^ N := by
    rw [← fsum_mul_l]
    have e : ∀ c : Nat → Bool, 2 * ecnt N (comb k c V) false = 2 ^ N + 2 ^ N * cond (zeroB k c) 1 0 := fun c => by
      cases ez : zeroB k c with
      | true =>
        have : ∀ i, i < N → comb k c V i = false := fun i _ => by
          show dot k c (fun j => V j i) = false
          exact (dot_congr2' c (fun j => V j i) k (zeroB_t c k ez)).trans (dot_zero_c (fun j => V j i) k)
        rw [ecnt_zero _ N this]; show 2 * 2 ^ N = 2 ^ N + 2 ^ N * 1; lib_nat
      | false =>
        have ⟨j, hj, hcj⟩ := zeroB_f c k ez
        have hne : Exists fun i => i < N ∧ comb k c V i = true := by
          cases sr : LibAccF2Perp.search N (comb k c V) with
          | true => exact LibAccF2Perp.search_t N (comb k c V) sr
          | false =>
            have := hI c (LibAccF2Perp.search_f N (comb k c V) sr) j hj
            rw [hcj] at this; exact nomatch this
        rw [ecnt_half _ N hne false]; show 2 ^ N = 2 ^ N + 2 ^ N * 0; rfl
    rw [fsum_congr _ _ _ e, fsum_add, fsum_congr (fun _ => 2 ^ N) (fun _ => 2 ^ N * 1) _ (fun _ => (Nat.mul_one _).symm),
      fsum_mul_l, len_allB, fsum_mul_l, zeros_one, Nat.mul_one]
  -- both count the same pairs
  have hsame : fsum (allB N) (fun x => ecnt k (syn N V x) false) = fsum (allB k) (fun c => ecnt N (comb k c V) false) := by
    show fsum (allB N) (fun x => fsum (allB k) (fun c => cond (Bool.beq (dot k c (syn N V x)) false) 1 0)) =
      fsum (allB k) (fun c => fsum (allB N) (fun x => cond (Bool.beq (dot N x (comb k c V)) false) 1 0))
    rw [fsum_swap]
    exact fsum_congr _ _ _ (fun c => fsum_congr _ _ _ (fun x => by rw [bilin]))
  rw [hsame, hc] at hx
  -- 2^N 2^k + 2^N = 2^k 2^N + 2^k Z
  have : 2 ^ N * 2 ^ k = 2 ^ k * 2 ^ N := Nat.mul_comm _ _
  rw [this] at hx
  have hx' : 2 ^ N + 2 ^ k * 2 ^ N = 2 ^ k * fsum (allB N) (fun x => cond (zeroB k (syn N V x)) 1 0) + 2 ^ k * 2 ^ N := by
    rw [Nat.add_comm (2 ^ N), Nat.add_comm (2 ^ k * fsum _ _)]; exact hx
  exact (canc _ _ _ hx').symm
where
  canc : ∀ a b c : Nat, b + a = c + a → b = c
    | 0, _, _, h => h
    | a + 1, b, c, h => canc a b c (Nat.succ.inj h)
  dot_congr2' (c a : Nat → Bool) : ∀ k, (∀ i, i < k → c i = false) → dot k c a = dot k (fun _ => false) a
    | 0, _ => rfl
    | k + 1, h => by
      show xor (dot k c a) (c k && a k) = xor (dot k (fun _ => false) a) (false && a k)
      rw [dot_congr2' c a k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
  dot_zero_c (a : Nat → Bool) : ∀ k, dot k (fun _ => false) a = false
    | 0 => rfl
    | k + 1 => by
      show xor (dot k (fun _ => false) a) (false && a k) = false
      rw [dot_zero_c a k]; rfl


end LibAccF2Perp

#print axioms LibAccF2Perp.perp_count
#print axioms LibAccF2Perp.bilin
#print axioms LibAccF2Perp.zeros_one
#print axioms LibAccF2Perp.two_ecnt
#print axioms LibAccF2Perp.fsum_swap
#print axioms LibAccF2Perp.fsum_mul_l
#print axioms LibAccF2Perp.dot_xor
#print axioms LibAccF2Perp.dot_and
#print axioms LibAccF2Perp.dot_zero
#print axioms LibAccF2Perp.dot_congr2
#print axioms LibAccF2Perp.zeroB_t
#print axioms LibAccF2Perp.zeroB_f
#print axioms LibAccF2Perp.zeroB_of
#print axioms LibAccF2Perp.zeroB_upd
#print axioms LibAccF2Perp.search_t
#print axioms LibAccF2Perp.search_f

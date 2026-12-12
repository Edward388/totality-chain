/-
  ym/TimeShift — T45C-g5 step b1: the time translation of the periodic box as a list of link exchanges.  Links are
  numbered c · S + r with c the time slice (T slices) and r < S the position inside the slice.  Exchanging slice k
  with slice k + 1 is the list slR k S S of the S link pairs (k·S + m, (k+1)·S + m); doing this for k = T − 2, …, 1, 0
  (the list cyc S (T − 1)) moves slice c to slice c + 1 for c < T − 1 and slice T − 1 to slice 0.  So the time
  translation is a product of link exchanges, and it preserves the product Haar integral (SwapTheta.integN_swapL).
    slR_ge, slR_lt       one slice exchange on the decomposition c · S + r
    rho, rho_all         the slice permutation τ_{0,1} ∘ … ∘ τ_{n−1,n}: c ↦ c + 1 (c < n), n ↦ 0, c ↦ c (c > n)
    cyc, cyc_val         tauL (cyc S n) (c · S + r) = rho n c · S + r
    cyc_ok               every pair a < b < (n + 1) · S
    integN_shift         the translation preserves the product Haar integral
  Lean 4 core only, no axioms.
-/
import ym.SwapPair
import ym.TorusIdx
import ym.SwapTheta

namespace TimeShift

open SwapBlk SwapPair

/-- the exchange of the first m positions of slices k and k + 1 -/
def slR (k S : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => (k * S + m, (k + 1) * S + m) :: slR k S m

theorem ne_dec (S : Nat) {r r' : Nat} (hr : r < S) (hr' : r' < S) (hne : r ≠ r') (x y : Nat) :
    x * S + r ≠ y * S + r' := fun e => hne (TorusIdx.radix_inj S hr hr' x y e).2

theorem ne_dec' (S : Nat) {r : Nat} (hr : r < S) {x y : Nat} (hne : x ≠ y) : x * S + r ≠ y * S + r :=
  fun e => hne (TorusIdx.radix_inj S hr hr x y e).1

theorem lt_succ_ne' : ∀ k : Nat, k ≠ k + 1
  | 0 => fun e => Nat.noConfusion e
  | k + 1 => fun e => lt_succ_ne' k (Nat.succ.inj e)

theorem slR_ge (k S c r : Nat) (hr : r < S) : ∀ m, m ≤ r → tauL (slR k S m) (c * S + r) = c * S + r
  | 0, _ => rfl
  | m + 1, hm => by
    show tau (k * S + m) ((k + 1) * S + m) (tauL (slR k S m) (c * S + r)) = _
    have hmr : m < r := hm
    have hmS : m < S := Nat.lt_trans hmr hr
    have hne : m ≠ r := fun e => TorusIdx.not_lt_self' r (e ▸ hmr)
    rw [slR_ge k S c r hr m (Nat.le_of_lt hmr)]
    exact tau_id _ _ _ (ne_dec S hmS hr hne k c) (ne_dec S hmS hr hne (k + 1) c)

theorem slR_lt (k S c r : Nat) (hr : r < S) : ∀ m, m ≤ S → r < m →
    tauL (slR k S m) (c * S + r) = tau k (k + 1) c * S + r
  | 0, _, h => absurd h (Nat.not_lt_zero r)
  | m + 1, hmS', hm => by
    show tau (k * S + m) ((k + 1) * S + m) (tauL (slR k S m) (c * S + r)) = _
    cases Nat.lt_or_ge r m with
    | inl hrm =>
      have hmS : m < S := hmS'
      have hne : m ≠ r := fun e => TorusIdx.not_lt_self' r (e ▸ hrm)
      rw [slR_lt k S c r hr m (Nat.le_of_lt hmS) hrm]
      exact tau_id _ _ _ (ne_dec S hmS hr hne k _) (ne_dec S hmS hr hne (k + 1) _)
    | inr hrm =>
      have hmr : m = r := Nat.le_antisymm hrm (Nat.le_of_lt_succ hm)
      rw [hmr, slR_ge k S c r hr r (Nat.le_refl r)]
      have hkk : k ≠ k + 1 := lt_succ_ne' k
      cases Nat.decEq k c with
      | isTrue e => rw [← e, tau_a, tau_a]
      | isFalse e1 =>
        cases Nat.decEq (k + 1) c with
        | isTrue e => rw [← e, tau_b _ _ (ne_dec' S hr hkk), tau_b _ _ hkk]
        | isFalse e2 =>
          rw [tau_id _ _ _ (ne_dec' S hr e1) (ne_dec' S hr e2), tau_id _ _ _ e1 e2]

/-- the slice permutation τ_{0,1} ∘ τ_{1,2} ∘ … ∘ τ_{n−1,n} -/
def rho : Nat → Nat → Nat
  | 0, c => c
  | n + 1, c => rho n (tau n (n + 1) c)

theorem ne_of_lt' {x y : Nat} (h : x < y) : x ≠ y := fun e => TorusIdx.not_lt_self' y (e ▸ h)

theorem rho_all : ∀ n, (∀ c, c < n → rho n c = c + 1) ∧ rho n n = 0 ∧ (∀ c, n < c → rho n c = c)
  | 0 => ⟨fun c h => absurd h (Nat.not_lt_zero c), rfl, fun _ _ => rfl⟩
  | n + 1 => by
    obtain ⟨ilt, ieq, igt⟩ := rho_all n
    refine ⟨fun c hc => ?_, ?_, fun c hc => ?_⟩
    · show rho n (tau n (n + 1) c) = c + 1
      cases Nat.lt_or_ge c n with
      | inl h =>
        rw [tau_id _ _ _ (Nat.ne_of_gt h) (Nat.ne_of_gt (Nat.lt_trans h (Nat.lt_succ_self n)))]
        exact ilt c h
      | inr h =>
        have e : c = n := Nat.le_antisymm (Nat.le_of_lt_succ hc) h
        rw [e, tau_a]; exact igt (n + 1) (Nat.lt_succ_self n)
    · show rho n (tau n (n + 1) (n + 1)) = 0
      rw [tau_b _ _ (lt_succ_ne' n)]; exact ieq
    · show rho n (tau n (n + 1) c) = c
      have h1 : n < c := Nat.lt_trans (Nat.lt_succ_self n) hc
      rw [tau_id _ _ _ (ne_of_lt' h1) (ne_of_lt' hc)]
      exact igt c h1

/-- slices 0 … n exchanged in the order n − 1, …, 1, 0 -/
def cyc (S : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => cyc S n ++ slR n S S

/-- **the time translation on the link decomposition** -/
theorem cyc_val (S c r : Nat) (hr : r < S) : ∀ n, tauL (cyc S n) (c * S + r) = rho n c * S + r
  | 0 => rfl
  | n + 1 => by
    show tauL (cyc S n ++ slR n S S) (c * S + r) = rho n (tau n (n + 1) c) * S + r
    rw [tauL_app, slR_lt n S c r hr S (Nat.le_refl S) hr, cyc_val S (tau n (n + 1) c) r hr n]

theorem mul_lt_mul_r {x y : Nat} (S : Nat) (h : x < y) (m : Nat) (hm : m < S) : x * S + m < y * S := by
  have a : x * S + m < x * S + S := Nat.add_lt_add_left hm _
  rw [← TorusIdx.succ_mul'] at a
  exact Nat.lt_of_lt_of_le a (Nat.mul_le_mul_right S h)

theorem slR_ok (k S n : Nat) (hk : k + 1 < n + 1) : ∀ m, m ≤ S → ∀ p, p ∈ slR k S m →
    p.1 < p.2 ∧ p.2 < (n + 1) * S
  | 0, _, _, h => nomatch h
  | m + 1, hm, p, h => by
    cases h with
    | head =>
      have hmS : m < S := hm
      refine ⟨?_, mul_lt_mul_r S hk m hmS⟩
      show k * S + m < (k + 1) * S + m
      rw [TorusIdx.succ_mul', Nat.add_assoc (k * S) S m, Nat.add_comm S m, ← Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.lt_of_le_of_lt (Nat.zero_le m) hmS) _)
    | tail _ h' => exact slR_ok k S n hk m (Nat.le_of_lt hm) p h'

theorem mem_app_or {A : Type} (x : A) : ∀ l m : List A, x ∈ l ++ m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | a :: l, m, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or x l m h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

/-- **every exchange of the translation is a pair a < b of box links** -/
theorem cyc_ok (S N : Nat) : ∀ n, n ≤ N → ∀ p, p ∈ cyc S n → p.1 < p.2 ∧ p.2 < (N + 1) * S
  | 0, _, _, h => nomatch h
  | n + 1, hn, p, h => by
    cases mem_app_or p _ _ h with
    | inl h1 => exact cyc_ok S N n (Nat.le_of_lt hn) p h1
    | inr h2 => exact slR_ok n S N (Nat.succ_lt_succ hn) S (Nat.le_refl S) p h2

section
open LibRat LibRing Open.YangMills Open.YangMillsC HaarGenP
variable (G : GG) (h : MP → Q)

/-- **the time translation preserves the product Haar integral of the box** -/
theorem integN_shift (S Nn : Nat) (F : MP) :
    integN G h ((Nn + 1) * S) (SwapTheta.swapL (2 * G.N * G.N) (cyc S Nn) F) = integN G h ((Nn + 1) * S) F :=
  SwapTheta.integN_swapL G h _ (cyc S Nn) (cyc_ok S Nn Nn (Nat.le_refl Nn)) F

end

end TimeShift

#print axioms TimeShift.slR_ge
#print axioms TimeShift.slR_lt
#print axioms TimeShift.rho_all
#print axioms TimeShift.cyc_val
#print axioms TimeShift.slR_ok
#print axioms TimeShift.cyc_ok
#print axioms TimeShift.integN_shift

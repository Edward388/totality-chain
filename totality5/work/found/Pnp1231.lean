/-
  T330 piece 1231. found/Pnp1231 -- arithmetic of the halving blocks (route (a)-2, step (vii), PNP_MAP
  note 91 progress 24, step S9 tools: hf (x + x) = x and 2 hf n <= n (hf_dbl, hf_two); a number at
  most 2^(g+e) halved e times is at most 2^g (sh_le); 2^e times the block number sh e N is at most N
  (sh_mul); powers grow in the base (pw_base); every N >= 1 lies between 2^(t-1) and 2^t for some t
  (bits); 2^a <= 2^b forces a <= b (pw_le_inv)).

  hf_dbl, hf_two, e_ge, e_pw2, sh_le, e_m2, sh_mul, pw_base, bits, pw_lt, pw_le_inv.
    * sh_le, sh_mul, pw_base, bits, pw_le_inv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1230
import found.Pnp1129
import lib.Semi

namespace Found.Pnp1231

open Found.Pnp1179 (pw pw_add pw_pos pw_mono)
open Found.Pnp1230 (hf sh hf_mono hf_inv)

theorem hf_dbl : forall x, hf (x + x) = x
  | 0 => rfl
  | x + 1 => by
    have e : x + 1 + (x + 1) = (x + x) + 2 := by lib_nat
    rw [e]
    show hf (x + x) + 1 = x + 1
    rw [hf_dbl x]

theorem hf_two (n : Nat) : hf n + hf n <= n := by
  cases hf_inv n with
  | inl h => exact Nat.le_of_eq h.symm
  | inr h => exact Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq h.symm)

theorem e_ge (g e : Nat) : g + 1 + e = g + e + 1 := by lib_nat

theorem e_pw2 (p : Nat) : 2 * p = p + p := by lib_nat

/-- A number at most 2^(g+e) halved e times is at most 2^g. -/
theorem sh_le : forall e g N, N <= pw 2 (g + e) -> Found.Pnp1230.sh e N <= pw 2 g
  | 0, _, _, h => h
  | e + 1, g, N, h => by
    show hf (sh e N) <= pw 2 g
    have h' : N <= pw 2 (g + 1 + e) := by rw [e_ge]; exact h
    have k := sh_le e (g + 1) N h'
    have k2 := hf_mono _ _ k
    have e2 : pw 2 (g + 1) = pw 2 g + pw 2 g := e_pw2 (pw 2 g)
    rw [e2, hf_dbl] at k2
    exact k2

theorem e_m2 (P x : Nat) : 2 * P * x = P * (x + x) := by lib_nat

/-- 2^e times the block number of N is at most N. -/
theorem sh_mul : forall e N, pw 2 e * sh e N <= N
  | 0, N => by show 1 * N <= N; rw [Nat.one_mul]; exact Nat.le_refl N
  | e + 1, N => by
    show 2 * pw 2 e * hf (sh e N) <= N
    rw [e_m2]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (hf_two _)) (sh_mul e N)

/-- Powers grow in the base. -/
theorem pw_base (a b : Nat) (h : a <= b) : forall n, pw a n <= pw b n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul h (pw_base a b h n)

/-- Every N >= 1 lies between 2^(t-1) and 2^t. -/
theorem bits : forall N, 1 <= N -> Exists fun t => N <= pw 2 t /\ pw 2 t <= N + N
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => ⟨0, Nat.le_refl 1, Nat.le_succ 1⟩
  | N + 2, _ => by
    obtain ⟨t, h1, h2⟩ := bits (N + 1) (Nat.succ_le_succ (Nat.zero_le N))
    cases Nat.lt_or_ge (pw 2 t) (N + 2) with
    | inl l =>
      refine ⟨t + 1, ?_, ?_⟩
      · show N + 2 <= 2 * pw 2 t
        rw [e_pw2]
        exact (Nat.add_le_add h1 (pw_pos 2 (Nat.le_succ 1) t) : N + 1 + 1 <= pw 2 t + pw 2 t)
      · show 2 * pw 2 t <= N + 2 + (N + 2)
        rw [e_pw2]
        have l' : pw 2 t <= N + 1 := Nat.le_of_lt_succ l
        exact Nat.add_le_add (Nat.le_trans l' (Nat.le_succ _)) (Nat.le_trans l' (Nat.le_succ _))
    | inr g =>
      exact ⟨t, g, Nat.le_trans h2 (Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _))⟩

theorem pw_lt (b : Nat) : b < pw 2 b := by
  induction b with
  | zero => exact Nat.le_refl 1
  | succ b ih =>
    show b + 1 < 2 * pw 2 b
    rw [e_pw2]
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih) (Nat.add_le_add_left (pw_pos 2 (Nat.le_succ 1) b) _)

/-- 2^a <= 2^b forces a <= b. -/
theorem pw_le_inv (a b : Nat) (h : pw 2 a <= pw 2 b) : a <= b := by
  cases Nat.lt_or_ge b a with
  | inr g => exact g
  | inl l =>
    obtain ⟨c, ec⟩ := Found.Pnp1129.le_ex l
    have k := pw_mono 2 (Nat.le_succ 1) (b + 1) c
    rw [<- ec] at k
    have k2 : pw 2 (b + 1) <= pw 2 b := Nat.le_trans k h
    have k3 : pw 2 (b + 1) = pw 2 b + pw 2 b := e_pw2 _
    rw [k3] at k2
    exact absurd (Nat.le_trans (Nat.add_le_add_left (pw_pos 2 (Nat.le_succ 1) b) (pw 2 b)) k2) (Nat.not_succ_le_self _)

end Found.Pnp1231
#print axioms Found.Pnp1231.hf_dbl
#print axioms Found.Pnp1231.hf_two
#print axioms Found.Pnp1231.e_ge
#print axioms Found.Pnp1231.e_pw2
#print axioms Found.Pnp1231.sh_le
#print axioms Found.Pnp1231.e_m2
#print axioms Found.Pnp1231.sh_mul
#print axioms Found.Pnp1231.pw_base
#print axioms Found.Pnp1231.bits
#print axioms Found.Pnp1231.pw_lt
#print axioms Found.Pnp1231.pw_le_inv

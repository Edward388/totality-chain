/-
  lib/SU2Walks.lean — T46 shared library: powers of the fundamental SU(2) character at level k as sums of
  characters with walk counts on the path graph {0, ..., k} (truncated ballot numbers), over any commutative ring.
    mask, W             W k 0 n = [n = 0];  W k (m+1) 0 = W k m 1,  W k (m+1) (n+1) = W k m n + W k m (n+2) if n+1 ≤ k, else 0
    ble_t, ble_f        Nat.ble n k = true for n ≤ k, false for k < n
    W_top               k < n -> W k m n = 0
    W_succ0, W_succ     the recursion below the top
    wp, shift_sum       t Σ_(n<K+1) w_n chi_n = Σ_(n<K+1) w'_n chi_n + w_K chi_(K+1) − w_(K+1) chi_K,  w'_0 = w_1, w'_(n+1) = w_n + w_(n+2)
    walk_expand         chi_(k+1)(t, 1) = 0  ->  t^m = Σ_(n ≤ k) W k m n chi_n
    W_table             level 2 (Ising): t^4 = 2 + 2 chi_2 (W 2 4 = 2, 0, 2); level 3: W 3 4 = 2, _, 3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2SMatrix

namespace LibSU2Walks
open DetChain LibRing LibSU2Char LibSU2SMatrix

def mask (k n x : Nat) : Nat := match Nat.ble n k with
  | true => x
  | false => 0

/-- walks of length m from 0 to n on the path graph {0, ..., k}. -/
def W (k : Nat) : Nat → Nat → Nat
  | 0 => fun n => match n with
    | 0 => 1
    | _ + 1 => 0
  | m + 1 => fun n => match n with
    | 0 => W k m 1
    | n + 1 => mask k (n + 1) (W k m n + W k m (n + 2))

theorem ble_t : ∀ n k : Nat, n ≤ k → Nat.ble n k = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, k + 1, h => ble_t n k (Nat.le_of_succ_le_succ h)

theorem ble_f : ∀ n k : Nat, k < n → Nat.ble n k = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, k + 1, h => ble_f n k (Nat.lt_of_succ_lt_succ h)

theorem W_top (k : Nat) : ∀ m n, k < n → W k m n = 0
  | 0, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n + 1, h => by
    show (match Nat.ble (n + 1) k with | true => W k m n + W k m (n + 2) | false => 0) = 0
    rw [ble_f (n + 1) k h]

theorem W_succ0 (k m : Nat) : W k (m + 1) 0 = W k m 1 := rfl

theorem W_succ (k m n : Nat) (h : n + 1 ≤ k) : W k (m + 1) (n + 1) = W k m n + W k m (n + 2) := by
  show (match Nat.ble (n + 1) k with | true => W k m n + W k m (n + 2) | false => 0) = _
  rw [ble_t (n + 1) k h]

section
variable {R : Type} (K : CRing R) (t : R)

def wp (w : Nat → R) : Nat → R
  | 0 => w 1
  | n + 1 => K.add (w n) (w (n + 2))

theorem chi1 : chi K t K.one 1 = t := by
  show K.add (K.mul t K.one) (K.neg (K.mul K.one K.zero)) = t; lib_ring

theorem rec1' (n : Nat) : chi K t K.one (n + 2) = K.add (K.mul t (chi K t K.one (n + 1))) (K.neg (chi K t K.one n)) := by
  rw [chi_rec]; generalize chi K t K.one (n + 1) = a; generalize chi K t K.one n = b; lib_ring

/-- **t Σ_(n<K+1) w_n chi_n = Σ_(n<K+1) w'_n chi_n + w_K chi_(K+1) − w_(K+1) chi_K.** -/
theorem shift_sum (w : Nat → R) : ∀ M,
    K.mul t (sS K (fun n => K.mul (w n) (chi K t K.one n)) (M + 1))
      = K.add (K.add (sS K (fun n => K.mul (wp K w n) (chi K t K.one n)) (M + 1)) (K.mul (w M) (chi K t K.one (M + 1))))
          (K.neg (K.mul (w (M + 1)) (chi K t K.one M)))
  | 0 => by
    show K.mul t (K.add (K.mul (w 0) (chi K t K.one 0)) K.zero)
      = K.add (K.add (K.add (K.mul (w 1) (chi K t K.one 0)) K.zero) (K.mul (w 0) (chi K t K.one 1))) (K.neg (K.mul (w 1) (chi K t K.one 0)))
    rw [chi_zero, chi1]; generalize w 0 = a; generalize w 1 = b; lib_ring
  | M + 1 => by
    have ih := shift_sum w M
    show K.mul t (K.add (K.mul (w (M + 1)) (chi K t K.one (M + 1))) (sS K (fun n => K.mul (w n) (chi K t K.one n)) (M + 1)))
      = K.add (K.add (K.add (K.mul (K.add (w M) (w (M + 2))) (chi K t K.one (M + 1))) (sS K (fun n => K.mul (wp K w n) (chi K t K.one n)) (M + 1)))
          (K.mul (w (M + 1)) (chi K t K.one (M + 1 + 1)))) (K.neg (K.mul (w (M + 1 + 1)) (chi K t K.one (M + 1))))
    have e : K.mul t (K.add (K.mul (w (M + 1)) (chi K t K.one (M + 1))) (sS K (fun n => K.mul (w n) (chi K t K.one n)) (M + 1)))
        = K.add (K.mul (w (M + 1)) (K.mul t (chi K t K.one (M + 1)))) (K.mul t (sS K (fun n => K.mul (w n) (chi K t K.one n)) (M + 1))) := by
      generalize sS K (fun n => K.mul (w n) (chi K t K.one n)) (M + 1) = S; generalize w (M + 1) = a
      generalize chi K t K.one (M + 1) = c; lib_ring
    rw [e, ih, show M + 1 + 1 = M + 2 from rfl, rec1' K t M]
    generalize sS K (fun n => K.mul (wp K w n) (chi K t K.one n)) (M + 1) = S
    generalize w M = a; generalize w (M + 1) = b; generalize w (M + 2) = c
    generalize chi K t K.one M = x; generalize chi K t K.one (M + 1) = y
    lib_ring

theorem sS_congr_lt (f g : Nat → R) : ∀ N, (∀ j, j < N → f j = g j) → sS K f N = sS K g N
  | 0, _ => rfl
  | N + 1, h => by
    show K.add (f N) (sS K f N) = K.add (g N) (sS K g N)
    rw [h N (Nat.lt_succ_self N), sS_congr_lt f g N (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem cadd (a : Nat) : ∀ b, castN K (a + b) = K.add (castN K a) (castN K b)
  | 0 => by show castN K a = K.add (castN K a) K.zero; lib_ring
  | b + 1 => by
    show K.add K.one (castN K (a + b)) = K.add (castN K a) (K.add K.one (castN K b))
    rw [cadd a b]; lib_ring

theorem wp_W (k m : Nat) : ∀ n, n < k + 1 → wp K (fun n => castN K (W k m n)) n = castN K (W k (m + 1) n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [W_succ k m n (Nat.le_of_lt_succ h), cadd]; rfl

theorem base_sum (k : Nat) : ∀ M, sS K (fun n => K.mul (castN K (W k 0 n)) (chi K t K.one n)) (M + 1) = K.one
  | 0 => by
    show K.add (K.mul (K.add K.one K.zero) (chi K t K.one 0)) K.zero = K.one
    rw [chi_zero]; lib_ring
  | M + 1 => by
    show K.add (K.mul K.zero (chi K t K.one (M + 1))) (sS K (fun n => K.mul (castN K (W k 0 n)) (chi K t K.one n)) (M + 1)) = K.one
    rw [base_sum k M]; generalize chi K t K.one (M + 1) = c; lib_ring

/-- **At level k: t^m = Σ_(n ≤ k) W k m n chi_n.** -/
theorem walk_expand (k : Nat) (hz : chi K t K.one (k + 1) = K.zero) : ∀ m,
    pw K t m = sS K (fun n => K.mul (castN K (W k m n)) (chi K t K.one n)) (k + 1)
  | 0 => (base_sum K t k k).symm
  | m + 1 => by
    show K.mul (pw K t m) t = _
    rw [walk_expand k hz m]
    have s := shift_sum K t (fun n => castN K (W k m n)) k
    rw [hz, W_top k m (k + 1) (Nat.lt_succ_self k)] at s
    have e : K.mul (sS K (fun n => K.mul (castN K (W k m n)) (chi K t K.one n)) (k + 1)) t
        = K.mul t (sS K (fun n => K.mul (castN K (W k m n)) (chi K t K.one n)) (k + 1)) := by
      generalize sS K (fun n => K.mul (castN K (W k m n)) (chi K t K.one n)) (k + 1) = S; lib_ring
    rw [e, s, sS_congr_lt K _ (fun n => K.mul (castN K (W k (m + 1) n)) (chi K t K.one n)) (k + 1)
      (fun j hj => by rw [wp_W K k m j hj])]
    generalize sS K (fun n => K.mul (castN K (W k (m + 1) n)) (chi K t K.one n)) (k + 1) = S
    generalize castN K (W k m k) = a; generalize chi K t K.one k = c
    show K.add (K.add S (K.mul a K.zero)) (K.neg (K.mul K.zero c)) = S
    lib_ring

end

/-- level 2 (Ising): walk counts of length 4 on {0, 1, 2}. -/
theorem W_table : W 2 4 0 = 2 ∧ W 2 4 1 = 0 ∧ W 2 4 2 = 2 ∧ W 2 2 0 = 1 ∧ W 2 2 2 = 1 ∧ W 3 4 0 = 2 ∧ W 3 4 2 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LibSU2Walks

#print axioms LibSU2Walks.W_top
#print axioms LibSU2Walks.W_succ
#print axioms LibSU2Walks.shift_sum
#print axioms LibSU2Walks.walk_expand
#print axioms LibSU2Walks.W_table

#print axioms LibSU2Walks.ble_t
#print axioms LibSU2Walks.ble_f
#print axioms LibSU2Walks.W_succ0
#print axioms LibSU2Walks.chi1
#print axioms LibSU2Walks.rec1'
#print axioms LibSU2Walks.sS_congr_lt
#print axioms LibSU2Walks.cadd
#print axioms LibSU2Walks.wp_W
#print axioms LibSU2Walks.base_sum

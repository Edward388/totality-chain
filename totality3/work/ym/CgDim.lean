/-
  ym/CgDim — T45, G44 (bond-moving sum rule): the Clebsch–Gordan counts satisfy the dimension identity
  Σ_{t ≤ j+s} (t+1) cg(j,s,t) = (j+1)(s+1), i.e. χ(1) is multiplicative under the character product used by bond moving.
  Lean 4 core only, no axioms.
-/
import ym.Fusion
import ym.MigdalCone

namespace CgDim

open SU2Haar Fusion

/-- weighted sum Σ_{t<N} (t+1) f t -/
def wsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => wsum f N + (N + 1) * f N

theorem wsum_zero (f : Nat → Nat) : ∀ N, (∀ t, t < N → f t = 0) → wsum f N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show wsum f N + (N + 1) * f N = 0
    rw [wsum_zero f N (fun t ht => h t (Nat.lt_trans ht (Nat.lt_succ_self N))), h N (Nat.lt_succ_self N)]
    lib_nat

theorem wsum_add (f g : Nat → Nat) : ∀ N, wsum (fun t => f t + g t) N = wsum f N + wsum g N
  | 0 => rfl
  | N + 1 => by
    show wsum (fun t => f t + g t) N + (N + 1) * (f N + g N) = (wsum f N + (N + 1) * f N) + (wsum g N + (N + 1) * g N)
    rw [wsum_add f g N]
    generalize wsum f N = A; generalize wsum g N = B; generalize f N = a; generalize g N = b
    lib_nat

/-- Σ_{t<N} (t+1) δ(u,t) = u+1 for u < N -/
theorem wsum_dl (u : Nat) : ∀ N, u < N → wsum (dl u) N = u + 1
  | 0, h => absurd h (Nat.not_lt_zero u)
  | N + 1, h => by
    show wsum (dl u) N + (N + 1) * dl u N = u + 1
    match Nat.decEq u N with
    | isTrue e =>
      rw [← e, wsum_zero (dl u) u (fun t ht => SU2Char.dl_gt u t ht), SU2Char.dl_self]
      lib_nat
    | isFalse ne =>
      have hl : u < N := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne
      rw [wsum_dl u N hl, dl_ne u N ne]
      lib_nat

/-- **dimension identity**: Σ_{t<N} (t+1) cg(j,s,t) = (j+1)(s+1) once N > j + s -/
theorem cg_dim : ∀ j s N, j + s < N → wsum (cg j s) N = (j + 1) * (s + 1)
  | 0, s, N, h => by
    show wsum (dl s) N = (0 + 1) * (s + 1)
    rw [wsum_dl s N (by rw [Nat.zero_add] at h; exact h)]; lib_nat
  | j + 1, 0, N, h => by
    show wsum (dl (j + 1)) N = (j + 1 + 1) * (0 + 1)
    rw [wsum_dl (j + 1) N (by rw [Nat.add_zero] at h; exact h)]; lib_nat
  | j + 1, s + 1, N, h => by
    show wsum (fun t => cg j s t + dl (s + j + 2) t) N = (j + 1 + 1) * (s + 1 + 1)
    have e : j + 1 + (s + 1) = s + j + 2 := by lib_nat
    rw [e] at h
    have h1 : j + s < N := Nat.lt_trans (by
      show j + s < s + j + 2
      rw [show s + j + 2 = j + s + 1 + 1 by lib_nat]
      exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) h
    rw [wsum_add, cg_dim j s N h1, wsum_dl _ N h]
    lib_nat

/-- front-recursive weighted sum Σ_{n=m}^{m+L-1} (n+1) h n -/
def wsF (h : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | m, L + 1 => (m + 1) * h m + wsF h (m + 1) L

theorem wsF_snoc (h : Nat → Nat) : ∀ L m, wsF h m (L + 1) = wsF h m L + (m + L + 1) * h (m + L)
  | 0, m => by show (m + 1) * h m + 0 = 0 + (m + 1) * h m; rw [Nat.add_zero, Nat.zero_add]
  | L + 1, m => by
    show (m + 1) * h m + wsF h (m + 1) (L + 1) = ((m + 1) * h m + wsF h (m + 1) L) + (m + (L + 1) + 1) * h (m + (L + 1))
    rw [wsF_snoc h L (m + 1), show m + 1 + L = m + (L + 1) by lib_nat]
    generalize (m + 1) * h m = A; generalize wsF h (m + 1) L = B; generalize (m + (L + 1) + 1) * h (m + (L + 1)) = C
    lib_nat

theorem wsum_wsF (h : Nat → Nat) : ∀ N, wsum h N = wsF h 0 N
  | 0 => rfl
  | N + 1 => by
    show wsum h N + (N + 1) * h N = _
    rw [wsF_snoc h N 0, wsum_wsF h N, Nat.zero_add]

section Ring
open YMChain LinkIntegral SU2Char MigdalCone
variable {R : Type} (K : DetChain.CRing R)

/-- dimension list (cN 1, …, cN N) starting at index m -/
def dimL : Nat → Nat → List R
  | _, 0 => []
  | m, L + 1 => cN K (m + 1) :: dimL (m + 1) L

theorem len_dimL : ∀ m L, (dimL K m L).length = L
  | _, 0 => rfl
  | m, L + 1 => congrArg Nat.succ (len_dimL (m + 1) L)

theorem dot_dimL (h : Nat → Nat) : ∀ L m, dot K m (dimL K m L) (fun n => cN K (h n)) = cN K (wsF h m L)
  | 0, _ => rfl
  | L + 1, m => by
    show K.add (K.mul (cN K (m + 1)) (cN K (h m))) (dot K (m + 1) (dimL K (m + 1) L) _) = cN K ((m + 1) * h m + wsF h (m + 1) L)
    rw [dot_dimL h L (m + 1), cN_add K ((m + 1) * h m), SU2CharExp.cN_mul K (m + 1)]

theorem dot_ext_lt (f g : Nat → R) : ∀ (m : Nat) (p : List R), (∀ j, m ≤ j → j < m + p.length → f j = g j) →
    dot K m p f = dot K m p g
  | _, [], _ => rfl
  | m, c :: p, h => by
    show K.add (K.mul c (f m)) (dot K (m + 1) p f) = K.add (K.mul c (g m)) (dot K (m + 1) p g)
    have hm : m < m + (c :: p).length := Nat.lt_add_of_pos_right (Nat.succ_pos _)
    rw [h m (Nat.le_refl m) hm, dot_ext_lt f g (m + 1) p (fun j hj hj2 => h j (Nat.le_of_succ_le hj)
      (by show j < m + (p.length + 1); rw [show m + (p.length + 1) = m + 1 + p.length by lib_nat]; exact hj2))]

/-- **sum rule for the bond-moving product**: Σ_{n<N} (n+1) c_n(A·B) = (Σ (j+1) A_j)(Σ (k+1) B_k) once N ≥ |A| + |B| -/
theorem cgc_dim (a b : List R) (N : Nat) (hN : a.length + b.length ≤ N) :
    dot K 0 (dimL K 0 N) (cgc K a b) =
      K.mul (dot K 0 a (fun j => cN K (j + 1))) (dot K 0 b (fun k => cN K (k + 1))) := by
  show dot K 0 (dimL K 0 N) (fun n => dot K 0 a (fun j => dot K 0 b (fun k => cN K (cg j k n)))) = _
  rw [dot_swap K (fun n j => dot K 0 b (fun k => cN K (cg j k n)))]
  have inner : ∀ j, j < 0 + a.length →
      dot K 0 (dimL K 0 N) (fun n => dot K 0 b (fun k => cN K (cg j k n)))
        = K.mul (cN K (j + 1)) (dot K 0 b (fun k => cN K (k + 1))) := by
    intro j hj
    rw [dot_swap K (fun n k => cN K (cg j k n)), ← dot_fsmul]
    apply dot_ext_lt K _ _ 0 b
    intro k _ hk
    rw [Nat.zero_add] at hj hk
    have hjk : j + k < N := Nat.lt_of_lt_of_le (Nat.add_lt_add hj hk) hN
    show dot K 0 (dimL K 0 N) (fun n => cN K (cg j k n)) = _
    rw [dot_dimL, ← wsum_wsF, cg_dim j k N hjk, SU2CharExp.cN_mul]
  rw [dot_ext_lt K _ _ 0 a (fun j _ hj => inner j hj)]
  rw [dot_ext K (fun j => K.mul (cN K (j + 1)) (dot K 0 b (fun k => cN K (k + 1))))
      (fun j => K.mul (dot K 0 b (fun k => cN K (k + 1))) (cN K (j + 1))) (fun j => K.mul_comm _ _)]
  rw [dot_fsmul, K.mul_comm]
end Ring

end CgDim

#print axioms CgDim.wsum_zero
#print axioms CgDim.wsum_add
#print axioms CgDim.wsum_dl
#print axioms CgDim.cg_dim
#print axioms CgDim.wsum_wsF
#print axioms CgDim.dot_dimL
#print axioms CgDim.dot_ext_lt
#print axioms CgDim.cgc_dim

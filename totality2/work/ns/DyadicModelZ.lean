/-
  ns/DyadicModelZ.lean — T37 cycle 690 (goal G403): a concrete supercritical dyadic model over ℤ with explicit n₀.

  Lean 4 core plus ns/IntOrd. Weights w_n = 4ⁿ (H¹), coupling c_n = 2ⁿ (λ = 2), dissipation k_n = 4ⁿ (α = 1),
  ν = 3. Then q_n = (w_{n+1} − w_n) c_n = 3·4ⁿ·2ⁿ, the critical threshold is M_n = 2ⁿ (q_n M_n = ν w_n k_n), and
  M_n ≥ A for every n ≥ n₀ = A. So for integer data with 4E₀ ≤ A²:
    model_bound   E_w(a_t) ≤ E_w(a_0) + Σ_{j<t} h·B,  B = Σ_{n<N} [n < A] q_n (4E₀) A,  every N, every t.
  (Powers are LibRing.pw intR, since core Int.pow lemmas need propext.)
-/
import ns.IntOrd

namespace DyadicModelZ
open DetChain NSChain DyadicSmallGlobal LibInt LibRing IntOrd DyadicHs DyadicCN DyadicLarge DyadicLargeCN
  DyadicLargeEnergy DyadicLargeData

def P2 (n : Nat) : Int := pw intR 2 n
def P4 (n : Nat) : Int := pw intR 4 n

theorem p2_nat : ∀ n, P2 n = Int.ofNat (2 ^ n)
  | 0 => rfl
  | n + 1 => by
    show intR.mul (P2 n) 2 = Int.ofNat (2 ^ n * 2)
    rw [p2_nat n]; rfl

theorem p4_sq : ∀ n, P4 n = P2 n * P2 n
  | 0 => rfl
  | n + 1 => by
    show intR.mul (P4 n) 4 = intR.mul (P2 n) 2 * intR.mul (P2 n) 2
    rw [p4_sq n]
    show P2 n * P2 n * 4 = P2 n * 2 * (P2 n * 2)
    lib_int

theorem nn_p2 (n : Nat) : NN (P2 n) := ⟨2 ^ n, p2_nat n⟩
theorem nn_p4 (n : Nat) : NN (P4 n) := by rw [p4_sq]; exact intCone.nn_mul _ _ (nn_p2 n) (nn_p2 n)

def w : Nat → Int := P4
def c : Nat → Int := P2
def k : Nat → Int := P4
def M : Nat → Int := P2

theorem qq_eq (n : Nat) : qq intR w c n = 3 * (P4 n * P2 n) := by
  show (intR.mul (P4 n) 4 + -P4 n) * P2 n = 3 * (P4 n * P2 n)
  show (P4 n * 4 + -P4 n) * P2 n = 3 * (P4 n * P2 n)
  lib_int

theorem crit (n : Nat) : intR.mul (qq intR w c n) (M n) = intR.mul 3 (intR.mul (w n) (k n)) := by
  rw [qq_eq]
  show 3 * (P4 n * P2 n) * P2 n = 3 * (P4 n * P4 n)
  rw [p4_sq n]
  lib_int

theorem nn_qq (n : Nat) : NN (qq intR w c n) := by
  rw [qq_eq]
  exact intCone.nn_mul _ _ ⟨3, rfl⟩ (intCone.nn_mul _ _ (nn_p4 n) (nn_p2 n))

theorem one_le_two_pow : ∀ n : Nat, 1 ≤ 2 ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    show 1 ≤ 2 ^ n * 2
    have e : 2 ^ n * 2 = 2 ^ n + 2 ^ n := by lib_nat
    rw [e]; exact Nat.le_trans (one_le_two_pow n) (Nat.le_add_right _ _)

theorem le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => by
    show n + 1 ≤ 2 ^ n * 2
    have h1 : n + 1 ≤ 2 ^ n + 2 ^ n := Nat.add_le_add (le_two_pow n) (one_le_two_pow n)
    have e : 2 ^ n * 2 = 2 ^ n + 2 ^ n := by lib_nat
    rw [e]; exact h1

theorem le_dest {m p : Nat} (h : m ≤ p) : ∃ d, m + d = p := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    cases ih with
    | intro d hd => exact ⟨d + 1, by rw [← hd]; rfl⟩

theorem ofNat_le {m p : Nat} (h : m ≤ p) : Le intR intCone (Int.ofNat m) (Int.ofNat p) := by
  cases le_dest h with
  | intro d hd => exact ⟨Int.ofNat d, ⟨d, rfl⟩, by rw [← hd]; rfl⟩

/-- The critical threshold M_n = 2ⁿ is ≥ A = m for every n ≥ m. -/
theorem thresh (m n : Nat) (hn : m ≤ n) : Le intR intCone (Int.ofNat m) (M n) := by
  show Le intR intCone _ (P2 n)
  rw [p2_nat]
  exact ofNat_le (Nat.le_trans hn (le_two_pow n))

theorem model_bound (a : Nat → Nat → Int) (h : Int) (m N : Nat) (hh : NN h)
    (h0 : ∀ t, a t 0 = 0) (hz : ∀ t n, N + 1 ≤ n → a t n = 0)
    (step : ∀ t n, intR.add (a (t + 1) (n + 1)) (intR.neg (a t (n + 1)))
      = intR.mul h (intR.add (intR.neg (intR.mul 3 (intR.mul (k (n + 1)) (intR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN intR c (fun i => intR.add (a (t + 1) i) (a t i)) n)))
    (hA2 : Le intR intCone (four intR (E0 intR a N)) (intR.mul (Int.ofNat m) (Int.ofNat m))) :
    ∀ t, Le intR intCone (Ew intR w (a t) N)
      (intR.add (Ew intR w (a 0) N)
        (sumN intR (fun _ => intR.mul h (headB intR w c (four intR (E0 intR a N)) (Int.ofNat m) m N)) t)) :=
  int_large_data w c k M a h 3 (Int.ofNat m) m N hh ⟨3, rfl⟩ nn_p4 nn_p4 h0 hz step nn_qq
    (fun n _ => crit n) hA2 ⟨m, rfl⟩ (fun n hn => thresh m n hn)

end DyadicModelZ

#print axioms DyadicModelZ.p2_nat
#print axioms DyadicModelZ.p4_sq
#print axioms DyadicModelZ.nn_p2
#print axioms DyadicModelZ.nn_p4
#print axioms DyadicModelZ.qq_eq
#print axioms DyadicModelZ.crit
#print axioms DyadicModelZ.nn_qq
#print axioms DyadicModelZ.one_le_two_pow
#print axioms DyadicModelZ.le_two_pow
#print axioms DyadicModelZ.le_dest
#print axioms DyadicModelZ.ofNat_le
#print axioms DyadicModelZ.thresh
#print axioms DyadicModelZ.model_bound

/-
  ns/DyadicModelB.lean — T37 cycle 699 (goal G412): the constant of DyadicModelZ.model_bound made explicit.

  Lean 4 core plus ns/DyadicModelZ. For the model w_n = k_n = 4ⁿ, c_n = 2ⁿ, ν = 3 over ℤ, q_n = 3·8ⁿ and
    geom           7·Σ_{n<m} 8ⁿ + 1 = 8ᵐ
    head_le        B = Σ_{n<N} [n < m] q_n X ≤ 8ᵐ·X  for every N (X = 4E₀·A ≥ 0, m = A)
    model_explicit E_w(a_t) ≤ E_w(a_0) + Σ_{j<t} h·(8^A·(4E₀·A))   for integer CN data with 4E₀ ≤ A²,
  every truncation N and every time t.
-/
import ns.DyadicModelZ

namespace DyadicModelB
open DetChain NSChain DyadicSmallGlobal LibInt LibRing IntOrd DyadicHs DyadicCN DyadicLarge DyadicLargeCN
  DyadicLargeEnergy DyadicLargeData DyadicModelZ

def P8 (n : Nat) : Int := pw intR 8 n

theorem p8_eq : ∀ n, P4 n * P2 n = P8 n
  | 0 => rfl
  | n + 1 => by
    show intR.mul (P4 n) 4 * intR.mul (P2 n) 2 = intR.mul (P8 n) 8
    rw [← p8_eq n]
    show P4 n * 4 * (P2 n * 2) = P4 n * P2 n * 8
    lib_int

theorem nn_p8 (n : Nat) : NN (P8 n) := by
  rw [← p8_eq]; exact intCone.nn_mul _ _ (nn_p4 n) (nn_p2 n)

def S (m : Nat) : Int := sumN intR P8 m

theorem geom : ∀ m, 7 * S m + 1 = P8 m
  | 0 => rfl
  | m + 1 => by
    show 7 * (S m + P8 m) + 1 = P8 m * 8
    rw [← geom m]
    lib_int

theorem nn_S (m : Nat) : NN (S m) := sumN_nn intR intCone P8 nn_p8 m

theorem three_le (m : Nat) : Le intR intCone (3 * S m) (P8 m) :=
  ⟨4 * S m + 1, intCone.nn_add _ _ (intCone.nn_mul _ _ ⟨4, rfl⟩ (nn_S m)) ⟨1, rfl⟩,
    by show 3 * S m + (4 * S m + 1) = P8 m; rw [← geom m]; lib_int⟩

theorem sumN_ext_lt (f g : Nat → Int) : ∀ N, (∀ n, n < N → f n = g n) → sumN intR f N = sumN intR g N
  | 0, _ => rfl
  | N + 1, h => by
    show intR.add (sumN intR f N) (f N) = intR.add (sumN intR g N) (g N)
    rw [sumN_ext_lt f g N (fun n hn => h n (Nat.lt_succ_of_lt hn)), h N (Nat.lt_succ_self N)]

theorem mono (f : Nat → Int) (hf : ∀ n, NN (f n)) (N : Nat) :
    ∀ j, Le intR intCone (sumN intR f N) (sumN intR f (N + j))
  | 0 => le_refl' intR intCone _
  | j + 1 => le_trans' intR intCone _ _ _ (mono f hf N j) (le_of_nn_add intR intCone _ _ (hf (N + j)))

theorem head_le (E A : Int) (hE : NN E) (hA : NN A) (m N : Nat) :
    Le intR intCone (headB intR w c E A m N) ((E * A) * P8 m) := by
  let f : Nat → Int := fun n => if n < m then intR.mul (qq intR w c n) (intR.mul E A) else intR.zero
  have hX : NN (E * A) := intCone.nn_mul _ _ hE hA
  have hf : ∀ n, NN (f n) := by
    intro n
    cases Nat.decLt n m with
    | isTrue hl =>
      show NN (if n < m then _ else _); rw [ite_eq_left hl]
      exact intCone.nn_mul _ _ (nn_qq n) hX
    | isFalse hg =>
      show NN (if n < m then _ else _); rw [ite_eq_right hg]
      exact ⟨0, rfl⟩
  -- Σ_{n<N} f ≤ Σ_{n<m} f
  have s1 : Le intR intCone (sumN intR f N) (sumN intR f m) := by
    cases Nat.decLe N m with
    | isTrue hl =>
      cases le_dest hl with
      | intro j hj => rw [← hj]; exact mono f hf N j
    | isFalse hg =>
      cases le_dest (Nat.le_of_lt (Nat.lt_of_not_le hg)) with
      | intro j hj =>
        rw [← hj, head_stable intR (fun n => intR.mul (qq intR w c n) (intR.mul E A)) m j]
        exact le_refl' intR intCone _
  -- Σ_{n<m} f = (3·(E·A))·S m
  have s2 : sumN intR f m = intR.mul (3 * (E * A)) (S m) := by
    rw [sumN_ext_lt f (fun n => intR.mul (3 * (E * A)) (P8 n)) m (fun n hn => by
      show (if n < m then _ else _) = _
      rw [ite_eq_left hn, qq_eq, ← p8_eq]
      show 3 * (P4 n * P2 n) * (E * A) = 3 * (E * A) * (P4 n * P2 n)
      lib_int)]
    exact sumN_mul_left intR (3 * (E * A)) P8 m
  have s3 : Le intR intCone (intR.mul (3 * (E * A)) (S m)) ((E * A) * P8 m) := by
    have := le_mul_nn intR intCone (E * A) _ _ hX (three_le m)
    rw [show intR.mul (3 * (E * A)) (S m) = intR.mul (E * A) (3 * S m) by
      show 3 * (E * A) * S m = E * A * (3 * S m); lib_int]
    exact this
  rw [s2] at s1
  exact le_trans' intR intCone _ _ _ s1 s3

theorem model_explicit (a : Nat → Nat → Int) (h : Int) (m N : Nat) (hh : NN h)
    (h0 : ∀ t, a t 0 = 0) (hz : ∀ t n, N + 1 ≤ n → a t n = 0)
    (step : ∀ t n, intR.add (a (t + 1) (n + 1)) (intR.neg (a t (n + 1)))
      = intR.mul h (intR.add (intR.neg (intR.mul 3 (intR.mul (k (n + 1)) (intR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN intR c (fun i => intR.add (a (t + 1) i) (a t i)) n)))
    (hA2 : Le intR intCone (four intR (E0 intR a N)) (intR.mul (Int.ofNat m) (Int.ofNat m))) :
    ∀ t, Le intR intCone (Ew intR w (a t) N)
      (intR.add (Ew intR w (a 0) N)
        (sumN intR (fun _ => intR.mul h ((four intR (E0 intR a N) * Int.ofNat m) * P8 m)) t)) := by
  intro t
  have hE : NN (four intR (E0 intR a N)) := by
    have e0 : NN (E0 intR a N) := sq_sum_nonneg intR intCone (fun n => a 0 (n + 1)) N
    exact intCone.nn_add _ _ (intCone.nn_add _ _ e0 e0) (intCone.nn_add _ _ e0 e0)
  have hb := model_bound a h m N hh h0 hz step hA2 t
  have hs := sum_le intR intCone _ _ (fun _ => le_mul_nn intR intCone h _ _ hh
    (head_le (four intR (E0 intR a N)) (Int.ofNat m) hE ⟨m, rfl⟩ m N)) t
  exact le_trans' intR intCone _ _ _ hb (le_add' intR intCone _ _ _ _ (le_refl' intR intCone _) hs)

end DyadicModelB

#print axioms DyadicModelB.p8_eq
#print axioms DyadicModelB.nn_p8
#print axioms DyadicModelB.geom
#print axioms DyadicModelB.nn_S
#print axioms DyadicModelB.three_le
#print axioms DyadicModelB.sumN_ext_lt
#print axioms DyadicModelB.mono
#print axioms DyadicModelB.head_le
#print axioms DyadicModelB.model_explicit

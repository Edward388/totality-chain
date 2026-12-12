/-
  NSChain.lean
  The algebra of the Navier–Stokes energy identity, in discrete models (T37, R2/R4/R5).

  Lean 4 core plus DetChain (`CRing`: a commutative ring given by its operations and
  laws, and the ring lemmas proved there). Proofs are hand-written rewriting and
  induction; no omega / simp / ring / decide / norm_num / linarith.

  Every statement holds in every commutative ring (ℤ, ℚ, ℝ, …), and for every number
  of modes N: the models are finite truncations, the theorems are uniform in N.

  Proved here:
    sumN_add, sumN_zero, sumN_neg, sumN_mul_left    sums over 0..N-1
    telescope                    Σ_{n<N} (g n − g (n+1)) = g 0 − g N
    dyadic_energy_neutral        the dyadic (Desnyansky–Novikov / Katz–Pavlović) nonlinearity
                                 Σ a_{n+1}(c_n a_n² − c_{n+1} a_{n+1} a_{n+2}) = 0 for every N, c
    lsum_*, double_antisym       Σ_i Σ_j T i j = 0 when T j i = −T i j and T i i = 0
    galerkin_neutral             every Galerkin truncation with b(u,v,w) = −b(u,w,v):
                                 Σ_i a_i Σ_j a_j Σ_k C i j k a_k = 0
    sq_diff                      a'² = a² + (a' − a)(a' + a)
    cn_energy                    Crank–Nicolson step of a viscous energy-neutral system:
                                 E' + h ν Σ k_n s_n² = E   (s = a' + a), exactly
    le_trans', dissipation_nonneg, cn_decreasing    with an order (nonnegative cone):
                                 E' ≤ E at every step
    sq_sum_nonneg, mode_le_energy                   a_m² ≤ E for every mode m < N
    cn_global                    all steps t, all modes m: a_t(m)² ≤ E(a_0)
                                 (global boundedness of every discrete viscous model,
                                 uniform in t and N: the "regularity" of the truncation)
    degiorgi_iteration           Nat: Q U_{k+1} ≤ C^k U_k², C U_0 ≤ Q, Q > 0
                                 ⇒ C^k U_k ≤ U_0 for all k (De Giorgi's iteration lemma, β = 2)
    dyadic_example               a 3-shell integer check of dyadic_energy_neutral (rfl)
-/
import DetChain

namespace NSChain
open DetChain

section Ring
variable {R : Type} (K : CRing R)

/-! ## Sums over 0..N-1 -/

def sumN (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sumN f n) (f n)

theorem sumN_add (f g : Nat → R) :
    ∀ N, sumN K (fun n => K.add (f n) (g n)) N = K.add (sumN K f N) (sumN K g N)
  | 0 => (K.zero_add K.zero).symm
  | N + 1 => by
    show K.add (sumN K (fun n => K.add (f n) (g n)) N) (K.add (f N) (g N))
      = K.add (K.add (sumN K f N) (f N)) (K.add (sumN K g N) (g N))
    rw [sumN_add f g N, add_mid4 K]

theorem sumN_zero : ∀ N, sumN K (fun _ => K.zero) N = K.zero
  | 0 => rfl
  | N + 1 => by
    show K.add (sumN K (fun _ => K.zero) N) K.zero = K.zero
    rw [sumN_zero N, K.zero_add]

theorem sumN_ext (f g : Nat → R) (h : ∀ n, f n = g n) : ∀ N, sumN K f N = sumN K g N
  | 0 => rfl
  | N + 1 => by
    show K.add (sumN K f N) (f N) = K.add (sumN K g N) (g N)
    rw [sumN_ext f g h N, h N]

theorem sumN_neg (f : Nat → R) (N : Nat) :
    sumN K (fun n => K.neg (f n)) N = K.neg (sumN K f N) := by
  apply neg_unique K
  rw [K.add_comm, ← sumN_add]
  rw [sumN_ext K _ (fun _ => K.zero) (fun n => K.add_neg (f n)) N]
  exact sumN_zero K N

theorem sumN_mul_left (c : R) (f : Nat → R) :
    ∀ N, sumN K (fun n => K.mul c (f n)) N = K.mul c (sumN K f N)
  | 0 => (mul_zero K c).symm
  | N + 1 => by
    show K.add (sumN K (fun n => K.mul c (f n)) N) (K.mul c (f N))
      = K.mul c (K.add (sumN K f N) (f N))
    rw [sumN_mul_left c f N, K.distrib]

/-- Telescoping. -/
theorem telescope (g : Nat → R) :
    ∀ N, sumN K (fun n => K.add (g n) (K.neg (g (n + 1)))) N = K.add (g 0) (K.neg (g N))
  | 0 => (K.add_neg (g 0)).symm
  | N + 1 => by
    show K.add (sumN K (fun n => K.add (g n) (K.neg (g (n + 1)))) N) (K.add (g N) (K.neg (g (N + 1))))
      = K.add (g 0) (K.neg (g (N + 1)))
    rw [telescope g N, K.add_assoc, ← K.add_assoc (K.neg (g N)), add_neg' K, K.zero_add]

/-! ## The dyadic model -/

/-- The dyadic nonlinearity of shell n+1 (shell 0 is the boundary a 0 = 0):
    c_n a_n² − c_{n+1} a_{n+1} a_{n+2}. With c_n = λ^n this is the Desnyansky–Novikov /
    Katz–Pavlović model. -/
def dyN (c a : Nat → R) (n : Nat) : R :=
  K.add (K.mul (c n) (K.mul (a n) (a n))) (K.neg (K.mul (c (n + 1)) (K.mul (a (n + 1)) (a (n + 2)))))

theorem mul_neg' (a b : R) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  rw [K.mul_comm, neg_mul_left K, K.mul_comm]

/-- Energy flux through shell n: g n = c_n a_n² a_{n+1}. -/
def flux (c a : Nat → R) (n : Nat) : R := K.mul (K.mul (c n) (K.mul (a n) (a n))) (a (n + 1))

theorem dyadic_term (c a : Nat → R) (n : Nat) :
    K.mul (a (n + 1)) (dyN K c a n) = K.add (flux K c a n) (K.neg (flux K c a (n + 1))) := by
  unfold dyN flux
  rw [K.distrib, mul_neg', K.mul_comm (a (n + 1)) (K.mul (c n) (K.mul (a n) (a n)))]
  -- a_{n+1} (c_{n+1} (a_{n+1} a_{n+2})) = c_{n+1} (a_{n+1} a_{n+1}) a_{n+2}
  have e : K.mul (a (n + 1)) (K.mul (c (n + 1)) (K.mul (a (n + 1)) (a (n + 2))))
      = K.mul (K.mul (c (n + 1)) (K.mul (a (n + 1)) (a (n + 1)))) (a (n + 1 + 1)) := by
    rw [← K.mul_assoc, K.mul_comm (a (n + 1)) (c (n + 1)), K.mul_assoc, K.mul_assoc,
      ← K.mul_assoc (a (n + 1)) (a (n + 1))]
  rw [e]

/-- The dyadic nonlinearity is energy neutral, for every N and every coefficient sequence. -/
theorem dyadic_energy_neutral (c a : Nat → R) (N : Nat) (h0 : a 0 = K.zero)
    (hN : a (N + 1) = K.zero) :
    sumN K (fun n => K.mul (a (n + 1)) (dyN K c a n)) N = K.zero := by
  rw [sumN_ext K _ _ (dyadic_term K c a) N, telescope]
  have g0 : flux K c a 0 = K.zero := by
    unfold flux
    rw [h0, mul_zero K, mul_zero K, zero_mul']
  have gN : flux K c a N = K.zero := by
    unfold flux
    rw [hN, mul_zero K]
  rw [g0, gN, K.zero_add]
  exact (neg_unique K K.zero K.zero (K.zero_add K.zero)).symm

/-! ## Galerkin truncations: an antisymmetric trilinear form -/

def lsum {I : Type} (f : I → R) : List I → R
  | [] => K.zero
  | x :: l => K.add (f x) (lsum f l)

theorem lsum_add {I : Type} (f g : I → R) :
    ∀ l : List I, lsum K (fun i => K.add (f i) (g i)) l = K.add (lsum K f l) (lsum K g l)
  | [] => (K.zero_add K.zero).symm
  | x :: l => by
    show K.add (K.add (f x) (g x)) (lsum K (fun i => K.add (f i) (g i)) l)
      = K.add (K.add (f x) (lsum K f l)) (K.add (g x) (lsum K g l))
    rw [lsum_add f g l, add_mid4 K]

theorem lsum_ext {I : Type} (f g : I → R) (h : ∀ i, f i = g i) :
    ∀ l : List I, lsum K f l = lsum K g l
  | [] => rfl
  | x :: l => by
    show K.add (f x) (lsum K f l) = K.add (g x) (lsum K g l)
    rw [h x, lsum_ext f g h l]

theorem lsum_zero {I : Type} : ∀ l : List I, lsum K (fun _ => K.zero) l = K.zero
  | [] => rfl
  | _ :: l => by
    show K.add K.zero (lsum K (fun _ => K.zero) l) = K.zero
    rw [lsum_zero l, K.zero_add]

theorem lsum_neg {I : Type} (f : I → R) (l : List I) :
    lsum K (fun i => K.neg (f i)) l = K.neg (lsum K f l) := by
  apply neg_unique K
  rw [K.add_comm, ← lsum_add]
  rw [lsum_ext K _ (fun _ => K.zero) (fun i => K.add_neg (f i)) l]
  exact lsum_zero K l

theorem lsum_mul_left {I : Type} (c : R) (f : I → R) :
    ∀ l : List I, lsum K (fun i => K.mul c (f i)) l = K.mul c (lsum K f l)
  | [] => (mul_zero K c).symm
  | x :: l => by
    show K.add (K.mul c (f x)) (lsum K (fun i => K.mul c (f i)) l)
      = K.mul c (K.add (f x) (lsum K f l))
    rw [lsum_mul_left c f l, K.distrib]

/-- Σ_{i∈l} Σ_{j∈l} T i j = 0 when T is antisymmetric with zero diagonal. -/
theorem double_antisym {I : Type} (T : I → I → R) (hanti : ∀ i j, T j i = K.neg (T i j))
    (hdiag : ∀ i, T i i = K.zero) :
    ∀ l : List I, lsum K (fun i => lsum K (fun j => T i j) l) l = K.zero := by
  -- the general statement with the row list growing in front
  have row : ∀ (x : I) (l : List I),
      lsum K (fun i => lsum K (fun j => T i j) (x :: l)) l
        = K.add (K.neg (lsum K (fun j => T x j) l)) (lsum K (fun i => lsum K (fun j => T i j) l) l) := by
    intro x l
    have e : ∀ i, lsum K (fun j => T i j) (x :: l) = K.add (T i x) (lsum K (fun j => T i j) l) :=
      fun _ => rfl
    rw [lsum_ext K _ _ e l, lsum_add]
    rw [lsum_ext K (fun i => T i x) (fun i => K.neg (T x i)) (fun i => hanti x i) l, lsum_neg]
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    show K.add (lsum K (fun j => T x j) (x :: l)) (lsum K (fun i => lsum K (fun j => T i j) (x :: l)) l)
      = K.zero
    rw [row x l, ih]
    show K.add (K.add (T x x) (lsum K (fun j => T x j) l))
      (K.add (K.neg (lsum K (fun j => T x j) l)) K.zero) = K.zero
    rw [hdiag x, K.zero_add, add_zero', K.add_neg]

/-- Galerkin energy neutrality: if the interaction coefficients satisfy
    C j i k = −C i j k (the identity b(u,v,w) = −b(u,w,v) of div-free fields,
    written in a basis) and C i i k = 0, then Σ_i a_i N_i(a) = 0 with
    N_i(a) = Σ_j a_j Σ_k C i j k a_k. Every finite mode set, every ring. -/
theorem galerkin_neutral {I : Type} (C : I → I → I → R) (a : I → R)
    (hanti : ∀ i j k, C j i k = K.neg (C i j k)) (hdiag : ∀ i k, C i i k = K.zero) (l : List I) :
    lsum K (fun i => K.mul (a i) (lsum K (fun j => K.mul (a j)
      (lsum K (fun k => K.mul (C i j k) (a k)) l)) l)) l = K.zero := by
  let D : I → I → R := fun i j => lsum K (fun k => K.mul (C i j k) (a k)) l
  let T : I → I → R := fun i j => K.mul (a i) (K.mul (a j) (D i j))
  have hD : ∀ i j, D j i = K.neg (D i j) := by
    intro i j
    show lsum K (fun k => K.mul (C j i k) (a k)) l = K.neg (lsum K (fun k => K.mul (C i j k) (a k)) l)
    rw [← lsum_neg]
    apply lsum_ext
    intro k
    rw [hanti i j k, neg_mul_left K]
  have hT : ∀ i j, T j i = K.neg (T i j) := by
    intro i j
    show K.mul (a j) (K.mul (a i) (D j i)) = K.neg (K.mul (a i) (K.mul (a j) (D i j)))
    rw [hD i j, mul_neg', mul_neg', ← K.mul_assoc, K.mul_comm (a j) (a i), K.mul_assoc]
  have hT0 : ∀ i, T i i = K.zero := by
    intro i
    show K.mul (a i) (K.mul (a i) (lsum K (fun k => K.mul (C i i k) (a k)) l)) = K.zero
    rw [lsum_ext K _ (fun _ => K.zero) (fun k => by rw [hdiag i k, zero_mul']) l, lsum_zero,
      mul_zero K, mul_zero K]
  have e : ∀ i, K.mul (a i) (lsum K (fun j => K.mul (a j) (D i j)) l)
      = lsum K (fun j => T i j) l := fun i => (lsum_mul_left K (a i) _ l).symm
  show lsum K (fun i => K.mul (a i) (lsum K (fun j => K.mul (a j) (D i j)) l)) l = K.zero
  rw [lsum_ext K _ _ e l]
  exact double_antisym K T hT hT0 l

/-! ## A Crank–Nicolson step: the exact discrete energy identity -/

theorem sq_diff (a' a : R) :
    K.mul a' a' = K.add (K.mul a a) (K.mul (K.add a' (K.neg a)) (K.add a' a)) := by
  -- (a' − a)(a' + a) = a'a' + a'a − a a' − a a
  rw [right_distrib K, K.distrib, K.distrib, neg_mul_left K, neg_mul_left K,
    K.mul_comm a' a]
  -- a a + ((a'a' + a a') + (−(a a') + −(a a)))
  rw [K.add_assoc (K.mul a' a') (K.mul a a'), ← K.add_assoc (K.mul a a') (K.neg (K.mul a a')),
    K.add_neg, K.zero_add, K.add_comm (K.mul a' a') (K.neg (K.mul a a)), ← K.add_assoc,
    K.add_neg, K.zero_add]

/-- One Crank–Nicolson step of the viscous system  a' − a = h (−ν k ⊙ s + N),
    s = a' + a, where N is energy neutral at s (Σ s_n N_n = 0; e.g. dyadic_energy_neutral
    or galerkin_neutral evaluated at s). Then E(a') + h ν Σ k_n s_n² = E(a), exactly. -/
theorem cn_energy (a a' k Nn : Nat → R) (h nu : R) (N : Nat)
    (step : ∀ n, K.add (a' n) (K.neg (a n))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (a' n) (a n))))) (Nn n)))
    (neutral : sumN K (fun n => K.mul (K.add (a' n) (a n)) (Nn n)) N = K.zero) :
    K.add (sumN K (fun n => K.mul (a' n) (a' n)) N)
      (K.mul h (K.mul nu (sumN K (fun n => K.mul (k n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n)))) N)))
      = sumN K (fun n => K.mul (a n) (a n)) N := by
  let s : Nat → R := fun n => K.add (a' n) (a n)
  let D : Nat → R := fun n => K.mul (k n) (K.mul (s n) (s n))
  have e1 : ∀ n, K.mul (a' n) (a' n)
      = K.add (K.mul (a n) (a n))
          (K.add (K.neg (K.mul h (K.mul nu (D n)))) (K.mul h (K.mul (s n) (Nn n)))) := by
    intro n
    rw [sq_diff K (a' n) (a n), step n]
    show K.add (K.mul (a n) (a n))
        (K.mul (K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (s n)))) (Nn n))) (s n)) = _
    rw [K.mul_assoc, right_distrib K, neg_mul_left K, K.distrib, mul_neg', K.mul_comm (Nn n) (s n)]
    have e : K.mul (K.mul nu (K.mul (k n) (s n))) (s n) = K.mul nu (D n) := by
      show K.mul (K.mul nu (K.mul (k n) (s n))) (s n) = K.mul nu (K.mul (k n) (K.mul (s n) (s n)))
      rw [K.mul_assoc, K.mul_assoc]
    rw [e]
  rw [sumN_ext K _ _ e1 N, sumN_add, sumN_add, sumN_neg, sumN_mul_left, sumN_mul_left,
    sumN_mul_left]
  show K.add (K.add (sumN K (fun n => K.mul (a n) (a n)) N)
      (K.add (K.neg (K.mul h (K.mul nu (sumN K D N))))
        (K.mul h (sumN K (fun n => K.mul (s n) (Nn n)) N))))
    (K.mul h (K.mul nu (sumN K D N))) = _
  have neutral' : sumN K (fun n => K.mul (s n) (Nn n)) N = K.zero := neutral
  rw [neutral', mul_zero K, add_zero', K.add_assoc, add_neg' K, add_zero']

/-! ## Order: a nonnegative cone -/

/-- The nonnegative elements of an ordered commutative ring (ℤ, ℚ, ℝ): closed under
    + and ·, containing 0 and every square. -/
structure Cone (K : CRing R) where
  nn : R → Prop
  nn_zero : nn K.zero
  nn_add : ∀ x y, nn x → nn y → nn (K.add x y)
  nn_mul : ∀ x y, nn x → nn y → nn (K.mul x y)
  nn_sq : ∀ x, nn (K.mul x x)

/-- x ≤ y : y = x + (something nonnegative). -/
def Le (P : Cone K) (x y : R) : Prop := ∃ d, P.nn d ∧ K.add x d = y

theorem le_refl' (P : Cone K) (x : R) : Le K P x x := ⟨K.zero, P.nn_zero, add_zero' K x⟩

theorem le_trans' (P : Cone K) (x y z : R) (h1 : Le K P x y) (h2 : Le K P y z) : Le K P x z := by
  cases h1 with
  | intro d1 h1 =>
    cases h2 with
    | intro d2 h2 =>
      refine ⟨K.add d1 d2, P.nn_add d1 d2 h1.1 h2.1, ?_⟩
      rw [← K.add_assoc, h1.2, h2.2]

theorem sumN_nn (P : Cone K) (f : Nat → R) (hf : ∀ n, P.nn (f n)) : ∀ N, P.nn (sumN K f N)
  | 0 => P.nn_zero
  | N + 1 => P.nn_add _ _ (sumN_nn P f hf N) (hf N)

theorem sq_sum_nonneg (P : Cone K) (a : Nat → R) (N : Nat) :
    P.nn (sumN K (fun n => K.mul (a n) (a n)) N) :=
  sumN_nn K P _ (fun n => P.nn_sq (a n)) N

theorem dissipation_nonneg (P : Cone K) (h nu : R) (k s : Nat → R) (N : Nat)
    (hh : P.nn h) (hnu : P.nn nu) (hk : ∀ n, P.nn (k n)) :
    P.nn (K.mul h (K.mul nu (sumN K (fun n => K.mul (k n) (K.mul (s n) (s n))) N))) :=
  P.nn_mul _ _ hh (P.nn_mul _ _ hnu (sumN_nn K P _ (fun n => P.nn_mul _ _ (hk n) (P.nn_sq (s n))) N))

/-- The energy does not increase in one Crank–Nicolson step (h, ν, k_n ≥ 0). -/
theorem cn_decreasing (P : Cone K) (a a' k Nn : Nat → R) (h nu : R) (N : Nat)
    (hh : P.nn h) (hnu : P.nn nu) (hk : ∀ n, P.nn (k n))
    (step : ∀ n, K.add (a' n) (K.neg (a n))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (a' n) (a n))))) (Nn n)))
    (neutral : sumN K (fun n => K.mul (K.add (a' n) (a n)) (Nn n)) N = K.zero) :
    Le K P (sumN K (fun n => K.mul (a' n) (a' n)) N) (sumN K (fun n => K.mul (a n) (a n)) N) :=
  ⟨_, dissipation_nonneg K P h nu k (fun n => K.add (a' n) (a n)) N hh hnu hk,
    cn_energy K a a' k Nn h nu N step neutral⟩

/-- Each mode is bounded by the energy: a_m² ≤ Σ_{n<N} a_n² for m < N. -/
theorem mode_le_energy (P : Cone K) (a : Nat → R) :
    ∀ N m, m < N → Le K P (K.mul (a m) (a m)) (sumN K (fun n => K.mul (a n) (a n)) N)
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | N + 1, m, hm => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with
    | inl hlt =>
      cases mode_le_energy P a N m hlt with
      | intro d hd =>
        refine ⟨K.add d (K.mul (a N) (a N)), P.nn_add _ _ hd.1 (P.nn_sq (a N)), ?_⟩
        show K.add (K.mul (a m) (a m)) (K.add d (K.mul (a N) (a N)))
          = K.add (sumN K (fun n => K.mul (a n) (a n)) N) (K.mul (a N) (a N))
        rw [← K.add_assoc, hd.2]
    | inr heq =>
      refine ⟨sumN K (fun n => K.mul (a n) (a n)) N, sq_sum_nonneg K P a N, ?_⟩
      rw [heq]
      exact K.add_comm _ _

/-- Global boundedness of a discrete viscous energy-neutral model: if every time step is a
    Crank–Nicolson step as in `cn_energy` (with h, ν, k_n ≥ 0), then for every time t and
    every mode m < N, a_t(m)² ≤ E(a_0). Uniform in t and in the truncation N. -/
theorem cn_global (P : Cone K) (a : Nat → Nat → R) (k : Nat → R) (Nn : Nat → Nat → R)
    (h nu : R) (N : Nat) (hh : P.nn h) (hnu : P.nn nu) (hk : ∀ n, P.nn (k n))
    (step : ∀ t n, K.add (a (t + 1) n) (K.neg (a t n))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (a (t + 1) n) (a t n))))) (Nn t n)))
    (neutral : ∀ t, sumN K (fun n => K.mul (K.add (a (t + 1) n) (a t n)) (Nn t n)) N = K.zero) :
    (∀ t, Le K P (sumN K (fun n => K.mul (a t n) (a t n)) N) (sumN K (fun n => K.mul (a 0 n) (a 0 n)) N)) ∧
    (∀ t m, m < N → Le K P (K.mul (a t m) (a t m)) (sumN K (fun n => K.mul (a 0 n) (a 0 n)) N)) := by
  have hE : ∀ t, Le K P (sumN K (fun n => K.mul (a t n) (a t n)) N)
      (sumN K (fun n => K.mul (a 0 n) (a 0 n)) N) := by
    intro t
    induction t with
    | zero => exact le_refl' K P _
    | succ t ih =>
      exact le_trans' K P _ _ _
        (cn_decreasing K P (a t) (a (t + 1)) k (Nn t) h nu N hh hnu hk (step t) (neutral t)) ih
  exact ⟨hE, fun t m hm => le_trans' K P _ _ _ (mode_le_energy K P (a t) N m hm) (hE t)⟩

end Ring

/-! ## De Giorgi's iteration lemma (β = 2), in ℕ -/

/-- If Q·U_{k+1} ≤ C^k·U_k² for all k, C·U_0 ≤ Q and Q > 0, then C^k·U_k ≤ U_0 for all k:
    the level-set energies decay geometrically (U_k ≤ U_0 / C^k), so U_k → 0 when C ≥ 2.
    This is the step that turns ε-smallness into boundedness in De Giorgi's method;
    for Navier–Stokes the exponent is β = 5/3 (Vasseur 2007) instead of 2. -/
theorem degiorgi_iteration (U : Nat → Nat) (C Q : Nat) (hQ : 0 < Q)
    (hrec : ∀ k, Q * U (k + 1) ≤ C ^ k * (U k * U k)) (h0 : C * U 0 ≤ Q) :
    ∀ k, C ^ k * U k ≤ U 0
  | 0 => by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _
  | k + 1 => by
    have ih := degiorgi_iteration U C Q hQ hrec h0 k
    apply Nat.le_of_mul_le_mul_left _ hQ
    -- Q (C^{k+1} U_{k+1}) = C^{k+1} (Q U_{k+1}) ≤ C^{k+1} C^k U_k² = C (C^k U_k)(C^k U_k) ≤ C U0 U0 ≤ Q U0
    have e1 : Q * (C ^ (k + 1) * U (k + 1)) = C ^ (k + 1) * (Q * U (k + 1)) := by
      rw [← FTAChain.nmul_assoc, FTAChain.nmul_comm Q (C ^ (k + 1)), FTAChain.nmul_assoc]
    have e2 : C ^ (k + 1) * (C ^ k * (U k * U k)) = C * (C ^ k * U k) * (C ^ k * U k) := by
      have e3 : C ^ k * (C ^ k * (U k * U k)) = C ^ k * U k * (C ^ k * U k) := by
        rw [FTAChain.nmul_assoc (C ^ k) (U k), FTAChain.nmul_comm (U k) (C ^ k * U k),
          FTAChain.nmul_assoc (C ^ k) (U k) (U k)]
      rw [Nat.pow_succ', FTAChain.nmul_assoc, e3, ← FTAChain.nmul_assoc]
    rw [e1]
    apply Nat.le_trans (Nat.mul_le_mul_left (C ^ (k + 1)) (hrec k))
    rw [e2]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left C ih) ih)
    exact Nat.mul_le_mul_right (U 0) h0

/-! ## A finite check over ℤ-like integers: three shells, c_n = 2^n -/

def dyadicInt (c a : Nat → Int) (N : Nat) : Int :=
  (List.range N).foldl (fun acc n => acc + a (n + 1) * (c n * (a n * a n) - c (n + 1) * (a (n + 1) * a (n + 2)))) 0

def shells : Nat → Int
  | 1 => 3
  | 2 => -5
  | 3 => 7
  | _ => 0

theorem dyadic_example : dyadicInt (fun n => 2 ^ n) shells 3 = 0 := rfl

end NSChain

#print axioms NSChain.sumN_add
#print axioms NSChain.sumN_zero
#print axioms NSChain.sumN_ext
#print axioms NSChain.sumN_neg
#print axioms NSChain.sumN_mul_left
#print axioms NSChain.telescope
#print axioms NSChain.mul_neg'
#print axioms NSChain.dyadic_term
#print axioms NSChain.dyadic_energy_neutral
#print axioms NSChain.lsum_add
#print axioms NSChain.lsum_ext
#print axioms NSChain.lsum_zero
#print axioms NSChain.lsum_neg
#print axioms NSChain.lsum_mul_left
#print axioms NSChain.double_antisym
#print axioms NSChain.galerkin_neutral
#print axioms NSChain.sq_diff
#print axioms NSChain.cn_energy
#print axioms NSChain.le_refl'
#print axioms NSChain.le_trans'
#print axioms NSChain.sumN_nn
#print axioms NSChain.sq_sum_nonneg
#print axioms NSChain.dissipation_nonneg
#print axioms NSChain.cn_decreasing
#print axioms NSChain.mode_le_energy
#print axioms NSChain.cn_global
#print axioms NSChain.degiorgi_iteration
#print axioms NSChain.dyadic_example

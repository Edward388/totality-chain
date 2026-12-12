/-
  ns/CNUnique.lean — T37 cycle 773 (goal G484): uniqueness of a Crank–Nicolson Galerkin step for small h, over any
  ordered ring without zero divisors (ℚ included), when the nonlinearity is one-sided Lipschitz on the pair:
  if a', b' both solve the step from a (with nonlinear terms Na, Nb), d = a' − b', and
    Σ_{n<N} d_n (Na_n − Nb_n) ≤ L·Σ d_n²,   h·L ≤ 1 − c  (c ≥ 0, c ≠ 0),   h, ν, k_n ≥ 0,
  then a'_n = b'_n for every n < N.

  Lean 4 core plus ns/GoodModesQ (mul_ne), ns/DyadicModelMode (term_le), ns/RatModelU (le_mul_rg),
  ns/DyadicLarge (le_add', le_mul_nn), lib/RingTac (lib_ring).
    diff_step    d_n = h(−ν k_n d_n + (Na_n − Nb_n))
    sq_zero'     x·x = 0 ⇒ x = 0
    cn_unique    the statement
-/
import ns.GoodModesQ
import ns.DyadicModelMode

namespace CNUnique
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge GoodModesQ RatModelU DyadicModelMode

section Gen
variable {R : Type} (K : CRing R)

theorem diff_step (a a' b' k Na Nb h nu : R)
    (s1 : K.add a' (K.neg a) = K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add a' a)))) Na))
    (s2 : K.add b' (K.neg a) = K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add b' a)))) Nb)) :
    K.add a' (K.neg b') = K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add a' (K.neg b'))))) (K.add Na (K.neg Nb))) := by
  have z1 : K.add (K.add a' (K.neg a)) (K.neg (K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add a' a)))) Na))) = K.zero := by
    rw [s1]; lib_ring
  have z2 : K.add (K.add b' (K.neg a)) (K.neg (K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add b' a)))) Nb))) = K.zero := by
    rw [s2]; lib_ring
  have t : K.add a' (K.neg b') = K.add (K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add a' (K.neg b'))))) (K.add Na (K.neg Nb))))
      (K.add (K.add (K.add a' (K.neg a)) (K.neg (K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add a' a)))) Na))))
        (K.neg (K.add (K.add b' (K.neg a)) (K.neg (K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add b' a)))) Nb)))))) := by
    lib_ring
  exact t.trans (by rw [z1, z2]; lib_ring)

variable (O : OrdR K)
include O

theorem sq_zero' (x : R) (h : K.mul x x = K.zero) : x = K.zero := by
  cases O.noZD x x h with
  | inl e => exact e
  | inr e => exact e

theorem sum_sq_zero (f : Nat → R) (N : Nat) (h : sumN K (fun n => K.mul (f n) (f n)) N = K.zero) :
    ∀ n, n < N → f n = K.zero := by
  intro n hn
  have l := term_le K O.toCone (fun n => K.mul (f n) (f n)) (fun n => O.nn_sq _) n N hn
  rw [h] at l
  apply sq_zero' K O
  exact O.antisym _ _ l ⟨_, O.nn_sq (f n), K.zero_add _⟩

theorem cn_unique (a a' b' k Na Nb : Nat → R) (h nu L c : R) (N : Nat)
    (hh : O.nn h) (hnu : O.nn nu) (hk : ∀ n, O.nn (k n)) (hc : O.nn c) (hc0 : c ≠ K.zero)
    (s1 : ∀ n, K.add (a' n) (K.neg (a n)) = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (a' n) (a n))))) (Na n)))
    (s2 : ∀ n, K.add (b' n) (K.neg (a n)) = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (b' n) (a n))))) (Nb n)))
    (lip : Le K O.toCone (sumN K (fun n => K.mul (K.add (a' n) (K.neg (b' n))) (K.add (Na n) (K.neg (Nb n)))) N)
      (K.mul L (sumN K (fun n => K.mul (K.add (a' n) (K.neg (b' n))) (K.add (a' n) (K.neg (b' n)))) N)))
    (small : Le K O.toCone (K.mul h L) (K.add K.one (K.neg c))) :
    ∀ n, n < N → a' n = b' n := by
  let d : Nat → R := fun n => K.add (a' n) (K.neg (b' n))
  let D : Nat → R := fun n => K.add (Na n) (K.neg (Nb n))
  have ds : ∀ n, d n = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (d n)))) (D n)) := fun n =>
    diff_step K (a n) (a' n) (b' n) (k n) (Na n) (Nb n) h nu (s1 n) (s2 n)
  -- Σ d² + hν Σ k d² = h Σ d D
  have ident : ∀ M, K.add (sumN K (fun n => K.mul (d n) (d n)) M)
      (K.mul h (K.mul nu (sumN K (fun n => K.mul (k n) (K.mul (d n) (d n))) M)))
      = K.mul h (sumN K (fun n => K.mul (d n) (D n)) M) := by
    intro M
    induction M with
    | zero => show K.add K.zero (K.mul h (K.mul nu K.zero)) = K.mul h K.zero; lib_ring
    | succ M ih =>
      show K.add (K.add (sumN K (fun n => K.mul (d n) (d n)) M) (K.mul (d M) (d M)))
          (K.mul h (K.mul nu (K.add (sumN K (fun n => K.mul (k n) (K.mul (d n) (d n))) M) (K.mul (k M) (K.mul (d M) (d M))))))
        = K.mul h (K.add (sumN K (fun n => K.mul (d n) (D n)) M) (K.mul (d M) (D M)))
      have z : K.add (d M) (K.neg (K.mul h (K.add (K.neg (K.mul nu (K.mul (k M) (d M)))) (D M)))) = K.zero := by
        have := ds M
        exact (show K.add (d M) (K.neg (K.mul h (K.add (K.neg (K.mul nu (K.mul (k M) (d M)))) (D M))))
          = K.add (d M) (K.neg (d M)) from by rw [← this]).trans (by lib_ring)
      have e : K.add (K.mul (d M) (d M)) (K.mul h (K.mul nu (K.mul (k M) (K.mul (d M) (d M)))))
          = K.mul h (K.mul (d M) (D M)) := by
        have t : K.add (K.mul (d M) (d M)) (K.mul h (K.mul nu (K.mul (k M) (K.mul (d M) (d M)))))
            = K.add (K.mul h (K.mul (d M) (D M)))
              (K.mul (d M) (K.add (d M) (K.neg (K.mul h (K.add (K.neg (K.mul nu (K.mul (k M) (d M)))) (D M)))))) := by
          lib_ring
        exact t.trans (by rw [z]; lib_ring)
      have r : K.add (K.add (sumN K (fun n => K.mul (d n) (d n)) M) (K.mul (d M) (d M)))
          (K.mul h (K.mul nu (K.add (sumN K (fun n => K.mul (k n) (K.mul (d n) (d n))) M) (K.mul (k M) (K.mul (d M) (d M))))))
          = K.add (K.add (sumN K (fun n => K.mul (d n) (d n)) M)
              (K.mul h (K.mul nu (sumN K (fun n => K.mul (k n) (K.mul (d n) (d n))) M))))
            (K.add (K.mul (d M) (d M)) (K.mul h (K.mul nu (K.mul (k M) (K.mul (d M) (d M)))))) := by lib_ring
      rw [r, ih, e]
      lib_ring
  generalize hS : sumN K (fun n => K.mul (d n) (d n)) N = S
  have hSnn : O.nn S := by rw [← hS]; exact sumN_nn K O.toCone _ (fun n => O.nn_sq _) N
  have hP : O.nn (K.mul h (K.mul nu (sumN K (fun n => K.mul (k n) (K.mul (d n) (d n))) N))) :=
    O.nn_mul _ _ hh (O.nn_mul _ _ hnu (sumN_nn K O.toCone _ (fun n => O.nn_mul _ _ (hk n) (O.nn_sq _)) N))
  have id2 := ident N
  rw [hS] at id2 lip
  -- S ≤ S + P = h Σ dD ≤ h L S ≤ (1 − c) S
  have l1 : Le K O.toCone S (K.mul h (sumN K (fun n => K.mul (d n) (D n)) N)) := ⟨_, hP, id2⟩
  have l2 := le_mul_nn K O.toCone h _ _ hh lip
  have l3 : Le K O.toCone (K.mul h (K.mul L S)) (K.mul (K.add K.one (K.neg c)) S) := by
    rw [show K.mul h (K.mul L S) = K.mul (K.mul h L) S by lib_ring]
    exact le_mul_rg K O.toCone S _ _ hSnn small
  have l4 := le_trans' K O.toCone _ _ _ l1 (le_trans' K O.toCone _ _ _ l2 l3)
  -- c·S ≤ 0 and c·S ≥ 0 ⇒ c·S = 0 ⇒ S = 0
  have cS : K.mul c S = K.zero := by
    cases l4 with
    | intro e he =>
      apply O.antisym
      · exact ⟨e, he.1, by
          have : K.add (K.mul c S) e = K.add (K.add S e) (K.neg (K.mul (K.add K.one (K.neg c)) S)) := by lib_ring
          rw [this, he.2]; lib_ring⟩
      · exact ⟨_, O.nn_mul _ _ hc hSnn, K.zero_add _⟩
  have S0 : S = K.zero := by
    cases O.noZD _ _ cS with
    | inl e => exact absurd e hc0
    | inr e => exact e
  intro n hn
  have := sum_sq_zero K O d N (by rw [hS, S0]) n hn
  have : a' n = K.add (d n) (b' n) := by show a' n = K.add (K.add (a' n) (K.neg (b' n))) (b' n); lib_ring
  rw [this, show d n = K.zero from sum_sq_zero K O d N (by rw [hS, S0]) n hn]; lib_ring

end Gen

end CNUnique

#print axioms CNUnique.diff_step
#print axioms CNUnique.sq_zero'
#print axioms CNUnique.sum_sq_zero
#print axioms CNUnique.cn_unique

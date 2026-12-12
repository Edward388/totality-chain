/-
  lib/GhostInt.lean — T46 shared library: ghost components and the basic Witt-vector congruence (agent1 LGL P2d:
  integrality of Witt polynomials). In any commutative ring with p = k + 2 prime and q = p·1, the ghost components
    w_n(x) = Σ_(i≤n) q^i x_i^(p^(n−i))
  satisfy
    ghost_succ    w_(n+1)(x) = w_n(x^p) + q^(n+1) x_(n+1)            (exact)
    ghost_congr   x_i ≡ y_i (mod q) for all i ≤ n  ⇒  w_n(x) ≡ w_n(y) (mod q^(n+1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobLift

namespace LibGhostInt
open DetChain LibRing LibSum LibBinom LibZp LibFrobLift

variable {R : Type} (K : CRing R)

/-- the n-th ghost component for p = k + 2. -/
def ghost (k : Nat) (x : Nat → R) (n : Nat) : R :=
  sum (toSemi K) (fun i => K.mul (pw K (castN K (k + 2)) i) (pw K (x i) (Nat.pow (k + 2) (n - i)))) (rng (n + 1))

theorem sub_le_succ : ∀ n i : Nat, i < n + 1 → n + 1 - i = (n - i) + 1
  | _, 0, _ => rfl
  | 0, i + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero i)
  | n + 1, i + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact sub_le_succ n i (Nat.lt_of_succ_lt_succ h)

theorem add_sub_le : ∀ n i : Nat, i ≤ n → i + (n - i) = n
  | _, 0, _ => Nat.zero_add _
  | 0, i + 1, h => absurd h (Nat.not_succ_le_zero i)
  | n + 1, i + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add]
    exact congrArg Nat.succ (add_sub_le n i (Nat.le_of_succ_le_succ h))

theorem sub_self' (n : Nat) : n - n = 0 := Nat.sub_self n

theorem sum_rng_ext (f g : Nat → R) : ∀ n, (∀ i, i < n → f i = g i) → sum (toSemi K) f (rng n) = sum (toSemi K) g (rng n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum_rng_succ, sum_rng_succ, sum_rng_ext f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- **w_(n+1)(x) = w_n(x^p) + q^(n+1) x_(n+1).** -/
theorem ghost_succ (k : Nat) (x : Nat → R) (n : Nat) :
    ghost K k x (n + 1) = K.add (ghost K k (fun i => pw K (x i) (k + 2)) n) (K.mul (pw K (castN K (k + 2)) (n + 1)) (x (n + 1))) := by
  unfold ghost
  rw [sum_rng_succ (toSemi K) _ (n + 1)]
  have last : K.mul (pw K (castN K (k + 2)) (n + 1)) (pw K (x (n + 1)) (Nat.pow (k + 2) (n + 1 - (n + 1))))
      = K.mul (pw K (castN K (k + 2)) (n + 1)) (x (n + 1)) := by
    rw [sub_self' (n + 1)]
    show K.mul _ (K.mul K.one (x (n + 1))) = _; lib_ring
  rw [last]
  have body : ∀ i, i < n + 1 → K.mul (pw K (castN K (k + 2)) i) (pw K (x i) (Nat.pow (k + 2) (n + 1 - i)))
      = K.mul (pw K (castN K (k + 2)) i) (pw K (pw K (x i) (k + 2)) (Nat.pow (k + 2) (n - i))) := by
    intro i hi
    rw [sub_le_succ n i hi]
    show K.mul _ (pw K (x i) (k + 2) |> fun _ => pw K (x i) (Nat.pow (k + 2) (n - i) * (k + 2))) = _
    rw [Nat.mul_comm, LibEuler.pw_mul_r]
  rw [sum_rng_ext K _ _ (n + 1) body]
  rfl

/-- **ghost components respect congruences mod q, one power better each step.** -/
theorem ghost_congr (k : Nat) (hp : Prime1 (k + 1)) (x y : Nat → R) (n : Nat)
    (h : ∀ i, i < n + 1 → Div K (castN K (k + 2)) 1 (sub K (x i) (y i))) :
    Div K (castN K (k + 2)) (n + 1) (sub K (ghost K k x n) (ghost K k y n)) := by
  unfold ghost
  have hterm : ∀ i, i < n + 1 → Div K (castN K (k + 2)) (n + 1)
      (sub K (K.mul (pw K (castN K (k + 2)) i) (pw K (x i) (Nat.pow (k + 2) (n - i))))
             (K.mul (pw K (castN K (k + 2)) i) (pw K (y i) (Nat.pow (k + 2) (n - i))))) := by
    intro i hi
    obtain ⟨t, ht⟩ := frob_iter K k hp (x i) (y i) (h i hi) (n - i)
    refine ⟨t, ?_⟩
    have e : n + 1 = i + ((n - i) + 1) := by
      rw [← Nat.add_assoc, add_sub_le n i (Nat.le_of_lt_succ hi)]
    rw [e, LibEuler.pw_add_r]
    have : sub K (K.mul (pw K (castN K (k + 2)) i) (pw K (x i) (Nat.pow (k + 2) (n - i))))
        (K.mul (pw K (castN K (k + 2)) i) (pw K (y i) (Nat.pow (k + 2) (n - i))))
        = K.mul (pw K (castN K (k + 2)) i) (sub K (pw K (x i) (Nat.pow (k + 2) (n - i))) (pw K (y i) (Nat.pow (k + 2) (n - i)))) := by
      unfold sub; lib_ring
    rw [this, ht]; lib_ring
  have gen : ∀ m, m ≤ n + 1 → Div K (castN K (k + 2)) (n + 1)
      (sub K (sum (toSemi K) (fun i => K.mul (pw K (castN K (k + 2)) i) (pw K (x i) (Nat.pow (k + 2) (n - i)))) (rng m))
        (sum (toSemi K) (fun i => K.mul (pw K (castN K (k + 2)) i) (pw K (y i) (Nat.pow (k + 2) (n - i)))) (rng m))) := by
    intro m hm
    induction m with
    | zero => exact ⟨K.zero, by show sub K K.zero K.zero = _; unfold sub; lib_ring⟩
    | succ m ih =>
      rw [sum_rng_succ, sum_rng_succ]
      obtain ⟨s, hs⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨t, ht⟩ := hterm m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
      refine ⟨K.add s t, ?_⟩
      have : ∀ A B C D : R, sub K (K.add A B) (K.add C D) = K.add (sub K A C) (sub K B D) := by
        intro A B C D; unfold sub; lib_ring
      show sub K (K.add _ _) (K.add _ _) = _
      rw [this, hs, ht]; lib_ring
  exact gen (n + 1) (Nat.le_refl _)

end LibGhostInt

#print axioms LibGhostInt.sub_le_succ
#print axioms LibGhostInt.sub_self'
#print axioms LibGhostInt.add_sub_le
#print axioms LibGhostInt.sum_rng_ext
#print axioms LibGhostInt.ghost_succ
#print axioms LibGhostInt.ghost_congr

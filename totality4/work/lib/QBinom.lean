/-
  lib/QBinom.lean — T46 shared library (G916): Gaussian binomial coefficients and the q-binomial theorem (Rothe), any commutative ring.

    gb x m j        Gaussian binomial [m; j]_x  ([m+1; j+1] = x^{j+1}[m; j+1] + [m; j], [m; j] = 0 (j > m))
    tri j           j(j−1)/2
    P x m t         Π_{i<m} (1 + xⁱt)   (P (m+1) t = (1 + t)·P m (xt))
    rothe           P x m t = Σ_{j≤m} x^{tri j}·[m; j]_x·tʲ
  First piece of the truncated Jacobi triple product (agent3 request, REQUESTS.md): Π_{n≤N}(1 + q^{2n−1}z) = Σ_a q^{a²}[N; a]_{q²} zᵃ (x = q², t = qz).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Sum
import lib.RingTac

namespace LibQBinom
open DetChain LibRing LibSum LibSemi

variable {R : Type} (K : CRing R)

theorem pw_add' (a : R) (m : Nat) : ∀ n, pw K a (m + n) = K.mul (pw K a m) (pw K a n)
  | 0 => by show pw K a m = K.mul (pw K a m) K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K a (m + n)) a = K.mul (pw K a m) (K.mul (pw K a n) a)
    rw [pw_add' a m n]; lib_ring

theorem pw_mul' (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_mul' a b n]; lib_ring

/-- Gaussian binomial. -/
def gb (x : R) : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | m + 1, 0 => gb x m 0
  | m + 1, j + 1 => K.add (K.mul (pw K x (j + 1)) (gb x m (j + 1))) (gb x m j)

theorem gb_zero_col (x : R) : ∀ m, gb K x m 0 = K.one
  | 0 => rfl
  | m + 1 => gb_zero_col x m

theorem gb_above (x : R) : ∀ m j, m < j → gb K x m j = K.zero
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, j + 1, h => by
    have h' : m < j := Nat.lt_of_succ_lt_succ h
    show K.add (K.mul (pw K x (j + 1)) (gb K x m (j + 1))) (gb K x m j) = K.zero
    rw [gb_above x m (j + 1) (Nat.lt_succ_of_lt h'), gb_above x m j h']
    lib_ring

def tri : Nat → Nat
  | 0 => 0
  | j + 1 => tri j + j

/-- Π_{i<m}(1 + xⁱt), peeled from the front. -/
def P (x : R) : Nat → R → R
  | 0, _ => K.one
  | m + 1, t => K.mul (K.add K.one t) (P x m (K.mul x t))

/-- Splitting off the head: Σ_{j<n+1} f j = f 0 + Σ_{j<n} f (j+1). -/
theorem sum_head (f : Nat → R) : ∀ n, sum (toSemi K) f (rng (n + 1)) = K.add (f 0) (sum (toSemi K) (fun j => f (j + 1)) (rng n))
  | 0 => by show K.add (f 0) K.zero = K.add (f 0) K.zero; rfl
  | n + 1 => by
    rw [sum_rng_succ, sum_head f n, sum_rng_succ]
    show K.add (K.add (f 0) _) (f (n + 1)) = K.add (f 0) (K.add _ (f (n + 1)))
    rw [K.add_assoc]

/-- **q-binomial theorem (Rothe).** Π_{i<m}(1 + xⁱt) = Σ_{j≤m} x^{tri j}[m; j]_x tʲ. -/
theorem rothe (x : R) : ∀ m t, P K x m t
    = sum (toSemi K) (fun j => K.mul (K.mul (pw K x (tri j)) (gb K x m j)) (pw K t j)) (rng (m + 1))
  | 0, t => by
    show K.one = K.add (K.mul (K.mul K.one K.one) K.one) K.zero
    lib_ring
  | m + 1, t => by
    show K.mul (K.add K.one t) (P K x m (K.mul x t)) = _
    rw [rothe x m (K.mul x t)]
    -- F j = x^{tri j}[m;j] x^j t^j
    let F : Nat → R := fun j => K.mul (K.mul (pw K x (tri j)) (gb K x m j)) (K.mul (pw K x j) (pw K t j))
    have eF : sum (toSemi K) (fun j => K.mul (K.mul (pw K x (tri j)) (gb K x m j)) (pw K (K.mul x t) j)) (rng (m + 1))
        = sum (toSemi K) F (rng (m + 1)) :=
      sum_ext (toSemi K) _ _ (fun j => by show _ = F j; rw [pw_mul']) _
    rw [eF]
    -- (1 + t)ΣF = ΣF + Σ tF
    have e1 : K.mul (K.add K.one t) (sum (toSemi K) F (rng (m + 1)))
        = K.add (sum (toSemi K) F (rng (m + 1))) (sum (toSemi K) (fun j => K.mul t (F j)) (rng (m + 1))) := by
      have h' : sum (toSemi K) (fun j => K.mul t (F j)) (rng (m + 1)) = K.mul t (sum (toSemi K) F (rng (m + 1))) :=
        (mul_sum (toSemi K) t F _).symm
      rw [h']
      lib_ring
    rw [e1]
    -- ΣF over m+1 = Σ over m+2 (last term 0) = F 0 + Σ F (j+1)
    have hlast : F (m + 1) = K.zero := by
      show K.mul (K.mul (pw K x (tri (m + 1))) (gb K x m (m + 1))) _ = K.zero
      rw [gb_above K x m (m + 1) (Nat.lt_succ_self m)]; lib_ring
    have h2 : sum (toSemi K) F (rng (m + 1 + 1)) = K.add (sum (toSemi K) F (rng (m + 1))) (F (m + 1)) :=
      sum_rng_succ (toSemi K) F (m + 1)
    have e2 : sum (toSemi K) F (rng (m + 1)) = K.add (F 0) (sum (toSemi K) (fun j => F (j + 1)) (rng (m + 1))) := by
      calc sum (toSemi K) F (rng (m + 1)) = K.add (sum (toSemi K) F (rng (m + 1))) (F (m + 1)) := by rw [hlast]; lib_ring
        _ = sum (toSemi K) F (rng (m + 1 + 1)) := h2.symm
        _ = _ := sum_head K F (m + 1)
    rw [e2, sum_head K _ (m + 1)]
    -- goal: (F0 + ΣF(j+1)) + Σ tF = B0 + Σ B(j+1) t^{j+1}
    have hB0 : K.mul (K.mul (pw K x (tri 0)) (gb K x (m + 1) 0)) (pw K t 0) = F 0 := by
      show K.mul (K.mul K.one (gb K x m 0)) K.one = K.mul (K.mul K.one (gb K x m 0)) (K.mul K.one K.one)
      lib_ring
    have hB : ∀ j, K.mul (K.mul (pw K x (tri (j + 1))) (gb K x (m + 1) (j + 1))) (pw K t (j + 1))
        = K.add (F (j + 1)) (K.mul t (F j)) := by
      intro j
      show K.mul (K.mul (pw K x (tri j + j)) (K.add (K.mul (K.mul (pw K x j) x) (gb K x m (j + 1))) (gb K x m j)))
          (K.mul (pw K t j) t)
        = K.add (K.mul (K.mul (pw K x (tri j + j)) (gb K x m (j + 1))) (K.mul (K.mul (pw K x j) x) (K.mul (pw K t j) t)))
          (K.mul t (K.mul (K.mul (pw K x (tri j)) (gb K x m j)) (K.mul (pw K x j) (pw K t j))))
      rw [pw_add' K x (tri j) j]
      lib_ring
    rw [hB0, sum_ext (toSemi K) _ _ hB (rng (m + 1))]
    have hs := sum_add (toSemi K) (fun j => F (j + 1)) (fun j => K.mul t (F j)) (rng (m + 1))
    exact (K.add_assoc _ _ _).trans (congrArg (K.add (F 0)) hs.symm)

end LibQBinom

#print axioms LibQBinom.gb_above
#print axioms LibQBinom.sum_head
#print axioms LibQBinom.rothe

#print axioms LibQBinom.pw_add'
#print axioms LibQBinom.pw_mul'
#print axioms LibQBinom.gb_zero_col

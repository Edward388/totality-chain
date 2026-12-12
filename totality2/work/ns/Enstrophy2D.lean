/-
  ns/Enstrophy2D.lean — T37 cycle 11: why two dimensions are regular, in the Galerkin setting.

  Lean 4 core plus NSChain (CRing, Cone, sumN). Hand proofs.

  2D Navier–Stokes in Fourier variables (stream function ψ, vorticity ω_k = |k|² ψ_k) couples the
  modes in triads k + p + q = 0 with the coefficient J(p, q) = p₁q₂ − p₂q₁ times differences of
  |·|². Proved:
    J_cyclic           k + p + q = 0 ⇒ J(p,q) = J(q,k) = J(k,p)
    triad_energy       J(p,q)(|q|²−|p|²) + J(q,k)(|k|²−|q|²) + J(k,p)(|p|²−|k|²) = 0
    triad_enstrophy    |k|²J(p,q)(|q|²−|p|²) + |p|²J(q,k)(|k|²−|q|²) + |q|²J(k,p)(|p|²−|k|²) = 0
                       (detailed conservation of energy AND enstrophy, triad by triad)
    cn_weighted        Crank–Nicolson with weights w_n: E_w(a') + hν Σ w_n k_n s_n² = E_w(a) whenever
                       the nonlinearity is neutral for the weighted product (Σ w_n s_n N_n = 0)
    cn_weighted_le     with w, h, ν, k ≥ 0: E_w(a') ≤ E_w(a)
  With w_n = |k_n|² (enstrophy) and the triad identity, every 2D Galerkin truncation has enstrophy
  non-increasing at every step, uniformly in the truncation: the H¹ bound that 3D lacks (in 3D the
  vortex-stretching term makes the weighted product non-neutral; no such triad identity holds).
-/
import NSChain

namespace Enstrophy2D
open DetChain NSChain

section Ring
variable {R : Type} (K : CRing R)

structure V2 (R : Type) where
  x : R
  y : R

def J (a b : V2 R) : R := K.add (K.mul a.x b.y) (K.neg (K.mul a.y b.x))
def n2 (a : V2 R) : R := K.add (K.mul a.x a.x) (K.mul a.y a.y)
def sub (x y : R) : R := K.add x (K.neg y)

theorem neg_add2 (x y : R) : K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
  apply (neg_unique K _ _ _).symm
  rw [add_mid4 K, add_neg' K, add_neg' K, K.zero_add]

/-- k = −(p + q) componentwise. -/
def Triad (k p q : V2 R) : Prop :=
  k.x = K.neg (K.add p.x q.x) ∧ k.y = K.neg (K.add p.y q.y)

theorem J_cyclic1 (k p q : V2 R) (t : Triad K k p q) : J K q k = J K p q := by
  unfold J
  rw [t.1, t.2, mul_neg' K, mul_neg' K, K.distrib, K.distrib, neg_add2 K, neg_add2 K, neg_add2 K,
    neg_neg' K, neg_neg' K]
  -- (−q.x p.y + −q.x q.y) + (q.y p.x + q.y q.x) = p.x q.y + −(p.y q.x)
  rw [K.mul_comm q.y q.x, add_mid4 K, add_neg' K, add_zero', K.add_comm, K.mul_comm q.y p.x,
    K.mul_comm q.x p.y]

theorem J_cyclic2 (k p q : V2 R) (t : Triad K k p q) : J K k p = J K p q := by
  unfold J
  rw [t.1, t.2, K.mul_comm (K.neg (K.add p.x q.x)) p.y, K.mul_comm (K.neg (K.add p.y q.y)) p.x,
    mul_neg' K, mul_neg' K, K.distrib, K.distrib, neg_add2 K, neg_neg' K]
  rw [K.mul_comm p.y p.x, add_mid4 K, add_neg' K, K.zero_add, K.add_comm]

theorem sum3_zero (a b c : R) : K.add (K.add (sub K a b) (sub K c a)) (sub K b c) = K.zero := by
  unfold sub
  rw [K.add_assoc, K.add_comm (K.add c (K.neg a)) (K.add b (K.neg c)), K.add_assoc b,
    ← K.add_assoc (K.neg c) c, add_neg' K, K.zero_add, K.add_assoc a, ← K.add_assoc (K.neg b) b,
    add_neg' K, K.zero_add, K.add_neg]

theorem sum3_zero' (x y z : R) : K.add (K.add (sub K x y) (sub K y z)) (sub K z x) = K.zero := by
  unfold sub
  rw [K.add_assoc x, ← K.add_assoc (K.neg y) y, add_neg' K, K.zero_add, K.add_assoc x,
    ← K.add_assoc (K.neg z) z, add_neg' K, K.zero_add, K.add_neg]

theorem mul_sub (c a b : R) : K.mul c (sub K a b) = sub K (K.mul c a) (K.mul c b) := by
  unfold sub; rw [K.distrib, mul_neg' K]

theorem triad_energy (k p q : V2 R) (t : Triad K k p q) :
    K.add (K.add (K.mul (J K p q) (sub K (n2 K q) (n2 K p))) (K.mul (J K q k) (sub K (n2 K k) (n2 K q))))
      (K.mul (J K k p) (sub K (n2 K p) (n2 K k))) = K.zero := by
  rw [J_cyclic1 K k p q t, J_cyclic2 K k p q t, ← K.distrib, ← K.distrib, sum3_zero, mul_zero K]

theorem triad_enstrophy (k p q : V2 R) (t : Triad K k p q) :
    K.add (K.add (K.mul (n2 K k) (K.mul (J K p q) (sub K (n2 K q) (n2 K p))))
        (K.mul (n2 K p) (K.mul (J K q k) (sub K (n2 K k) (n2 K q)))))
      (K.mul (n2 K q) (K.mul (J K k p) (sub K (n2 K p) (n2 K k)))) = K.zero := by
  rw [J_cyclic1 K k p q t, J_cyclic2 K k p q t]
  generalize J K p q = j
  generalize n2 K k = c
  generalize n2 K p = b
  generalize n2 K q = a
  -- c(j(a−b)) + b(j(c−a)) + a(j(b−c)) = j·((ca − cb) + (bc − ba) + (ab − ac)) = 0
  rw [← K.mul_assoc c j, K.mul_comm c j, K.mul_assoc j c, ← K.mul_assoc b j, K.mul_comm b j,
    K.mul_assoc j b, ← K.mul_assoc a j, K.mul_comm a j, K.mul_assoc j a, ← K.distrib, ← K.distrib,
    mul_sub K c a b, mul_sub K b c a, mul_sub K a b c]
  rw [K.mul_comm c b, K.mul_comm b a, K.mul_comm a c, K.mul_comm c a]
  -- (ac − bc) + (bc − ab) + (ab − ac)
  rw [sum3_zero' K (K.mul a c) (K.mul b c) (K.mul a b), mul_zero K]

/-- The per-mode Crank–Nicolson identity (the step inside NSChain.cn_energy). -/
theorem per_mode (a a' k Nn h nu : R)
    (step : K.add a' (K.neg a) = K.mul h (K.add (K.neg (K.mul nu (K.mul k (K.add a' a)))) Nn)) :
    K.mul a' a' = K.add (K.mul a a)
      (K.add (K.neg (K.mul h (K.mul nu (K.mul k (K.mul (K.add a' a) (K.add a' a))))))
        (K.mul h (K.mul (K.add a' a) Nn))) := by
  rw [sq_diff K a' a, step, K.mul_assoc, right_distrib K, neg_mul_left K, K.distrib, mul_neg' K,
    K.mul_comm Nn (K.add a' a), K.mul_assoc nu, K.mul_assoc k]

/-- **Weighted Crank–Nicolson identity.** -/
theorem cn_weighted (w a a' k Nn : Nat → R) (h nu : R) (N : Nat)
    (step : ∀ n, K.add (a' n) (K.neg (a n))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (a' n) (a n))))) (Nn n)))
    (neutral : sumN K (fun n => K.mul (w n) (K.mul (K.add (a' n) (a n)) (Nn n))) N = K.zero) :
    K.add (sumN K (fun n => K.mul (w n) (K.mul (a' n) (a' n))) N)
      (K.mul h (K.mul nu (sumN K (fun n => K.mul (w n) (K.mul (k n) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n))))) N)))
      = sumN K (fun n => K.mul (w n) (K.mul (a n) (a n))) N := by
  let s : Nat → R := fun n => K.add (a' n) (a n)
  let D : Nat → R := fun n => K.mul (w n) (K.mul (k n) (K.mul (s n) (s n)))
  have e1 : ∀ n, K.mul (w n) (K.mul (a' n) (a' n))
      = K.add (K.mul (w n) (K.mul (a n) (a n)))
          (K.add (K.neg (K.mul h (K.mul nu (D n)))) (K.mul h (K.mul (w n) (K.mul (s n) (Nn n))))) := by
    intro n
    rw [per_mode K (a n) (a' n) (k n) (Nn n) h nu (step n), K.distrib, K.distrib, mul_neg' K]
    show K.add (K.mul (w n) (K.mul (a n) (a n)))
        (K.add (K.neg (K.mul (w n) (K.mul h (K.mul nu (K.mul (k n) (K.mul (s n) (s n)))))))
          (K.mul (w n) (K.mul h (K.mul (s n) (Nn n)))))
      = K.add (K.mul (w n) (K.mul (a n) (a n)))
          (K.add (K.neg (K.mul h (K.mul nu (K.mul (w n) (K.mul (k n) (K.mul (s n) (s n)))))))
            (K.mul h (K.mul (w n) (K.mul (s n) (Nn n)))))
    rw [← K.mul_assoc (w n) h, K.mul_comm (w n) h, K.mul_assoc h (w n),
      ← K.mul_assoc (w n) nu, K.mul_comm (w n) nu, K.mul_assoc nu (w n),
      ← K.mul_assoc (w n) h (K.mul (s n) (Nn n)), K.mul_comm (w n) h, K.mul_assoc h (w n)]
  rw [sumN_ext K _ _ e1 N, sumN_add, sumN_add, sumN_neg, sumN_mul_left, sumN_mul_left, sumN_mul_left]
  show K.add (K.add (sumN K (fun n => K.mul (w n) (K.mul (a n) (a n))) N)
      (K.add (K.neg (K.mul h (K.mul nu (sumN K D N))))
        (K.mul h (sumN K (fun n => K.mul (w n) (K.mul (s n) (Nn n))) N))))
    (K.mul h (K.mul nu (sumN K D N))) = _
  have neutral' : sumN K (fun n => K.mul (w n) (K.mul (s n) (Nn n))) N = K.zero := neutral
  rw [neutral', mul_zero K, add_zero', K.add_assoc, add_neg' K, add_zero']

theorem cn_weighted_le (P : Cone K) (w a a' k Nn : Nat → R) (h nu : R) (N : Nat)
    (hw : ∀ n, P.nn (w n)) (hk : ∀ n, P.nn (k n)) (hh : P.nn h) (hnu : P.nn nu)
    (step : ∀ n, K.add (a' n) (K.neg (a n))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (a' n) (a n))))) (Nn n)))
    (neutral : sumN K (fun n => K.mul (w n) (K.mul (K.add (a' n) (a n)) (Nn n))) N = K.zero) :
    Le K P (sumN K (fun n => K.mul (w n) (K.mul (a' n) (a' n))) N)
      (sumN K (fun n => K.mul (w n) (K.mul (a n) (a n))) N) :=
  ⟨_, P.nn_mul _ _ hh (P.nn_mul _ _ hnu (sumN_nn K P _ (fun n => P.nn_mul _ _ (hw n)
      (P.nn_mul _ _ (hk n) (P.nn_sq _))) N)),
    cn_weighted K w a a' k Nn h nu N step neutral⟩

end Ring

end Enstrophy2D

#print axioms Enstrophy2D.neg_add2
#print axioms Enstrophy2D.J_cyclic1
#print axioms Enstrophy2D.J_cyclic2
#print axioms Enstrophy2D.sum3_zero
#print axioms Enstrophy2D.sum3_zero'
#print axioms Enstrophy2D.mul_sub
#print axioms Enstrophy2D.triad_energy
#print axioms Enstrophy2D.triad_enstrophy
#print axioms Enstrophy2D.per_mode
#print axioms Enstrophy2D.cn_weighted
#print axioms Enstrophy2D.cn_weighted_le

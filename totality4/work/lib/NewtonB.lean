/-
  lib/NewtonB.lean — T46 shared library (G1105a): a recursive bilinear family of symmetric sums (toward Newton's inequalities for general k).

  For a list o of ring elements and coefficient sequences c, d : ℕ → R,
    Bf o j c d  ≈  Σ_{A ⊆ o, |A| = j} (Π_A x)² · (Σ_l c_l e_l(o∖A)) · (Σ_l d_l e_l(o∖A))
  defined by the one-variable recursion (t :: o):  Bf (t::o) j c d = Bf o j (c + t·c(·+1)) (d + t·d(·+1)) + t²·Bf o (j−1) c d.
    Bf_nonneg   over an ordered ring, Bf o j c c ≥ 0  (each step adds two nonnegative terms)
    lc_cons     Σ_{l≤n+1} c_l e_l(t::o) = Σ_{l≤n} (c_l + t c_{l+1}) e_l(o)        (n = |o|)
    Bf_zero     Bf o 0 c d = (Σ_l c_l e_l(o)) · (Σ_l d_l e_l(o))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK2

namespace LibNewtonB
open DetChain LibRing LibSum LibSemi YMChain LibNewton

variable {R : Type} (K : CRing R)

def shc (t : R) (c : Nat → R) : Nat → R := fun l => K.add (c l) (K.mul t (c (l + 1)))

def Bf : List R → Nat → (Nat → R) → (Nat → R) → R
  | [], 0, c, d => K.mul (c 0) (d 0)
  | [], _ + 1, _, _ => K.zero
  | t :: o, 0, c, d => Bf o 0 (shc K t c) (shc K t d)
  | t :: o, j + 1, c, d => K.add (Bf o (j + 1) (shc K t c) (shc K t d)) (K.mul (K.mul t t) (Bf o j c d))

theorem Bf_nonneg (O : ORing K) : ∀ (o : List R) (j : Nat) (c : Nat → R), O.le K.zero (Bf K o j c c)
  | [], 0, c => by show O.le K.zero (K.mul (c 0) (c 0)); exact LibNewtonK2.sq_nn K O (c 0)
  | [], _ + 1, _ => O.le_refl _
  | t :: o, 0, c => Bf_nonneg O o 0 (shc K t c)
  | t :: o, j + 1, c => by
    show O.le K.zero (K.add (Bf K o (j + 1) (shc K t c) (shc K t c)) (K.mul (K.mul t t) (Bf K o j c c)))
    have h1 := Bf_nonneg O o (j + 1) (shc K t c)
    have h2 := O.mul_nonneg _ _ (LibNewtonK2.sq_nn K O t) (Bf_nonneg O o j c)
    have h3 := O.add_le_add _ _ _ _ h1 h2
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at h3
    exact h3

theorem esym_big : ∀ (o : List R) (k : Nat), o.length < k → esym K o k = K.zero
  | [], k, h => by
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => rfl
  | a :: o, k, h => by
    rw [esym_cons]
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have h1 : o.length < k + 1 := Nat.lt_trans (Nat.lt_succ_self _) h
      have h2 : o.length < k := Nat.lt_of_succ_lt_succ h
      show K.add (esym K o (k + 1)) (K.mul a (esym K o k)) = K.zero
      rw [esym_big o (k + 1) h1, esym_big o k h2]; lib_ring

def lc (o : List R) (c : Nat → R) : R := sum (toSemi K) (fun l => K.mul (c l) (esym K o l)) (rng (o.length + 1))

theorem lc_cons (t : R) (o : List R) (c : Nat → R) : lc K (t :: o) c = lc K o (shc K t c) := by
  unfold lc shc
  show sum (toSemi K) (fun l => K.mul (c l) (esym K (t :: o) l)) (rng (o.length + 1 + 1)) = _
  rw [LibQBinom.sum_head K _ (o.length + 1), sum_rng_succ (toSemi K) _ o.length]
  have hz : esym K o (o.length + 1) = K.zero := esym_big K o _ (Nat.lt_succ_self _)
  have e0 : esym K (t :: o) 0 = K.one := by cases o <;> rfl
  rw [e0, esym_cons, show sh K (esym K o) (o.length + 1) = esym K o o.length from rfl, hz]
  have e1 : ∀ l, esym K (t :: o) (l + 1) = K.add (esym K o (l + 1)) (K.mul t (esym K o l)) := fun l => by rw [esym_cons]; rfl
  rw [sum_ext (toSemi K) _ _ (fun l => by rw [e1]) _]
  rw [LibQBinom.sum_head K (fun l => K.mul (K.add (c l) (K.mul t (c (l + 1)))) (esym K o l)) o.length]
  have eo : esym K o 0 = K.one := by cases o <;> rfl
  have hS1 : sum (toSemi K) (fun l => K.mul (c (l + 1)) (K.add (esym K o (l + 1)) (K.mul t (esym K o l)))) (rng o.length)
      = K.add (sum (toSemi K) (fun l => K.mul (c (l + 1)) (esym K o (l + 1))) (rng o.length))
          (K.mul t (sum (toSemi K) (fun l => K.mul (c (l + 1)) (esym K o l)) (rng o.length))) := by
    have hp : ∀ l, K.mul (c (l + 1)) (K.add (esym K o (l + 1)) (K.mul t (esym K o l)))
        = K.add (K.mul (c (l + 1)) (esym K o (l + 1))) (K.mul (K.mul (c (l + 1)) (esym K o l)) t) := fun l => by lib_ring
    rw [sum_ext (toSemi K) _ _ hp]
    refine (sum_add (toSemi K) (fun l => K.mul (c (l + 1)) (esym K o (l + 1))) (fun l => K.mul (K.mul (c (l + 1)) (esym K o l)) t) _).trans ?_
    refine (congrArg (K.add _) (sum_mul (toSemi K) t (fun l => K.mul (c (l + 1)) (esym K o l)) _).symm).trans ?_
    show K.add _ (K.mul _ t) = _
    lib_ring
  have hS2 : sum (toSemi K) (fun j => K.mul (K.add (c (j + 1)) (K.mul t (c (j + 1 + 1)))) (esym K o (j + 1))) (rng o.length)
      = K.add (sum (toSemi K) (fun l => K.mul (c (l + 1)) (esym K o (l + 1))) (rng o.length))
          (K.mul t (sum (toSemi K) (fun l => K.mul (c (l + 1 + 1)) (esym K o (l + 1))) (rng o.length))) := by
    have hp : ∀ l, K.mul (K.add (c (l + 1)) (K.mul t (c (l + 1 + 1)))) (esym K o (l + 1))
        = K.add (K.mul (c (l + 1)) (esym K o (l + 1))) (K.mul (K.mul (c (l + 1 + 1)) (esym K o (l + 1))) t) := fun l => by lib_ring
    rw [sum_ext (toSemi K) _ _ hp]
    refine (sum_add (toSemi K) (fun l => K.mul (c (l + 1)) (esym K o (l + 1))) (fun l => K.mul (K.mul (c (l + 1 + 1)) (esym K o (l + 1))) t) _).trans ?_
    refine (congrArg (K.add _) (sum_mul (toSemi K) t (fun l => K.mul (c (l + 1 + 1)) (esym K o (l + 1))) _).symm).trans ?_
    show K.add _ (K.mul _ t) = _
    lib_ring
  have hS3 : K.add (sum (toSemi K) (fun l => K.mul (c (l + 1)) (esym K o l)) (rng o.length)) (K.mul (c (o.length + 1)) (esym K o o.length))
      = K.add (K.mul (c 1) (esym K o 0)) (sum (toSemi K) (fun l => K.mul (c (l + 1 + 1)) (esym K o (l + 1))) (rng o.length)) :=
    (sum_rng_succ (toSemi K) (fun l => K.mul (c (l + 1)) (esym K o l)) o.length).symm.trans
      (LibQBinom.sum_head K (fun l => K.mul (c (l + 1)) (esym K o l)) o.length)
  show K.add (K.mul (c 0) K.one) (K.add _ (K.mul (c (o.length + 1)) (K.add K.zero (K.mul t (esym K o o.length))))) = K.add _ _
  rw [hS1, hS2, eo]
  rw [eo] at hS3
  generalize sum (toSemi K) (fun l => K.mul (c (l + 1)) (esym K o (l + 1))) (rng o.length) = A at hS3 ⊢
  generalize sum (toSemi K) (fun l => K.mul (c (l + 1)) (esym K o l)) (rng o.length) = B at hS3 ⊢
  generalize sum (toSemi K) (fun l => K.mul (c (l + 1 + 1)) (esym K o (l + 1))) (rng o.length) = C at hS3 ⊢
  show _ = K.add (K.mul (K.add (c 0) (K.mul t (c 1))) K.one) _
  lib_lcz K [hS3] [t]

/-- The j = 0 member is the product of the two linear combinations of elementary symmetric sums. -/
theorem Bf_zero : ∀ (o : List R) (c d : Nat → R), Bf K o 0 c d = K.mul (lc K o c) (lc K o d)
  | [], c, d => by
    show K.mul (c 0) (d 0) = K.mul (sum (toSemi K) (fun l => K.mul (c l) (esym K [] l)) (rng (0 + 1)))
      (sum (toSemi K) (fun l => K.mul (d l) (esym K [] l)) (rng (0 + 1)))
    rw [sum_rng_succ (toSemi K), sum_rng_succ (toSemi K)]
    show K.mul (c 0) (d 0) = K.mul (K.add K.zero (K.mul (c 0) K.one)) (K.add K.zero (K.mul (d 0) K.one))
    lib_ring
  | t :: o, c, d => by
    show Bf K o 0 (shc K t c) (shc K t d) = _
    rw [Bf_zero o, lc_cons, lc_cons]

end LibNewtonB

#print axioms LibNewtonB.Bf_nonneg
#print axioms LibNewtonB.esym_big
#print axioms LibNewtonB.lc_cons
#print axioms LibNewtonB.Bf_zero

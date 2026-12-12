/-
  ym/CauchyBinet2 — T45, G44 (A) / G50 building block: the 2×2 Cauchy–Binet formula for finite sums,
    ⟨f,f'⟩⟨g,g'⟩ − ⟨f,g'⟩⟨g,f'⟩ = Σ_{i<j<N} (f_i g_j − f_j g_i)(f'_i g'_j − f'_j g'_i),
  the polarised form of Lagrange.lagrange. A nonnegative combination of such values whose integrands are
  products of minors of the same sign is ≥ 0 (cb_nonneg). Lean 4 core only, no axioms.
-/
import ym.Lagrange

namespace CauchyBinet2

open YMChain QBinom Lagrange

variable {R : Type} (K : DetChain.CRing R)

def ip (f g : Nat → R) (N : Nat) : R := sumN K (fun i => K.mul (f i) (g i)) N

/-- Σ_{j<N} Σ_{i<j} minor(f,g)(i,j) · minor(f',g')(i,j) -/
def mm (f g f' g' : Nat → R) (N : Nat) : R :=
  sumN K (fun j => sumN K (fun i => K.mul (minor K f g i j) (minor K f' g' i j)) j) N

theorem sum4 (p q r s : Nat → R) (a b c d : R) : ∀ N,
    sumN K (fun i => K.add (K.add (K.mul a (p i)) (K.mul b (q i))) (K.neg (K.add (K.mul c (r i)) (K.mul d (s i))))) N
      = K.add (K.add (K.mul a (sumN K p N)) (K.mul b (sumN K q N)))
          (K.neg (K.add (K.mul c (sumN K r N)) (K.mul d (sumN K s N))))
  | 0 => by
    show K.zero = K.add (K.add (K.mul a K.zero) (K.mul b K.zero)) (K.neg (K.add (K.mul c K.zero) (K.mul d K.zero)))
    lib_ring
  | N + 1 => by
    show K.add (sumN K _ N) (K.add (K.add (K.mul a (p N)) (K.mul b (q N))) (K.neg (K.add (K.mul c (r N)) (K.mul d (s N)))))
      = K.add (K.add (K.mul a (K.add (sumN K p N) (p N))) (K.mul b (K.add (sumN K q N) (q N))))
          (K.neg (K.add (K.mul c (K.add (sumN K r N) (r N))) (K.mul d (K.add (sumN K s N) (s N)))))
    rw [sum4 p q r s a b c d N]; lib_ring

/-- **2×2 Cauchy–Binet** -/
theorem cauchy_binet (f g f' g' : Nat → R) : ∀ N,
    K.add (K.mul (ip K f f' N) (ip K g g' N)) (K.neg (K.mul (ip K f g' N) (ip K g f' N))) = mm K f g f' g' N
  | 0 => by show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero; lib_ring
  | N + 1 => by
    have ih := cauchy_binet f g f' g' N
    unfold mm ip at *
    show K.add (K.mul (K.add (sumN K (fun i => K.mul (f i) (f' i)) N) (K.mul (f N) (f' N)))
        (K.add (sumN K (fun i => K.mul (g i) (g' i)) N) (K.mul (g N) (g' N))))
      (K.neg (K.mul (K.add (sumN K (fun i => K.mul (f i) (g' i)) N) (K.mul (f N) (g' N)))
        (K.add (sumN K (fun i => K.mul (g i) (f' i)) N) (K.mul (g N) (f' N)))))
      = K.add (sumN K (fun j => sumN K (fun i => K.mul (minor K f g i j) (minor K f' g' i j)) j) N)
          (sumN K (fun i => K.mul (minor K f g i N) (minor K f' g' i N)) N)
    rw [← ih]
    have e : sumN K (fun i => K.mul (minor K f g i N) (minor K f' g' i N)) N
        = K.add (K.add (K.mul (K.mul (g N) (g' N)) (sumN K (fun i => K.mul (f i) (f' i)) N))
            (K.mul (K.mul (f N) (f' N)) (sumN K (fun i => K.mul (g i) (g' i)) N)))
          (K.neg (K.add (K.mul (K.mul (f N) (g' N)) (sumN K (fun i => K.mul (g i) (f' i)) N))
            (K.mul (K.mul (g N) (f' N)) (sumN K (fun i => K.mul (f i) (g' i)) N)))) := by
      rw [← sum4]
      exact sumN_ext K _ _ (fun i => by unfold minor; lib_ring) N
    rw [e]; lib_ring

variable (O : ORing K)

theorem sum_nn (h : Nat → R) (hh : ∀ i, O.le K.zero (h i)) : ∀ N, O.le K.zero (sumN K h N)
  | 0 => O.le_refl _
  | N + 1 => by
    show O.le K.zero (K.add (sumN K h N) (h N))
    have := O.add_le_add _ _ _ _ (sum_nn h hh N) (hh N)
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this

/-- a Cauchy–Binet value with sign-consistent integrand is ≥ 0 -/
theorem cb_nonneg (f g f' g' : Nat → R) (N : Nat)
    (h : ∀ i j, i < j → O.le K.zero (K.mul (minor K f g i j) (minor K f' g' i j))) :
    O.le K.zero (K.add (K.mul (ip K f f' N) (ip K g g' N)) (K.neg (K.mul (ip K f g' N) (ip K g f' N)))) := by
  rw [cauchy_binet]
  unfold mm
  have inner : ∀ j, O.le K.zero (sumN K (fun i => K.mul (minor K f g i j) (minor K f' g' i j)) j) := by
    intro j
    have aux : ∀ M, M ≤ j → O.le K.zero (sumN K (fun i => K.mul (minor K f g i j) (minor K f' g' i j)) M) := by
      intro M
      induction M with
      | zero => intro _; exact O.le_refl _
      | succ M ih =>
        intro hM
        show O.le K.zero (K.add (sumN K _ M) (K.mul (minor K f g M j) (minor K f' g' M j)))
        have := O.add_le_add _ _ _ _ (ih (Nat.le_of_succ_le hM)) (h M j hM)
        rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
    exact aux j (Nat.le_refl j)
  exact sum_nn K O _ inner N

end CauchyBinet2

#print axioms CauchyBinet2.sum4
#print axioms CauchyBinet2.cauchy_binet
#print axioms CauchyBinet2.sum_nn
#print axioms CauchyBinet2.cb_nonneg

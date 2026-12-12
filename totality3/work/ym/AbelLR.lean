/-
  ym/AbelLR — T45, G44-L1 (rectangle reduction): Abel's inequality in one and two variables.
  (1) If every prefix sum of d is ≥ 0 and g is nonincreasing and ≥ 0, then Σ_{j<N} d_j g_j ≥ 0.
  (2) If every rectangle sum Σ_{j<a, k<b} D_{jk} is ≥ 0 (a ≤ A, b ≤ B), then Σ_{j<A} Σ_{k<B} D_{jk} g_j g_k ≥ 0.
  With D = Q·V − P·U this reduces the LR step of bond moving (L1) for X = Y·g to g-free rectangle inequalities.
  Lean 4 core only, no axioms.
-/
import ym.TripleE

namespace AbelLR

open YMChain QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem abel_aux (d g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) :
    ∀ N, (∀ m, m ≤ N → O.le K.zero (sumN K d m)) →
      O.le (K.mul (sumN K d N) (g N)) (sumN K (fun j => K.mul (d j) (g j)) N)
  | 0, _ => by show O.le (K.mul K.zero (g 0)) K.zero; rw [K.mul_comm, DetChain.mul_zero]; exact O.le_refl _
  | N + 1, h => by
    show O.le (K.mul (K.add (sumN K d N) (d N)) (g (N + 1))) (K.add (sumN K (fun j => K.mul (d j) (g j)) N) (K.mul (d N) (g N)))
    have ih := abel_aux d g hg N (fun m hm => h m (Nat.le_trans hm (Nat.le_succ N)))
    have s1 := O.mul_le_mul_right _ _ _ (hg N) (h (N + 1) (Nat.le_refl _))
    have s2 := O.add_le_add _ _ _ _ ih (O.le_refl (K.mul (d N) (g N)))
    have e1 : K.mul (sumN K d (N + 1)) (g (N + 1)) = K.mul (g (N + 1)) (K.add (sumN K d N) (d N)) := by
      show K.mul (K.add (sumN K d N) (d N)) (g (N + 1)) = _; lib_ring
    have e2 : K.mul (g N) (sumN K d (N + 1)) = K.add (K.mul (sumN K d N) (g N)) (K.mul (d N) (g N)) := by
      show K.mul (g N) (K.add (sumN K d N) (d N)) = _; lib_ring
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ e2) s2))
    show K.mul (K.add (sumN K d N) (d N)) (g (N + 1)) = K.mul (g (N + 1)) (sumN K d (N + 1))
    show _ = K.mul (g (N + 1)) (K.add (sumN K d N) (d N)); lib_ring

/-- **Abel's inequality** -/
theorem abel (d g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m)) (N : Nat)
    (h : ∀ m, m ≤ N → O.le K.zero (sumN K d m)) : O.le K.zero (sumN K (fun j => K.mul (d j) (g j)) N) :=
  O.le_trans _ _ _ (O.mul_nonneg _ _ (h N (Nat.le_refl N)) (hg0 N)) (abel_aux K O d g hg N h)

theorem sum_swap (D : Nat → Nat → R) (B : Nat) : ∀ A,
    sumN K (fun j => sumN K (fun k => D j k) B) A = sumN K (fun k => sumN K (fun j => D j k) A) B
  | 0 => by
    show K.zero = sumN K (fun k => K.zero) B
    induction B with
    | zero => rfl
    | succ B ih => show K.zero = K.add (sumN K (fun _ => K.zero) B) K.zero; rw [← ih]; lib_ring
  | A + 1 => by
    show K.add (sumN K (fun j => sumN K (fun k => D j k) B) A) (sumN K (fun k => D A k) B) =
      sumN K (fun k => K.add (sumN K (fun j => D j k) A) (D A k)) B
    rw [sum_swap D B A, sumN_add]

/-- **two-variable Abel inequality**: nonnegative rectangle sums give Σ D_{jk} g_j g_k ≥ 0 -/
theorem abel2 (D : Nat → Nat → R) (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (A B : Nat) (h : ∀ a b, a ≤ A → b ≤ B → O.le K.zero (sumN K (fun j => sumN K (fun k => D j k) b) a)) :
    O.le K.zero (sumN K (fun j => K.mul (sumN K (fun k => K.mul (D j k) (g k)) B) (g j)) A) := by
  apply abel K O _ g hg hg0 A
  intro a ha
  rw [sum_swap K (fun j k => K.mul (D j k) (g k)) B a]
  have e : ∀ k, sumN K (fun j => K.mul (D j k) (g k)) a = K.mul (sumN K (fun j => D j k) a) (g k) := by
    intro k
    rw [sumN_ext K _ (fun j => K.mul (g k) (D j k)) (fun j => K.mul_comm _ _) a, sumN_mul, K.mul_comm]
  rw [sumN_ext K _ _ e B]
  apply abel K O _ g hg hg0 B
  intro b hb
  rw [← sum_swap K D b a]
  exact h a b ha (Nat.le_trans hb (Nat.le_refl B))

end AbelLR

#print axioms AbelLR.abel_aux
#print axioms AbelLR.abel
#print axioms AbelLR.sum_swap
#print axioms AbelLR.abel2

/-
  BridgeChain — T33: pieces of the weak-to-strong coupling bridge that are proved.

  R6 (no transition along β), finite-volume part:
    sq_diff          (x − y)² + 2xy = x² + y²
    double_sum       Σ_i Σ_j f(i) g(j) = (Σ f)(Σ g)
    lagrange         Σ_i Σ_j w_i w_j (s_i − s_j)² + 2 (Σ w s)² = 2 (Σ w)(Σ w s²)
    variance_nonneg  in an ordered ring with w ≥ 0:  (Σ w s)² ≤ (Σ w)(Σ w s²)
                     With w_i = e^{−β S_i} this is Z·Z'' ≥ (Z')², i.e. log Z is convex in β
                     and ⟨S⟩ is monotone in β, on every finite lattice.

  R7 (the block map contracts), the exactly decimable case:
    sq_le_self       0 ≤ a ≤ 1  ⇒  a·a ≤ a
    iter4            a ↦ a⁴ iterated n times (two-dimensional decimation of 2×2 plaquettes
                     sends each character coefficient a_r to a_r⁴)
    iter4_bounds     0 ≤ a ≤ 1  ⇒  0 ≤ iter4 n a ≤ a
    iter4_contract   0 ≤ a ≤ 1  ⇒  iter4 (n+1) a ≤ a · iter4 n a  (geometric contraction)

  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain

namespace BridgeChain

open YMChain

section Ring
variable {R : Type} (K : DetChain.CRing R)

theorem sq_diff (x y : R) :
    K.add (K.mul (K.add x (K.neg y)) (K.add x (K.neg y))) (K.add (K.mul x y) (K.mul x y))
      = K.add (K.mul x x) (K.mul y y) := by
  have hd : K.mul (K.add x (K.neg y)) (K.add x (K.neg y))
      = K.add (K.add (K.mul x x) (K.neg (K.mul x y))) (K.add (K.neg (K.mul x y)) (K.mul y y)) := by
    rw [DetChain.right_distrib, K.distrib, K.distrib, mul_neg_r K x y, DetChain.neg_mul_left,
      DetChain.neg_mul_left, mul_neg_r K y y, DetChain.neg_neg', K.mul_comm y x]
  rw [hd, K.add_assoc,
    DetChain.add_mid4 K (K.neg (K.mul x y)) (K.mul y y) (K.mul x y) (K.mul x y),
    DetChain.add_neg' K (K.mul x y), K.zero_add,
    DetChain.add_mid4 K (K.mul x x) (K.neg (K.mul x y)) (K.mul y y) (K.mul x y),
    DetChain.add_neg' K (K.mul x y), DetChain.add_zero']

theorem double_sum {A : Type} (f g : A → R) (l m : List A) :
    sumK K (fun i => sumK K (fun j => K.mul (f i) (g j)) m) l = K.mul (sumK K f l) (sumK K g m) := by
  rw [sumK_mul]
  exact sumK_ext K _ _ (fun i => (mul_sumK K (f i) g m).symm) l

/-- **Lagrange identity with weights.** -/
theorem lagrange {A : Type} (w s : A → R) (l : List A) :
    K.add (sumK K (fun i => sumK K (fun j =>
        K.mul (K.mul (w i) (w j)) (K.mul (K.add (s i) (K.neg (s j))) (K.add (s i) (K.neg (s j))))) l) l)
      (K.add (K.mul (sumK K (fun i => K.mul (w i) (s i)) l) (sumK K (fun i => K.mul (w i) (s i)) l))
             (K.mul (sumK K (fun i => K.mul (w i) (s i)) l) (sumK K (fun i => K.mul (w i) (s i)) l)))
    = K.add (K.mul (sumK K w l) (sumK K (fun i => K.mul (w i) (K.mul (s i) (s i))) l))
            (K.mul (sumK K w l) (sumK K (fun i => K.mul (w i) (K.mul (s i) (s i))) l)) := by
  -- the cross terms as a double sum
  have hB : K.mul (sumK K (fun i => K.mul (w i) (s i)) l) (sumK K (fun i => K.mul (w i) (s i)) l)
      = sumK K (fun i => sumK K (fun j => K.mul (K.mul (w i) (w j)) (K.mul (s i) (s j))) l) l := by
    rw [← double_sum]
    exact sumK_ext K _ _ (fun i => sumK_ext K _ _ (fun j => (mul_mid4 K _ _ _ _).symm) l) l
  -- the square terms as double sums
  have hC1 : K.mul (sumK K w l) (sumK K (fun i => K.mul (w i) (K.mul (s i) (s i))) l)
      = sumK K (fun i => sumK K (fun j => K.mul (K.mul (w i) (w j)) (K.mul (s i) (s i))) l) l := by
    rw [K.mul_comm, ← double_sum]
    exact sumK_ext K _ _ (fun i => sumK_ext K _ _ (fun j => by
      show K.mul (K.mul (w i) (K.mul (s i) (s i))) (w j) = K.mul (K.mul (w i) (w j)) (K.mul (s i) (s i))
      rw [K.mul_assoc, K.mul_comm (K.mul (s i) (s i)) (w j), ← K.mul_assoc]) l) l
  have hC2 : K.mul (sumK K w l) (sumK K (fun i => K.mul (w i) (K.mul (s i) (s i))) l)
      = sumK K (fun i => sumK K (fun j => K.mul (K.mul (w i) (w j)) (K.mul (s j) (s j))) l) l := by
    rw [← double_sum]
    exact sumK_ext K _ _ (fun i => sumK_ext K _ _ (fun j => by
      show K.mul (w i) (K.mul (w j) (K.mul (s j) (s j))) = K.mul (K.mul (w i) (w j)) (K.mul (s j) (s j))
      rw [K.mul_assoc]) l) l
  have e : K.add (K.mul (sumK K w l) (sumK K (fun i => K.mul (w i) (K.mul (s i) (s i))) l))
      (K.mul (sumK K w l) (sumK K (fun i => K.mul (w i) (K.mul (s i) (s i))) l))
      = K.add (sumK K (fun i => sumK K (fun j => K.mul (K.mul (w i) (w j)) (K.mul (s i) (s i))) l) l)
          (sumK K (fun i => sumK K (fun j => K.mul (K.mul (w i) (w j)) (K.mul (s j) (s j))) l) l) := by
    rw [← hC1, ← hC2]
  rw [hB, e, ← sumK_add, ← sumK_add, ← sumK_add]
  refine sumK_ext K _ _ (fun i => ?_) l
  rw [← sumK_add, ← sumK_add, ← sumK_add]
  refine sumK_ext K _ _ (fun j => ?_) l
  show K.add (K.mul (K.mul (w i) (w j)) (K.mul (K.add (s i) (K.neg (s j))) (K.add (s i) (K.neg (s j)))))
      (K.add (K.mul (K.mul (w i) (w j)) (K.mul (s i) (s j))) (K.mul (K.mul (w i) (w j)) (K.mul (s i) (s j))))
    = K.add (K.mul (K.mul (w i) (w j)) (K.mul (s i) (s i))) (K.mul (K.mul (w i) (w j)) (K.mul (s j) (s j)))
  rw [← K.distrib (K.mul (w i) (w j)) (K.mul (s i) (s j)) (K.mul (s i) (s j)),
    ← K.distrib (K.mul (w i) (w j)) _ (K.add (K.mul (s i) (s j)) (K.mul (s i) (s j))),
    ← K.distrib (K.mul (w i) (w j)) (K.mul (s i) (s i)) (K.mul (s j) (s j)), sq_diff]

end Ring

section Ordered
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem zero_le_sum {A : Type} (f : A → R) (h : ∀ a, O.le K.zero (f a)) : ∀ l : List A, O.le K.zero (sumK K f l)
  | [] => O.le_refl _
  | a :: l => by
    have := O.add_le_add _ _ _ _ (h a) (zero_le_sum f h l)
    rw [K.zero_add] at this
    exact this

/-- `u + v ≤ u + v'` gives `v ≤ v'`. -/
theorem add_le_cancel (u v v' : R) (h : O.le (K.add u v) (K.add u v')) : O.le v v' := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg u))
  rw [K.add_comm u v, K.add_comm u v', K.add_assoc, K.add_assoc, K.add_neg, DetChain.add_zero',
    DetChain.add_zero'] at this
  exact this

/-- **Variance is nonnegative** (log-convexity of the partition function): with
    nonnegative weights and `(x−y)² ≥ 0`, `2(Σws)² ≤ 2(Σw)(Σws²)`. -/
theorem variance_nonneg {A : Type} (w s : A → R) (l : List A)
    (hw : ∀ a, O.le K.zero (w a)) (hsq : ∀ x : R, O.le K.zero (K.mul x x)) :
    O.le (K.add (K.mul (sumK K (fun i => K.mul (w i) (s i)) l) (sumK K (fun i => K.mul (w i) (s i)) l))
                (K.mul (sumK K (fun i => K.mul (w i) (s i)) l) (sumK K (fun i => K.mul (w i) (s i)) l)))
         (K.add (K.mul (sumK K w l) (sumK K (fun i => K.mul (w i) (K.mul (s i) (s i))) l))
                (K.mul (sumK K w l) (sumK K (fun i => K.mul (w i) (K.mul (s i) (s i))) l))) := by
  rw [← lagrange K w s l]
  have hD : O.le K.zero (sumK K (fun i => sumK K (fun j =>
      K.mul (K.mul (w i) (w j)) (K.mul (K.add (s i) (K.neg (s j))) (K.add (s i) (K.neg (s j))))) l) l) :=
    zero_le_sum K O _ (fun i => zero_le_sum K O _ (fun j =>
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (hw i) (hw j)) (hsq _)) l) l
  have := O.add_le_add _ _ _ _ hD (O.le_refl (K.add (K.mul (sumK K (fun i => K.mul (w i) (s i)) l)
      (sumK K (fun i => K.mul (w i) (s i)) l)) (K.mul (sumK K (fun i => K.mul (w i) (s i)) l)
      (sumK K (fun i => K.mul (w i) (s i)) l))))
  rw [K.zero_add] at this
  exact this

theorem sq_le_self (a : R) (h0 : O.le K.zero a) (h1 : O.le a K.one) : O.le (K.mul a a) a := by
  have := O.mul_le_mul_right _ _ a h1 h0
  rw [K.one_mul] at this
  exact this

/-- `a ↦ a⁴`, iterated: the exact two-dimensional decimation of character coefficients. -/
def iter4 (a : R) : Nat → R
  | 0 => a
  | n + 1 => K.mul (K.mul (iter4 a n) (iter4 a n)) (K.mul (iter4 a n) (iter4 a n))

theorem iter4_bounds (a : R) (h0 : O.le K.zero a) (h1 : O.le a K.one) :
    ∀ n, O.le K.zero (iter4 K a n) ∧ O.le (iter4 K a n) a
  | 0 => ⟨h0, O.le_refl _⟩
  | n + 1 => by
    obtain ⟨q0, qa⟩ := iter4_bounds a h0 h1 n
    have q1 : O.le (iter4 K a n) K.one := O.le_trans _ _ _ qa h1
    have s0 : O.le K.zero (K.mul (iter4 K a n) (iter4 K a n)) := O.mul_nonneg _ _ q0 q0
    have s1 := sq_le_self K O _ q0 q1
    have t1 := sq_le_self K O _ s0 (O.le_trans _ _ _ s1 q1)
    exact ⟨O.mul_nonneg _ _ s0 s0, O.le_trans _ _ _ t1 (O.le_trans _ _ _ s1 qa)⟩

/-- **Contraction**: each decimation step multiplies the coefficient by at most `a`. -/
theorem iter4_contract (a : R) (h0 : O.le K.zero a) (h1 : O.le a K.one) (n : Nat) :
    O.le (iter4 K a (n + 1)) (K.mul a (iter4 K a n)) := by
  obtain ⟨q0, qa⟩ := iter4_bounds K O a h0 h1 n
  have q1 : O.le (iter4 K a n) K.one := O.le_trans _ _ _ qa h1
  have s0 : O.le K.zero (K.mul (iter4 K a n) (iter4 K a n)) := O.mul_nonneg _ _ q0 q0
  have s1 := sq_le_self K O _ q0 q1
  have t1 := sq_le_self K O _ s0 (O.le_trans _ _ _ s1 q1)
  -- q⁴ ≤ q² ≤ q·a
  have u : O.le (K.mul (iter4 K a n) (iter4 K a n)) (K.mul a (iter4 K a n)) :=
    O.mul_le_mul_right _ _ _ qa q0
  exact O.le_trans _ _ _ t1 u

end Ordered

end BridgeChain

#print axioms BridgeChain.sq_diff
#print axioms BridgeChain.double_sum
#print axioms BridgeChain.lagrange
#print axioms BridgeChain.zero_le_sum
#print axioms BridgeChain.add_le_cancel
#print axioms BridgeChain.variance_nonneg
#print axioms BridgeChain.sq_le_self
#print axioms BridgeChain.iter4_bounds
#print axioms BridgeChain.iter4_contract

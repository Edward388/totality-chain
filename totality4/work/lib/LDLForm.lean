/-
  lib/LDLForm.lean — T46 shared library: an LDLᵀ certificate makes a quadratic form a weighted sum of squares
  (agent3 T45C-g1: positivity of product Haar integrals ∫ q² = cᵀ M c through a rational LDLᵀ of the Gram matrix).
  Over a commutative ring with an order (YMChain.ORing):
    ns, ns_add, ns_mul_l, ns_swap, ns_ext     finite sums Σ_(k<m)
    qf                                        cᵀ M c = Σ_i Σ_j c_i M_ij c_j
    qf_ldl        M_ij = Σ_k L_ik D_k L_jk (i, j < n)  ⇒  cᵀ M c = Σ_k D_k (Σ_i c_i L_ik)²
    qf_nonneg     moreover D_k ≥ 0  ⇒  cᵀ M c ≥ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain
import lib.RingTac

namespace LibLDLForm
open DetChain LibRing YMChain

variable {R : Type} (K : CRing R)

def ns (f : Nat → R) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (ns f m) (f m)

theorem ns_ext (f g : Nat → R) : ∀ m, (∀ k, k < m → f k = g k) → ns K f m = ns K g m
  | 0, _ => rfl
  | m + 1, h => by
    show K.add (ns K f m) (f m) = K.add (ns K g m) (g m)
    rw [ns_ext f g m (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem ns_add (f g : Nat → R) : ∀ m, ns K (fun k => K.add (f k) (g k)) m = K.add (ns K f m) (ns K g m)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | m + 1 => by
    show K.add (ns K (fun k => K.add (f k) (g k)) m) (K.add (f m) (g m)) = K.add (K.add (ns K f m) (f m)) (K.add (ns K g m) (g m))
    rw [ns_add f g m]; lib_ring

theorem ns_mul_l (c : R) (f : Nat → R) : ∀ m, ns K (fun k => K.mul c (f k)) m = K.mul c (ns K f m)
  | 0 => by show K.zero = K.mul c K.zero; lib_ring
  | m + 1 => by
    show K.add (ns K (fun k => K.mul c (f k)) m) (K.mul c (f m)) = K.mul c (K.add (ns K f m) (f m))
    rw [ns_mul_l c f m]; lib_ring

theorem ns_zero : ∀ m, ns K (fun _ => K.zero) m = K.zero
  | 0 => rfl
  | m + 1 => by show K.add (ns K (fun _ => K.zero) m) K.zero = K.zero; rw [ns_zero m]; lib_ring

theorem ns_swap (g : Nat → Nat → R) (n : Nat) : ∀ m,
    ns K (fun i => ns K (fun j => g i j) n) m = ns K (fun j => ns K (fun i => g i j) m) n
  | 0 => (ns_zero K n).symm.trans (ns_ext K _ _ n (fun _ _ => rfl))
  | m + 1 => by
    show K.add (ns K (fun i => ns K (fun j => g i j) n) m) (ns K (fun j => g m j) n)
      = ns K (fun j => K.add (ns K (fun i => g i j) m) (g m j)) n
    rw [ns_swap g n m, ns_add]

/-- the quadratic form cᵀ M c. -/
def qf (n : Nat) (M : Nat → Nat → R) (c : Nat → R) : R :=
  ns K (fun i => ns K (fun j => K.mul (c i) (K.mul (M i j) (c j))) n) n

/-- **an LDLᵀ factorization writes the form as a weighted sum of squares.** -/
theorem qf_ldl (n : Nat) (M L : Nat → Nat → R) (D : Nat → R)
    (hM : ∀ i j, i < n → j < n → M i j = ns K (fun k => K.mul (L i k) (K.mul (D k) (L j k))) n) (c : Nat → R) :
    qf K n M c = ns K (fun k => K.mul (D k) (K.mul (ns K (fun i => K.mul (c i) (L i k)) n)
      (ns K (fun j => K.mul (c j) (L j k)) n))) n := by
  unfold qf
  have step1 : ∀ i, i < n → ns K (fun j => K.mul (c i) (K.mul (M i j) (c j))) n
      = ns K (fun k => ns K (fun j => K.mul (K.mul (c i) (L i k)) (K.mul (D k) (K.mul (c j) (L j k)))) n) n := by
    intro i hi
    refine Eq.trans (ns_ext K _ (fun j => ns K (fun k => K.mul (K.mul (c i) (L i k)) (K.mul (D k) (K.mul (c j) (L j k)))) n) n
      (fun j hj => ?_)) (ns_swap K _ n n)
    rw [hM i j hi hj]
    refine Eq.trans ?_ (ns_ext K _ _ n (fun k _ => by
      show K.mul (c i) (K.mul (K.mul (L i k) (K.mul (D k) (L j k))) (c j))
        = K.mul (K.mul (c i) (L i k)) (K.mul (D k) (K.mul (c j) (L j k))); lib_ring))
    have e : ∀ X : R, K.mul (c i) (K.mul X (c j)) = K.mul (K.mul (c i) (c j)) X := fun X => by lib_ring
    rw [e, ← ns_mul_l]
    refine ns_ext K _ _ n (fun k _ => ?_)
    show K.mul (K.mul (c i) (c j)) (K.mul (L i k) (K.mul (D k) (L j k))) = K.mul (c i) (K.mul (K.mul (L i k) (K.mul (D k) (L j k))) (c j))
    lib_ring
  rw [ns_ext K _ _ n step1, ns_swap]
  refine ns_ext K _ _ n (fun k _ => ?_)
  have inner : ∀ i, ns K (fun j => K.mul (K.mul (c i) (L i k)) (K.mul (D k) (K.mul (c j) (L j k)))) n
      = K.mul (K.mul (c i) (L i k)) (K.mul (D k) (ns K (fun j => K.mul (c j) (L j k)) n)) := by
    intro i
    rw [← ns_mul_l K (D k), ← ns_mul_l]
  rw [ns_ext K _ _ n (fun i _ => inner i)]
  have e2 : ns K (fun i => K.mul (K.mul (c i) (L i k)) (K.mul (D k) (ns K (fun j => K.mul (c j) (L j k)) n))) n
      = ns K (fun i => K.mul (K.mul (D k) (ns K (fun j => K.mul (c j) (L j k)) n)) (K.mul (c i) (L i k))) n :=
    ns_ext K _ _ n (fun i _ => by lib_ring)
  rw [e2, ns_mul_l]
  lib_ring

variable (O : ORing K)

theorem sq_nn (x : R) : O.le K.zero (K.mul x x) := by
  cases O.le_total K.zero x with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have h' : O.le K.zero (K.neg x) := by
      have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg x))
      have e1 : K.add K.zero (K.neg x) = K.neg x := by lib_ring
      have e2 : K.add x (K.neg x) = K.zero := by lib_ring
      rw [e1, e2] at this; exact this
    have := O.mul_nonneg _ _ h' h'
    have e3 : K.mul (K.neg x) (K.neg x) = K.mul x x := by lib_ring
    rw [e3] at this; exact this

theorem ns_nonneg (f : Nat → R) : ∀ m, (∀ k, k < m → O.le K.zero (f k)) → O.le K.zero (ns K f m)
  | 0, _ => O.le_refl K.zero
  | m + 1, h => by
    have := O.add_le_add _ _ _ _ (ns_nonneg f m (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))
    have e : K.add K.zero K.zero = K.zero := by lib_ring
    rw [e] at this; exact this

/-- **an LDLᵀ certificate with D ≥ 0 makes the form nonnegative.** -/
theorem qf_nonneg (n : Nat) (M L : Nat → Nat → R) (D : Nat → R)
    (hM : ∀ i j, i < n → j < n → M i j = ns K (fun k => K.mul (L i k) (K.mul (D k) (L j k))) n)
    (hD : ∀ k, k < n → O.le K.zero (D k)) (c : Nat → R) : O.le K.zero (qf K n M c) := by
  rw [qf_ldl K n M L D hM c]
  exact ns_nonneg K O _ n (fun k hk => O.mul_nonneg _ _ (hD k hk) (sq_nn K O _))

end LibLDLForm

#print axioms LibLDLForm.ns_ext
#print axioms LibLDLForm.ns_add
#print axioms LibLDLForm.ns_mul_l
#print axioms LibLDLForm.ns_zero
#print axioms LibLDLForm.ns_swap
#print axioms LibLDLForm.qf_ldl
#print axioms LibLDLForm.sq_nn
#print axioms LibLDLForm.ns_nonneg
#print axioms LibLDLForm.qf_nonneg

/-
  lib/KronPSD.lean — T46 shared library: the Kronecker product of LDL-certified forms is nonnegative (agent3
  T45C-g1: the Haar integral over a product of links is the tensor product of the one-link Gram forms). For
  A = L D Lᵀ (n × n, D ≥ 0) and any form B with qf B ≥ 0 (m × m), on coefficients c_(i,a):
    kq n m A B c = Σ_a Σ_b Σ_i Σ_j c_ia A_ij B_ab c_jb ≥ 0.
    bf, bf_ldl     the bilinear form Σ_i Σ_j c_i M_ij d_j = Σ_k D_k (Σ c_i L_ik)(Σ d_j L_jk)
    kq_split       kq = Σ_k D_k · qf B (y_k),  y_k(a) = Σ_i c_ia L_ik
    kron_nonneg    kq ≥ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LDLForm

namespace LibKronPSD
open DetChain LibRing YMChain LibLDLForm

variable {R : Type} (K : CRing R)

/-- the bilinear form cᵀ M d. -/
def bf (n : Nat) (M : Nat → Nat → R) (c d : Nat → R) : R :=
  ns K (fun i => ns K (fun j => K.mul (c i) (K.mul (M i j) (d j))) n) n

theorem bf_ldl (n : Nat) (M L : Nat → Nat → R) (D : Nat → R)
    (hM : ∀ i j, i < n → j < n → M i j = ns K (fun k => K.mul (L i k) (K.mul (D k) (L j k))) n) (c d : Nat → R) :
    bf K n M c d = ns K (fun k => K.mul (D k) (K.mul (ns K (fun i => K.mul (c i) (L i k)) n)
      (ns K (fun j => K.mul (d j) (L j k)) n))) n := by
  unfold bf
  have step1 : ∀ i, i < n → ns K (fun j => K.mul (c i) (K.mul (M i j) (d j))) n
      = ns K (fun k => ns K (fun j => K.mul (K.mul (c i) (L i k)) (K.mul (D k) (K.mul (d j) (L j k)))) n) n := by
    intro i hi
    refine Eq.trans (ns_ext K _ (fun j => ns K (fun k => K.mul (K.mul (c i) (L i k)) (K.mul (D k) (K.mul (d j) (L j k)))) n) n
      (fun j hj => ?_)) (ns_swap K _ n n)
    rw [hM i j hi hj]
    have e : ∀ X : R, K.mul (c i) (K.mul X (d j)) = K.mul (K.mul (c i) (d j)) X := fun X => by lib_ring
    rw [e, ← ns_mul_l]
    refine ns_ext K _ _ n (fun k _ => ?_)
    show K.mul (K.mul (c i) (d j)) (K.mul (L i k) (K.mul (D k) (L j k)))
      = K.mul (K.mul (c i) (L i k)) (K.mul (D k) (K.mul (d j) (L j k)))
    lib_ring
  rw [ns_ext K _ _ n step1, ns_swap]
  refine ns_ext K _ _ n (fun k _ => ?_)
  have inner : ∀ i, ns K (fun j => K.mul (K.mul (c i) (L i k)) (K.mul (D k) (K.mul (d j) (L j k)))) n
      = K.mul (K.mul (c i) (L i k)) (K.mul (D k) (ns K (fun j => K.mul (d j) (L j k)) n)) := by
    intro i
    rw [← ns_mul_l K (D k), ← ns_mul_l]
  rw [ns_ext K _ _ n (fun i _ => inner i)]
  have e2 : ns K (fun i => K.mul (K.mul (c i) (L i k)) (K.mul (D k) (ns K (fun j => K.mul (d j) (L j k)) n))) n
      = ns K (fun i => K.mul (K.mul (D k) (ns K (fun j => K.mul (d j) (L j k)) n)) (K.mul (c i) (L i k))) n :=
    ns_ext K _ _ n (fun i _ => by lib_ring)
  rw [e2, ns_mul_l]
  lib_ring

/-- the Kronecker form Σ_a Σ_b Σ_i Σ_j c_ia A_ij B_ab c_jb. -/
def kq (n m : Nat) (A B : Nat → Nat → R) (c : Nat → Nat → R) : R :=
  ns K (fun a => ns K (fun b => ns K (fun i => ns K (fun j =>
    K.mul (c i a) (K.mul (K.mul (A i j) (B a b)) (c j b))) n) n) m) m

theorem kq_split (n m : Nat) (A L B : Nat → Nat → R) (D : Nat → R)
    (hA : ∀ i j, i < n → j < n → A i j = ns K (fun k => K.mul (L i k) (K.mul (D k) (L j k))) n) (c : Nat → Nat → R) :
    kq K n m A B c = ns K (fun k => K.mul (D k) (qf K m B (fun a => ns K (fun i => K.mul (c i a) (L i k)) n))) n := by
  unfold kq qf
  have e1 : ∀ a b, ns K (fun i => ns K (fun j => K.mul (c i a) (K.mul (K.mul (A i j) (B a b)) (c j b))) n) n
      = ns K (fun k => K.mul (B a b) (K.mul (D k) (K.mul (ns K (fun i => K.mul (c i a) (L i k)) n)
          (ns K (fun j => K.mul (c j b) (L j k)) n)))) n := by
    intro a b
    have e : ns K (fun i => ns K (fun j => K.mul (c i a) (K.mul (K.mul (A i j) (B a b)) (c j b))) n) n
        = K.mul (B a b) (bf K n A (fun i => c i a) (fun j => c j b)) := by
      unfold bf
      rw [← ns_mul_l]
      refine ns_ext K _ _ n (fun i _ => ?_)
      rw [← ns_mul_l]
      exact ns_ext K _ _ n (fun j _ => by
        show K.mul (c i a) (K.mul (K.mul (A i j) (B a b)) (c j b)) = K.mul (B a b) (K.mul (c i a) (K.mul (A i j) (c j b)))
        lib_ring)
    rw [e, bf_ldl K n A L D hA, ← ns_mul_l]
  rw [ns_ext K _ _ m (fun a _ => ns_ext K _ _ m (fun b _ => e1 a b))]
  rw [ns_ext K _ _ m (fun a _ => ns_swap K _ n m), ns_swap]
  refine ns_ext K _ _ n (fun k _ => ?_)
  rw [← ns_mul_l]
  refine ns_ext K _ _ m (fun a _ => ?_)
  rw [← ns_mul_l]
  exact ns_ext K _ _ m (fun b _ => by
    show K.mul (B a b) (K.mul (D k) (K.mul (ns K (fun i => K.mul (c i a) (L i k)) n) (ns K (fun j => K.mul (c j b) (L j k)) n)))
      = K.mul (D k) (K.mul (ns K (fun i => K.mul (c i a) (L i k)) n) (K.mul (B a b) (ns K (fun i => K.mul (c i b) (L i k)) n)))
    lib_ring)

/-- **the Kronecker product of an LDL-certified form and a nonnegative form is nonnegative.** -/
theorem kron_nonneg (O : ORing K) (n m : Nat) (A L B : Nat → Nat → R) (D : Nat → R)
    (hA : ∀ i j, i < n → j < n → A i j = ns K (fun k => K.mul (L i k) (K.mul (D k) (L j k))) n)
    (hD : ∀ k, k < n → O.le K.zero (D k)) (hB : ∀ y : Nat → R, O.le K.zero (qf K m B y)) (c : Nat → Nat → R) :
    O.le K.zero (kq K n m A B c) := by
  rw [kq_split K n m A L B D hA c]
  exact ns_nonneg K O _ n (fun k hk => O.mul_nonneg _ _ (hD k hk) (hB _))

end LibKronPSD

#print axioms LibKronPSD.bf_ldl
#print axioms LibKronPSD.kq_split
#print axioms LibKronPSD.kron_nonneg

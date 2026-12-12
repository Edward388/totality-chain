/-
  lib/GramQf.lean — T46 shared library: Gram matrices with nonnegative weights give nonnegative forms (agent3
  T45C-g1: ∫ q² = cᵀ M c with M_ij = Σ_t w_t v_i(t) v_j(t) a moment/Gram matrix). Over an ordered commutative ring:
    gram_qf       M_ij = Σ_(t<T) v_i(t) w_t v_j(t)  ⇒  cᵀ M c = Σ_t w_t (Σ_i c_i v_i(t))²
    gram_nonneg   w_t ≥ 0  ⇒  cᵀ M c ≥ 0
  (Same algebra as lib/LDLForm.qf_ldl with a rectangular factor; proved directly here.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LDLForm

namespace LibGramQf
open DetChain LibRing YMChain LibLDLForm

variable {R : Type} (K : CRing R)

theorem gram_qf (n T : Nat) (M V : Nat → Nat → R) (w : Nat → R)
    (hM : ∀ i j, i < n → j < n → M i j = ns K (fun t => K.mul (V i t) (K.mul (w t) (V j t))) T) (c : Nat → R) :
    qf K n M c = ns K (fun t => K.mul (w t) (K.mul (ns K (fun i => K.mul (c i) (V i t)) n)
      (ns K (fun j => K.mul (c j) (V j t)) n))) T := by
  unfold qf
  have step1 : ∀ i, i < n → ns K (fun j => K.mul (c i) (K.mul (M i j) (c j))) n
      = ns K (fun t => ns K (fun j => K.mul (K.mul (c i) (V i t)) (K.mul (w t) (K.mul (c j) (V j t)))) n) T := by
    intro i hi
    refine Eq.trans (ns_ext K _ (fun j => ns K (fun t => K.mul (K.mul (c i) (V i t)) (K.mul (w t) (K.mul (c j) (V j t)))) T) n
      (fun j hj => ?_)) (ns_swap K _ T n)
    rw [hM i j hi hj]
    have e : ∀ X : R, K.mul (c i) (K.mul X (c j)) = K.mul (K.mul (c i) (c j)) X := fun X => by lib_ring
    rw [e, ← ns_mul_l]
    refine ns_ext K _ _ T (fun t _ => ?_)
    show K.mul (K.mul (c i) (c j)) (K.mul (V i t) (K.mul (w t) (V j t)))
      = K.mul (K.mul (c i) (V i t)) (K.mul (w t) (K.mul (c j) (V j t)))
    lib_ring
  rw [ns_ext K _ _ n step1, ns_swap]
  refine ns_ext K _ _ T (fun t _ => ?_)
  have inner : ∀ i, ns K (fun j => K.mul (K.mul (c i) (V i t)) (K.mul (w t) (K.mul (c j) (V j t)))) n
      = K.mul (K.mul (c i) (V i t)) (K.mul (w t) (ns K (fun j => K.mul (c j) (V j t)) n)) := by
    intro i
    rw [← ns_mul_l K (w t), ← ns_mul_l]
  rw [ns_ext K _ _ n (fun i _ => inner i)]
  have e2 : ns K (fun i => K.mul (K.mul (c i) (V i t)) (K.mul (w t) (ns K (fun j => K.mul (c j) (V j t)) n))) n
      = ns K (fun i => K.mul (K.mul (w t) (ns K (fun j => K.mul (c j) (V j t)) n)) (K.mul (c i) (V i t))) n :=
    ns_ext K _ _ n (fun i _ => by lib_ring)
  rw [e2, ns_mul_l]
  lib_ring

theorem gram_nonneg (O : ORing K) (n T : Nat) (M V : Nat → Nat → R) (w : Nat → R)
    (hM : ∀ i j, i < n → j < n → M i j = ns K (fun t => K.mul (V i t) (K.mul (w t) (V j t))) T)
    (hw : ∀ t, t < T → O.le K.zero (w t)) (c : Nat → R) : O.le K.zero (qf K n M c) := by
  rw [gram_qf K n T M V w hM c]
  exact ns_nonneg K O _ T (fun t ht => O.mul_nonneg _ _ (hw t ht) (sq_nn K O _))

end LibGramQf

#print axioms LibGramQf.gram_qf
#print axioms LibGramQf.gram_nonneg

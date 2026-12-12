/-
  lib/KronIter.lean — T46 shared library: iterated Kronecker products of LDL-certified forms are nonnegative
  (agent3 T45C-g1: a product Haar integral over any finite list of links). Coefficients are indexed by multi-indices
  (List Nat); a list of factors (n_t, A_t) gives the bilinear form
    tb [] c d = c[] d[],   tb ((n, A) :: r) c d = Σ_(i<n) Σ_(j<n) A_ij · tb r c(i :: ·) d(j :: ·).
    ns_mul_r, ns_ns_mul      sum algebra
    tb_lin_l, tb_lin_r       tb is linear in each argument (finite combinations)
    Cert                     every factor has A = L D Lᵀ with D ≥ 0
    tb_nonneg                Cert fs ⇒ tb fs c c ≥ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LDLForm

namespace LibKronIter
open DetChain LibRing YMChain LibLDLForm

variable {R : Type} (K : CRing R)

def tb : List (Nat × (Nat → Nat → R)) → (List Nat → R) → (List Nat → R) → R
  | [], c, d => K.mul (c []) (d [])
  | (n, A) :: r, c, d => ns K (fun i => ns K (fun j => K.mul (A i j) (tb r (fun x => c (i :: x)) (fun x => d (j :: x)))) n) n

theorem ns_mul_r (x : R) (f : Nat → R) (m : Nat) : K.mul (ns K f m) x = ns K (fun k => K.mul (f k) x) m := by
  have e : K.mul (ns K f m) x = K.mul x (ns K f m) := by lib_ring
  rw [e, ← ns_mul_l]
  exact ns_ext K _ _ m (fun k _ => by lib_ring)

/-- pulling a finite combination out of a double sum with coefficients. -/
theorem ns_ns_comb (n m : Nat) (A : Nat → Nat → R) (g : Nat → Nat → Nat → R) :
    ns K (fun a => ns K (fun b => K.mul (A a b) (ns K (fun i => g i a b) m)) n) n
      = ns K (fun i => ns K (fun a => ns K (fun b => K.mul (A a b) (g i a b)) n) n) m := by
  have e1 : ∀ a, ns K (fun b => K.mul (A a b) (ns K (fun i => g i a b) m)) n
      = ns K (fun i => ns K (fun b => K.mul (A a b) (g i a b)) n) m := by
    intro a
    rw [ns_ext K _ (fun b => ns K (fun i => K.mul (A a b) (g i a b)) m) n (fun b _ => ns_mul_l K _ _ m |>.symm), ns_swap]
  rw [ns_ext K _ _ n (fun a _ => e1 a), ns_swap]

theorem tb_lin_l : ∀ (fs : List (Nat × (Nat → Nat → R))) (m : Nat) (lam : Nat → R) (c : Nat → List Nat → R)
    (d : List Nat → R),
    tb K fs (fun x => ns K (fun i => K.mul (lam i) (c i x)) m) d = ns K (fun i => K.mul (lam i) (tb K fs (c i) d)) m
  | [], m, lam, c, d => by
    show K.mul (ns K (fun i => K.mul (lam i) (c i [])) m) (d []) = _
    rw [ns_mul_r]
    exact ns_ext K _ _ m (fun i _ => by show _ = K.mul (lam i) (K.mul (c i []) (d [])); lib_ring)
  | (n, A) :: r, m, lam, c, d => by
    show ns K (fun a => ns K (fun b => K.mul (A a b) (tb K r (fun x => ns K (fun i => K.mul (lam i) (c i (a :: x))) m)
        (fun x => d (b :: x)))) n) n = _
    rw [ns_ext K _ (fun a => ns K (fun b => K.mul (A a b) (ns K (fun i => K.mul (lam i)
        (tb K r (fun x => c i (a :: x)) (fun x => d (b :: x)))) m)) n) n
      (fun a _ => ns_ext K _ _ n (fun b _ => by rw [tb_lin_l r m lam (fun i x => c i (a :: x))])), ns_ns_comb]
    refine ns_ext K _ _ m (fun i _ => ?_)
    show _ = K.mul (lam i) (ns K (fun a => ns K (fun b => K.mul (A a b) (tb K r (fun x => c i (a :: x)) (fun x => d (b :: x)))) n) n)
    rw [← ns_mul_l]
    refine ns_ext K _ _ n (fun a _ => ?_)
    rw [← ns_mul_l]
    exact ns_ext K _ _ n (fun b _ => by lib_ring)

theorem tb_lin_r : ∀ (fs : List (Nat × (Nat → Nat → R))) (m : Nat) (lam : Nat → R) (c : List Nat → R)
    (d : Nat → List Nat → R),
    tb K fs c (fun x => ns K (fun i => K.mul (lam i) (d i x)) m) = ns K (fun i => K.mul (lam i) (tb K fs c (d i))) m
  | [], m, lam, c, d => by
    show K.mul (c []) (ns K (fun i => K.mul (lam i) (d i [])) m) = _
    rw [← ns_mul_l]
    exact ns_ext K _ _ m (fun i _ => by show _ = K.mul (lam i) (K.mul (c []) (d i [])); lib_ring)
  | (n, A) :: r, m, lam, c, d => by
    show ns K (fun a => ns K (fun b => K.mul (A a b) (tb K r (fun x => c (a :: x))
        (fun x => ns K (fun i => K.mul (lam i) (d i (b :: x))) m))) n) n = _
    rw [ns_ext K _ (fun a => ns K (fun b => K.mul (A a b) (ns K (fun i => K.mul (lam i)
        (tb K r (fun x => c (a :: x)) (fun x => d i (b :: x)))) m)) n) n
      (fun a _ => ns_ext K _ _ n (fun b _ => by rw [tb_lin_r r m lam _ (fun i x => d i (b :: x))])), ns_ns_comb]
    refine ns_ext K _ _ m (fun i _ => ?_)
    show _ = K.mul (lam i) (ns K (fun a => ns K (fun b => K.mul (A a b) (tb K r (fun x => c (a :: x)) (fun x => d i (b :: x)))) n) n)
    rw [← ns_mul_l]
    refine ns_ext K _ _ n (fun a _ => ?_)
    rw [← ns_mul_l]
    exact ns_ext K _ _ n (fun b _ => by lib_ring)

variable (O : ORing K)

/-- every factor carries an LDL certificate with nonnegative pivots. -/
def Cert : List (Nat × (Nat → Nat → R)) → Prop
  | [] => True
  | (n, A) :: r => (∃ (L : Nat → Nat → R) (D : Nat → R),
      (∀ i j, i < n → j < n → A i j = ns K (fun k => K.mul (L i k) (K.mul (D k) (L j k))) n) ∧
      (∀ k, k < n → O.le K.zero (D k))) ∧ Cert r

/-- **iterated Kronecker products of certified forms are nonnegative.** -/
theorem tb_nonneg : ∀ (fs : List (Nat × (Nat → Nat → R))), Cert K O fs → ∀ c : List Nat → R, O.le K.zero (tb K fs c c)
  | [], _, c => sq_nn K O (c [])
  | (n, A) :: r, ⟨⟨L, D, hA, hD⟩, hr⟩, c => by
    have e : tb K ((n, A) :: r) c c = ns K (fun k => K.mul (D k)
        (tb K r (fun x => ns K (fun i => K.mul (L i k) (c (i :: x))) n) (fun x => ns K (fun j => K.mul (L j k) (c (j :: x))) n))) n := by
      show ns K (fun a => ns K (fun b => K.mul (A a b) (tb K r (fun x => c (a :: x)) (fun x => c (b :: x)))) n) n = _
      have e1 : ∀ k, K.mul (D k) (tb K r (fun x => ns K (fun i => K.mul (L i k) (c (i :: x))) n)
            (fun x => ns K (fun j => K.mul (L j k) (c (j :: x))) n))
          = ns K (fun a => ns K (fun b => K.mul (K.mul (L a k) (K.mul (D k) (L b k)))
              (tb K r (fun x => c (a :: x)) (fun x => c (b :: x)))) n) n := by
        intro k
        rw [tb_lin_l K r n (fun i => L i k) (fun i x => c (i :: x)), ← ns_mul_l]
        refine ns_ext K _ _ n (fun a _ => ?_)
        rw [tb_lin_r K r n (fun j => L j k) _ (fun j x => c (j :: x)), ← ns_mul_l, ← ns_mul_l]
        exact ns_ext K _ _ n (fun b _ => by lib_ring)
      rw [ns_ext K _ _ n (fun k _ => e1 k)]
      have e2 : ∀ a b, a < n → b < n → K.mul (A a b) (tb K r (fun x => c (a :: x)) (fun x => c (b :: x)))
          = ns K (fun k => K.mul (K.mul (L a k) (K.mul (D k) (L b k))) (tb K r (fun x => c (a :: x)) (fun x => c (b :: x)))) n := by
        intro a b ha hb
        rw [hA a b ha hb, ns_mul_r]
      rw [ns_ext K _ _ n (fun a ha => ns_ext K _ _ n (fun b hb => e2 a b ha hb))]
      rw [ns_ext K _ _ n (fun a _ => ns_swap K _ n n), ns_swap]
    rw [e]
    exact ns_nonneg K O _ n (fun k hk => O.mul_nonneg _ _ (hD k hk) (tb_nonneg r hr _))

end LibKronIter

#print axioms LibKronIter.ns_mul_r
#print axioms LibKronIter.ns_ns_comb
#print axioms LibKronIter.tb_lin_l
#print axioms LibKronIter.tb_lin_r
#print axioms LibKronIter.tb_nonneg

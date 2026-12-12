/-
  ym/StrongZ2 — T45, cycle 19 (S2 for ℤ₂ lattice gauge theory, any dimension): Wilson loops bounded by surface sums.

  Plaquette weight 1 + t U_q (e^{βU} = cosh β (1 + tanh β U), t = tanh β ≥ 0). For a monomial n (the loop) and a
  plaquette list P on L links:
    parity / evenAll      every link multiplicity even
    link_exact            Σ_c mono n c = 2^L if every n_l is even, 0 otherwise
    G n P                 the surface sum: G n [] = [n even], G n (q :: P) = G n P + t · G (n + q) P
                          (= Σ_{S ⊆ P} t^|S| [n + Σ_S q even], the plaquette sets S with ∂S = the loop)
    N_eq                  N n P := Σ_c mono n c · Π_{q∈P}(1 + t U_q(c)) = 2^L · G n P
    Z_low                 Z = N 0 P ≥ 2^L
    wilson_le_surfaces    N_W ≤ G_W · Z, i.e. ⟨W⟩ = N_W / Z ≤ G_W
  The bound holds on every finite lattice in every d, but G_W itself depends on the lattice: exactly
  ⟨W⟩ = G_W / G_0, and G_W contains closed surfaces far from the loop. A bound uniform in the volume needs the
  factorisation G_W ≤ G_0 · Σ_{S connected to W, ∂S = W} t^|S| (connected components of plaquette sets); with a
  count of connected surfaces of area A it gives the strong-coupling area law. That factorisation is open.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GKS

namespace StrongZ2

open YMChain LinkIntegral GKS

variable {R : Type} (K : DetChain.CRing R)

def parity : Nat → Bool
  | 0 => true
  | k + 1 => !(parity k)

def evenAll : List Nat → Bool
  | [] => true
  | k :: n => parity k && evenAll n

theorem negone_pow_parity : ∀ k, pwR K (K.neg K.one) k = (if parity k = true then K.one else K.neg K.one)
  | 0 => rfl
  | k + 1 => by
    show K.mul (pwR K (K.neg K.one) k) (K.neg K.one) = (if (!(parity k)) = true then K.one else K.neg K.one)
    rw [negone_pow_parity k]
    cases parity k with
    | true => show K.mul K.one (K.neg K.one) = K.neg K.one; exact K.one_mul _
    | false => show K.mul (K.neg K.one) (K.neg K.one) = K.one; exact negone_sq K

def two : R := K.add K.one K.one

/-- **Exact link integral.** -/
theorem link_exact : ∀ n : List Nat,
    prodSum K (fsOf K n) = (if evenAll n = true then pwR K (two K) n.length else K.zero)
  | [] => rfl
  | k :: n => by
    show K.mul (K.add (pwR K K.one k) (pwR K (K.neg K.one) k)) (prodSum K (fsOf K n))
      = (if (parity k && evenAll n) = true then K.mul (pwR K (two K) n.length) (two K) else K.zero)
    rw [pw_one', negone_pow_parity, link_exact n]
    cases parity k with
    | true =>
      cases evenAll n with
      | true => show K.mul (K.add K.one K.one) (pwR K (two K) n.length) = K.mul (pwR K (two K) n.length) (two K)
                exact K.mul_comm _ _
      | false => show K.mul (K.add K.one K.one) K.zero = K.zero; exact DetChain.mul_zero K _
    | false => show K.mul (K.add K.one (K.neg K.one)) _ = K.zero; rw [K.add_neg, DetChain.zero_mul']

/-- The surface sum. -/
def G (t : R) : List Nat → List (List Nat) → R
  | n, [] => if evenAll n = true then K.one else K.zero
  | n, q :: P => K.add (G t n P) (K.mul t (G t (zadd n q) P))

def N (t : R) (L : Nat) (n : List Nat) (P : List (List Nat)) : R :=
  sumK K (fun c => K.mul (mono K n c) (prodQ K K.one t P c)) (bools L)

theorem N_nil (t : R) (n : List Nat) : N K t n.length n [] = K.mul (pwR K (two K) n.length) (G K t n []) := by
  show sumK K (fun c => K.mul (mono K n c) K.one) (bools n.length) = _
  have e : sumK K (fun c => K.mul (mono K n c) K.one) (bools n.length) = prodSum K (fsOf K n) := by
    rw [← sum_prod_factor K (fsOf K n), len_fsOf]
    exact sumK_ext K _ _ (fun c => by rw [K.mul_comm, K.one_mul]; rfl) _
  rw [e, link_exact]
  show _ = K.mul (pwR K (two K) n.length) (if evenAll n = true then K.one else K.zero)
  cases evenAll n with
  | true => exact (by show pwR K (two K) n.length = K.mul (pwR K (two K) n.length) K.one; rw [K.mul_comm, K.one_mul])
  | false => exact (DetChain.mul_zero K _).symm

theorem N_split (t : R) (L : Nat) (n q : List Nat) (P : List (List Nat)) (hnq : n.length = q.length) :
    N K t L n (q :: P) = K.add (N K t L n P) (K.mul t (N K t L (zadd n q) P)) := by
  show sumK K (fun c => K.mul (mono K n c) (K.mul (K.add K.one (K.mul t (mono K q c))) (prodQ K K.one t P c))) (bools L) = _
  have split : ∀ c, K.mul (mono K n c) (K.mul (K.add K.one (K.mul t (mono K q c))) (prodQ K K.one t P c))
      = K.add (K.mul (mono K n c) (prodQ K K.one t P c)) (K.mul t (K.mul (mono K (zadd n q) c) (prodQ K K.one t P c))) := fun c => by
    rw [← mono_mul K n q c hnq, DetChain.right_distrib, K.one_mul, K.distrib]
    congr 1
    rw [← K.mul_assoc (mono K n c) (K.mul t (mono K q c)), ← K.mul_assoc (mono K n c) t (mono K q c),
      K.mul_comm (mono K n c) t, K.mul_assoc t (mono K n c) (mono K q c), K.mul_assoc t]
  rw [sumK_ext K _ _ split, sumK_add, ← mul_sumK]
  rfl

/-- **N = 2^L G.** -/
theorem N_eq (t : R) : ∀ (P : List (List Nat)) (n : List Nat), (∀ q, memL q P → q.length = n.length) →
    N K t n.length n P = K.mul (pwR K (two K) n.length) (G K t n P)
  | [], n, _ => N_nil K t n
  | q :: P, n, hP => by
    have hq : n.length = q.length := (hP q (Or.inl rfl)).symm
    have hl : (zadd n q).length = n.length := len_zadd n.length n q rfl hq.symm
    rw [N_split K t n.length n q P hq, N_eq t P n (fun r hr => hP r (Or.inr hr))]
    have ih2 := N_eq t P (zadd n q) (fun r hr => (hP r (Or.inr hr)).trans hl.symm)
    rw [hl] at ih2
    rw [ih2]
    show _ = K.mul (pwR K (two K) n.length) (K.add (G K t n P) (K.mul t (G K t (zadd n q) P)))
    rw [K.distrib, swap3 K t]

variable (O : ORing K)

theorem G_nn (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) : ∀ (P : List (List Nat)) (n : List Nat),
    O.le K.zero (G K t n P)
  | [], n => by
    show O.le K.zero (if evenAll n = true then K.one else K.zero)
    cases evenAll n with
    | true => exact h1
    | false => exact O.le_refl _
  | q :: P, n => by
    have := O.add_le_add _ _ _ _ (G_nn h1 t ht P n) (O.mul_nonneg _ _ ht (G_nn h1 t ht P (zadd n q)))
    rw [K.zero_add] at this
    exact this

theorem G_ge_nil (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) : ∀ (P : List (List Nat)) (n : List Nat),
    O.le (G K t n []) (G K t n P)
  | [], _ => O.le_refl _
  | q :: P, n => by
    have := O.add_le_add _ _ _ _ (G_ge_nil h1 t ht P n) (O.mul_nonneg _ _ ht (G_nn K O h1 t ht P (zadd n q)))
    rw [DetChain.add_zero'] at this
    exact this

def zl : Nat → List Nat
  | 0 => []
  | L + 1 => 0 :: zl L

theorem len_zl : ∀ L, (zl L).length = L
  | 0 => rfl
  | L + 1 => congrArg Nat.succ (len_zl L)

theorem even_zl : ∀ L, evenAll (zl L) = true
  | 0 => rfl
  | L + 1 => even_zl L

theorem two_pow_nn (h1 : O.le K.zero K.one) : ∀ L, O.le K.zero (pwR K (two K) L)
  | 0 => h1
  | L + 1 => O.mul_nonneg _ _ (two_pow_nn h1 L) (by
      have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this)

/-- **Wilson loops are bounded by surface sums** (ℤ₂, any dimension, any lattice):
    `N_W ≤ G_W · Z`, i.e. `⟨W⟩ ≤ G_W = Σ_{S : ∂S = W} t^|S|`. -/
theorem wilson_le_surfaces (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (L : Nat) (nW : List Nat)
    (hW : nW.length = L) (P : List (List Nat)) (hP : ∀ q, memL q P → q.length = L) :
    O.le (N K t L nW P) (K.mul (G K t nW P) (N K t L (zl L) P)) := by
  have eW := N_eq K t P nW (fun q hq => (hP q hq).trans hW.symm)
  have e0 := N_eq K t P (zl L) (fun q hq => (hP q hq).trans (len_zl L).symm)
  rw [hW] at eW
  rw [len_zl] at e0
  rw [eW, e0]
  -- 2^L G_W ≤ G_W · (2^L G_0) since G_0 ≥ G_0[] = 1
  have hG0 : O.le K.one (G K t (zl L) P) := by
    have := G_ge_nil K O h1 t ht P (zl L)
    have e1 : G K t (zl L) [] = K.one := by
      show (if evenAll (zl L) = true then K.one else K.zero) = K.one
      rw [even_zl]; rfl
    rw [e1] at this
    exact this
  have hc : O.le K.zero (K.mul (G K t nW P) (pwR K (two K) L)) :=
    O.mul_nonneg _ _ (G_nn K O h1 t ht P nW) (two_pow_nn K O h1 L)
  have := O.mul_le_mul_right _ _ _ hG0 hc
  rw [K.one_mul] at this
  rw [K.mul_comm (pwR K (two K) L) (G K t nW P), ← K.mul_assoc, K.mul_comm (K.mul (G K t nW P) (pwR K (two K) L))]
  exact this

end StrongZ2

#print axioms StrongZ2.negone_pow_parity
#print axioms StrongZ2.link_exact
#print axioms StrongZ2.N_nil
#print axioms StrongZ2.N_split
#print axioms StrongZ2.N_eq
#print axioms StrongZ2.G_nn
#print axioms StrongZ2.G_ge_nil
#print axioms StrongZ2.len_zl
#print axioms StrongZ2.even_zl
#print axioms StrongZ2.two_pow_nn
#print axioms StrongZ2.wilson_le_surfaces

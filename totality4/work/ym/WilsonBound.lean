/-
  ym/WilsonBound — T45, cycle 21 (ℤ₂, any dimension): |⟨W⟩| ≤ 1 and Z > 0 on every finite lattice.

  Plaquette weight 1 + t U_q with 0 ≤ t ≤ 1 (t = tanh β). With N, mono, prodQ from StrongZ2/GKS:
    pm_mul, pm_pw, mono_pm   every monomial of link variables is ±1
    weight_nn, prodQ_nn      every Boltzmann weight Π_q (1 + t U_q) is ≥ 0
    mono_zl                  the empty loop has monomial 1
    wilson_le_one            N_W ≤ Z            (⟨W⟩ ≤ 1)
    wilson_ge_neg_one        −Z ≤ N_W           (⟨W⟩ ≥ −1)
  Read with StrongZ2.wilson_le_surfaces: ⟨W⟩ ≤ min(1, G_W). The surface bound is informative only when G_W < 1, i.e.
  for small t; the trivial bound 1 is the reflection-positivity-free normalisation of the observable.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.StrongZ2

namespace WilsonBound

open YMChain LinkIntegral GKS StrongZ2

variable {R : Type} (K : DetChain.CRing R)

def PM (x : R) : Prop := x = K.one ∨ x = K.neg K.one

theorem pm_mul (a b : R) (ha : PM K a) (hb : PM K b) : PM K (K.mul a b) := by
  cases ha with
  | inl h => rw [h, K.one_mul]; exact hb
  | inr h =>
    cases hb with
    | inl h' => rw [h, h', K.mul_comm, K.one_mul]; exact Or.inr rfl
    | inr h' => rw [h, h', negone_sq K]; exact Or.inl rfl

theorem pm_pw (x : R) (hx : PM K x) : ∀ k, PM K (pwR K x k)
  | 0 => Or.inl rfl
  | k + 1 => pm_mul K _ _ (pm_pw x hx k) hx

theorem pm_sgn (b : Bool) : PM K (sgn K b) := by
  cases b with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

theorem mono_pm : ∀ (n : List Nat) (c : List Bool), PM K (mono K n c)
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inl rfl
  | k :: n, b :: c => pm_mul K _ _ (pm_pw K _ (pm_sgn K b) k) (mono_pm n c)

theorem mono_zl : ∀ (L : Nat) (c : List Bool), mono K (zl L) c = K.one
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | L + 1, _ :: c => by
    show K.mul K.one (mono K (zl L) c) = K.one
    rw [K.one_mul, mono_zl L c]

variable (O : ORing K)

theorem neg_nonpos (a : R) (ha : O.le K.zero a) : O.le (K.neg a) K.zero := by
  have := O.add_le_add _ _ _ _ ha (O.le_refl (K.neg a))
  rw [K.zero_add, K.add_neg] at this
  exact this

theorem pm_le_one (h1 : O.le K.zero K.one) (x : R) (hx : PM K x) : O.le x K.one := by
  cases hx with
  | inl h => rw [h]; exact O.le_refl _
  | inr h => rw [h]; exact O.le_trans _ _ _ (neg_nonpos K O _ h1) h1

theorem neg_one_le_pm (h1 : O.le K.zero K.one) (x : R) (hx : PM K x) : O.le (K.neg K.one) x := by
  cases hx with
  | inl h => rw [h]; exact O.le_trans _ _ _ (neg_nonpos K O _ h1) h1
  | inr h => rw [h]; exact O.le_refl _

theorem weight_nn (h1 : O.le K.zero K.one) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (u : R)
    (hu : PM K u) : O.le K.zero (K.add K.one (K.mul t u)) := by
  cases hu with
  | inl h =>
    rw [h, K.mul_comm, K.one_mul]
    have := O.add_le_add _ _ _ _ h1 ht0
    rw [K.zero_add] at this
    exact this
  | inr h =>
    rw [h, mul_neg_r K, K.mul_comm, K.one_mul]
    have := O.add_le_add _ _ _ _ ht1 (O.le_refl (K.neg t))
    rw [K.add_neg] at this
    exact this

theorem prodQ_nn (h1 : O.le K.zero K.one) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (c : List Bool) :
    ∀ P : List (List Nat), O.le K.zero (prodQ K K.one t P c)
  | [] => h1
  | q :: P => O.mul_nonneg _ _ (weight_nn K O h1 t ht0 ht1 _ (mono_pm K q c)) (prodQ_nn h1 t ht0 ht1 c P)

theorem sumK_le' {A : Type} (f g : A → R) (h : ∀ a, O.le (f a) (g a)) :
    ∀ l : List A, O.le (sumK K f l) (sumK K g l)
  | [] => O.le_refl _
  | a :: l => O.add_le_add _ _ _ _ (h a) (sumK_le' f g h l)

theorem sumK_neg {A : Type} (f : A → R) : ∀ l : List A, sumK K (fun a => K.neg (f a)) l = K.neg (sumK K f l)
  | [] => DetChain.neg_unique K _ _ (K.zero_add K.zero)
  | a :: l => by
    show K.add (K.neg (f a)) (sumK K (fun a => K.neg (f a)) l) = K.neg (K.add (f a) (sumK K f l))
    rw [sumK_neg f l]
    apply DetChain.neg_unique
    rw [DetChain.add_mid4, DetChain.add_neg', DetChain.add_neg', K.zero_add]

/-- **⟨W⟩ ≤ 1.** -/
theorem wilson_le_one (h1 : O.le K.zero K.one) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (L : Nat)
    (nW : List Nat) (P : List (List Nat)) : O.le (N K t L nW P) (N K t L (zl L) P) :=
  sumK_le' K O _ _ (fun c => by
    show O.le (K.mul (mono K nW c) (prodQ K K.one t P c)) (K.mul (mono K (zl L) c) (prodQ K K.one t P c))
    rw [mono_zl K L c]
    exact O.mul_le_mul_right _ _ _ (pm_le_one K O h1 _ (mono_pm K nW c)) (prodQ_nn K O h1 t ht0 ht1 c P)) _

/-- **⟨W⟩ ≥ −1.** -/
theorem wilson_ge_neg_one (h1 : O.le K.zero K.one) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (L : Nat)
    (nW : List Nat) (P : List (List Nat)) : O.le (K.neg (N K t L (zl L) P)) (N K t L nW P) := by
  show O.le (K.neg (sumK K (fun c => K.mul (mono K (zl L) c) (prodQ K K.one t P c)) (bools L))) (N K t L nW P)
  rw [← sumK_neg K]
  exact sumK_le' K O _ _ (fun c => by
    show O.le (K.neg (K.mul (mono K (zl L) c) (prodQ K K.one t P c))) (K.mul (mono K nW c) (prodQ K K.one t P c))
    rw [mono_zl K L c, ← DetChain.neg_mul_left]
    exact O.mul_le_mul_right _ _ _ (neg_one_le_pm K O h1 _ (mono_pm K nW c)) (prodQ_nn K O h1 t ht0 ht1 c P)) _

end WilsonBound

#print axioms WilsonBound.pm_mul
#print axioms WilsonBound.pm_pw
#print axioms WilsonBound.pm_sgn
#print axioms WilsonBound.mono_pm
#print axioms WilsonBound.mono_zl
#print axioms WilsonBound.neg_nonpos
#print axioms WilsonBound.pm_le_one
#print axioms WilsonBound.neg_one_le_pm
#print axioms WilsonBound.weight_nn
#print axioms WilsonBound.prodQ_nn
#print axioms WilsonBound.sumK_le'
#print axioms WilsonBound.sumK_neg
#print axioms WilsonBound.wilson_le_one
#print axioms WilsonBound.wilson_ge_neg_one

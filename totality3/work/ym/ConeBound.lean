/-
  ym/ConeBound — T45, b1q step 5: the product bound on the positive cone.

  A class weight p = Σ_j a_j χ_j (coefficient list a, entries a_j = d_j × normalised coefficient) lies in the cone
  Cone(r) when 0 ≤ a_j ≤ (j+1)·r^{4j}. For p, q in Cone(r) the character coefficients of the product
  (Fusion: c_n = Σ_{j,k} a_j b_k cg(j,k,n)) satisfy
    term_le        (j+1)(k+1) r^{4j} r^{4k} cg(j,k,n) ≤ r^{3n} · (j+1) r^j · (k+1) r^k      (cg = 0 unless n ≤ j+k)
    prod_bound     c_n(pq) ≤ r^{3n} · S_a · S_b,   S = Σ_j (j+1) r^j
    S_le_two       S ≤ 2 for 0 ≤ r ≤ ¼
    cone_product   c_n(pq) ≤ 4 r^{3n}
  So multiplying two weights of Cone(r) gives coefficients ≤ 4 r^{3n}: the exponent loses only a factor ¾ per product;
  after the two products of a 4D Migdal step (exponent (¾)²) the decimation power 4 gives exponent 9/4 > 1 —
  the strong-coupling contraction of the Migdal map on all positive-type weights (measured in NUMERIC_B1Q_CONE).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Fusion

namespace ConeBound

open YMChain LinkIntegral SU2Haar SU2Char Fusion

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- cone condition at offset m -/
def Bd (r : R) : Nat → List R → Prop
  | _, [] => True
  | m, c :: a => (O.le K.zero c ∧ O.le c (K.mul (cN K (m + 1)) (pwR K r (4 * m)))) ∧ Bd r (m + 1) a

/-- `Sm f m L = Σ_{i<L} f(m+i)` -/
def Sm (f : Nat → R) : Nat → Nat → R
  | _, 0 => K.zero
  | m, L + 1 => K.add (f m) (Sm f (m + 1) L)

theorem dot_le (r : R) (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) : ∀ (m : Nat) (a : List R), Bd K O r m a →
    O.le (dot K m a f) (Sm K (fun j => K.mul (K.mul (cN K (j + 1)) (pwR K r (4 * j))) (f j)) m a.length)
  | _, [], _ => O.le_refl _
  | m, c :: a, h => O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ _ h.1.2 (hf m)) (dot_le r f hf (m + 1) a h.2)

theorem dot_nn (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) : ∀ (m : Nat) (a : List R),
    (∀ x, memL x a → O.le K.zero x) → O.le K.zero (dot K m a f)
  | _, [], _ => O.le_refl _
  | m, c :: a, h => by
    have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (h c (Or.inl rfl)) (hf m)) (dot_nn f hf (m + 1) a (fun x hx => h x (Or.inr hx)))
    rw [K.zero_add] at this; exact this

theorem Bd_nn (r : R) : ∀ (m : Nat) (a : List R), Bd K O r m a → ∀ x, memL x a → O.le K.zero x
  | _, [], _, _, h => h.elim
  | m, c :: a, h, x, hx => by
    cases hx with
    | inl e => rw [e]; exact h.1.1
    | inr hx => exact Bd_nn r (m + 1) a h.2 x hx

theorem Sm_le (f g : Nat → R) (h : ∀ j, O.le (f j) (g j)) : ∀ m L, O.le (Sm K f m L) (Sm K g m L)
  | _, 0 => O.le_refl _
  | m, L + 1 => O.add_le_add _ _ _ _ (h m) (Sm_le f g h (m + 1) L)

theorem Sm_nn (f : Nat → R) (h : ∀ j, O.le K.zero (f j)) : ∀ m L, O.le K.zero (Sm K f m L)
  | _, 0 => O.le_refl _
  | m, L + 1 => by
    have := O.add_le_add _ _ _ _ (h m) (Sm_nn f h (m + 1) L); rw [K.zero_add] at this; exact this

theorem Sm_smul (c : R) (f : Nat → R) : ∀ m L, Sm K (fun j => K.mul c (f j)) m L = K.mul c (Sm K f m L)
  | _, 0 => by show K.zero = K.mul c K.zero; rw [DetChain.mul_zero]
  | m, L + 1 => by
    show K.add (K.mul c (f m)) (Sm K _ (m + 1) L) = K.mul c (K.add (f m) (Sm K f (m + 1) L))
    rw [Sm_smul c f (m + 1) L, K.distrib]

theorem Sm_mul_r (f : Nat → R) (d : R) : ∀ m L, Sm K (fun j => K.mul (f j) d) m L = K.mul (Sm K f m L) d
  | _, 0 => by show K.zero = K.mul K.zero d; rw [K.mul_comm, DetChain.mul_zero]
  | m, L + 1 => by
    show K.add (K.mul (f m) d) (Sm K _ (m + 1) L) = K.mul (K.add (f m) (Sm K f (m + 1) L)) d
    rw [Sm_mul_r f d (m + 1) L, DetChain.right_distrib]

theorem pw_anti (h1 : O.le K.zero K.one) (r : R) (hr0 : O.le K.zero r) (hr1 : O.le r K.one) (a b : Nat) (h : b ≤ a) :
    O.le (pwR K r a) (pwR K r b) := by
  obtain ⟨c, e⟩ := Nat.le.dest h
  rw [← e, GKS.pwR_add]
  have p := SU2Strong4D.pw_mono K O h1 r K.one hr0 hr1 c
  rw [SU2Strong4D.pw_one] at p
  have := O.mul_le_mul_right _ _ _ p (AreaLower.pw_nn K O r hr0 h1 b)
  rw [K.one_mul, K.mul_comm] at this; exact this

/-- **Termwise bound.** -/
theorem term_le (h1 : O.le K.zero K.one) (r : R) (hr0 : O.le K.zero r) (hr1 : O.le r K.one) (j k n : Nat) :
    O.le (K.mul (K.mul (pwR K r (4 * j)) (pwR K r (4 * k))) (cN K (cg j k n)))
      (K.mul (pwR K r (3 * n)) (K.mul (pwR K r j) (pwR K r k))) := by
  have hR : O.le K.zero (K.mul (pwR K r (3 * n)) (K.mul (pwR K r j) (pwR K r k))) :=
    O.mul_nonneg _ _ (AreaLower.pw_nn K O r hr0 h1 _) (O.mul_nonneg _ _ (AreaLower.pw_nn K O r hr0 h1 _) (AreaLower.pw_nn K O r hr0 h1 _))
  cases Nat.lt_or_ge (j + k) n with
  | inl hlt =>
    rw [cg_top j k n hlt]
    show O.le (K.mul _ K.zero) _
    rw [DetChain.mul_zero]; exact hR
  | inr hge =>
    have c1 : O.le (cN K (cg j k n)) K.one := by
      have := SU2CharExp.cN_mono K O h1 _ 1 (cg_le_one j k n); rw [SU2CharExp.cN_one] at this; exact this
    have e : K.mul (pwR K r (4 * j)) (pwR K r (4 * k)) = K.mul (pwR K r (3 * (j + k))) (K.mul (pwR K r j) (pwR K r k)) := by
      have e1 : 4 * j = 3 * j + j := by lib_nat
      have e2 : 4 * k = 3 * k + k := by lib_nat
      have e3 : 3 * (j + k) = 3 * j + 3 * k := by lib_nat
      rw [e1, e2, e3, GKS.pwR_add, GKS.pwR_add, GKS.pwR_add]; lib_ring
    have a := pw_anti K O h1 r hr0 hr1 (3 * (j + k)) (3 * n) (by
      have := Nat.mul_le_mul_left 3 hge; exact this)
    have pp : O.le K.zero (K.mul (pwR K r j) (pwR K r k)) := O.mul_nonneg _ _ (AreaLower.pw_nn K O r hr0 h1 _) (AreaLower.pw_nn K O r hr0 h1 _)
    have b := O.mul_le_mul_right _ _ _ a pp
    have lhs0 : O.le K.zero (K.mul (pwR K r (4 * j)) (pwR K r (4 * k))) :=
      O.mul_nonneg _ _ (AreaLower.pw_nn K O r hr0 h1 _) (AreaLower.pw_nn K O r hr0 h1 _)
    have c := O.mul_le_mul_right _ _ _ c1 lhs0
    rw [K.one_mul, K.mul_comm (cN K _)] at c
    rw [e] at c
    rw [e]
    exact O.le_trans _ _ _ c b

theorem dot_mono (f g : Nat → R) (h : ∀ j, O.le (f j) (g j)) : ∀ (m : Nat) (a : List R),
    (∀ x, memL x a → O.le K.zero x) → O.le (dot K m a f) (dot K m a g)
  | _, [], _ => O.le_refl _
  | m, c :: a, ha => O.add_le_add _ _ _ _
      (by have := O.mul_le_mul_right _ _ _ (h m) (ha c (Or.inl rfl)); rw [K.mul_comm _ c, K.mul_comm _ c] at this; exact this)
      (dot_mono f g h (m + 1) a (fun x hx => ha x (Or.inr hx)))

/-- **Product bound on the cone.** -/
theorem prod_bound (h1 : O.le K.zero K.one) (r : R) (hr0 : O.le K.zero r) (hr1 : O.le r K.one) (n : Nat)
    (a b : List R) (ha : Bd K O r 0 a) (hb : Bd K O r 0 b) :
    let u : Nat → R := fun j => K.mul (cN K (j + 1)) (pwR K r j)
    O.le (dot K 0 a (fun j => dot K 0 b (fun k => cN K (cg j k n))))
      (K.mul (pwR K r (3 * n)) (K.mul (Sm K u 0 a.length) (Sm K u 0 b.length))) := by
  intro u
  let w : Nat → R := fun j => K.mul (cN K (j + 1)) (pwR K r (4 * j))
  have cgnn : ∀ j k, O.le K.zero (cN K (cg j k n)) := fun j k => SU2CharExp.cN_nn K O h1 _
  have unn : ∀ j, O.le K.zero (u j) := fun j => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O r hr0 h1 _)
  have wnn : ∀ j, O.le K.zero (w j) := fun j => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O r hr0 h1 _)
  let Sb : Nat → R := fun j => Sm K (fun k => K.mul (w k) (cN K (cg j k n))) 0 b.length
  have Sbnn : ∀ j, O.le K.zero (Sb j) := fun j => Sm_nn K O _ (fun k => O.mul_nonneg _ _ (wnn k) (cgnn j k)) 0 _
  -- inner and outer majorants
  have s1 := dot_mono K O _ Sb (fun j => dot_le K O r _ (cgnn j) 0 b hb) 0 a (Bd_nn K O r 0 a ha)
  have s2 := dot_le K O r Sb Sbnn 0 a ha
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 ?_)
  -- termwise: w_j (w_k cg) ≤ r^{3n} u_j u_k
  have tw : ∀ j, O.le (K.mul (w j) (Sb j)) (K.mul (pwR K r (3 * n)) (K.mul (u j) (Sm K u 0 b.length))) := by
    intro j
    rw [← Sm_smul]
    have e : K.mul (pwR K r (3 * n)) (K.mul (u j) (Sm K u 0 b.length))
        = Sm K (fun k => K.mul (pwR K r (3 * n)) (K.mul (u j) (u k))) 0 b.length := by
      rw [← Sm_smul, ← Sm_smul]
    rw [e]
    refine Sm_le K O _ _ (fun k => ?_) 0 _
    have t := term_le K O h1 r hr0 hr1 j k n
    have cc : O.le K.zero (K.mul (cN K (j + 1)) (cN K (k + 1))) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (SU2CharExp.cN_nn K O h1 _)
    have t2 := O.mul_le_mul_right _ _ _ t cc
    have eL : K.mul (K.mul (K.mul (pwR K r (4 * j)) (pwR K r (4 * k))) (cN K (cg j k n))) (K.mul (cN K (j + 1)) (cN K (k + 1)))
        = K.mul (w j) (K.mul (w k) (cN K (cg j k n))) := by show _ = K.mul (K.mul _ _) (K.mul (K.mul _ _) _); lib_ring
    have eR : K.mul (K.mul (pwR K r (3 * n)) (K.mul (pwR K r j) (pwR K r k))) (K.mul (cN K (j + 1)) (cN K (k + 1)))
        = K.mul (pwR K r (3 * n)) (K.mul (u j) (u k)) := by show _ = K.mul _ (K.mul (K.mul _ _) (K.mul _ _)); lib_ring
    rw [eL, eR] at t2; exact t2
  have s3 := Sm_le K O _ _ tw 0 a.length
  have e : Sm K (fun j => K.mul (pwR K r (3 * n)) (K.mul (u j) (Sm K u 0 b.length))) 0 a.length
      = K.mul (pwR K r (3 * n)) (K.mul (Sm K u 0 a.length) (Sm K u 0 b.length)) := by
    rw [Sm_smul, Sm_mul_r]
  rw [e] at s3; exact s3

theorem cN_le_pow2 (h1 : O.le K.zero K.one) : ∀ j, O.le (cN K (j + 1)) (pwR K (SU2Strong4D.two K) j)
  | 0 => by rw [SU2CharExp.cN_one]; exact O.le_refl _
  | j + 1 => by
    have ih := cN_le_pow2 h1 j
    have g := SU2Strong4D.pw_ge_one K O h1 (SU2Strong4D.two K)
      (by have := O.add_le_add _ _ _ _ (O.le_refl K.one) h1; rw [DetChain.add_zero'] at this; exact this) j
    have s := O.add_le_add _ _ _ _ g ih
    show O.le (K.add K.one (cN K (j + 1))) (K.mul (pwR K (SU2Strong4D.two K) j) (K.add K.one K.one))
    have e : K.mul (pwR K (SU2Strong4D.two K) j) (K.add K.one K.one)
        = K.add (pwR K (SU2Strong4D.two K) j) (pwR K (SU2Strong4D.two K) j) := by lib_ring
    rw [e]; exact s

/-- geometric: Σ_{i<L} x^{m+i} ≤ 2 x^m for 0 ≤ x ≤ ½ -/
theorem Sm_geom (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx : O.le (K.add x x) K.one) :
    ∀ L m, O.le (Sm K (fun j => pwR K x j) m L) (K.add (pwR K x m) (pwR K x m))
  | 0, m => by
    have p := AreaLower.pw_nn K O x hx0 h1 m
    have := O.add_le_add _ _ _ _ p p; rw [K.zero_add] at this; exact this
  | L + 1, m => by
    have ih := Sm_geom h1 x hx0 hx L (m + 1)
    show O.le (K.add (pwR K x m) (Sm K _ (m + 1) L)) _
    refine O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl _) ih) (O.add_le_add _ _ _ _ (O.le_refl _) ?_)
    show O.le (K.add (K.mul (pwR K x m) x) (K.mul (pwR K x m) x)) (pwR K x m)
    have := O.mul_le_mul_right _ _ _ hx (AreaLower.pw_nn K O x hx0 h1 m)
    rw [DetChain.right_distrib, K.one_mul, K.mul_comm x] at this; exact this

/-- **S ≤ 2 for 0 ≤ r ≤ ¼.** -/
theorem S_le_two (h1 : O.le K.zero K.one) (r : R) (hr0 : O.le K.zero r)
    (hr : O.le (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) r) K.one) (L : Nat) :
    O.le (Sm K (fun j => K.mul (cN K (j + 1)) (pwR K r j)) 0 L) (SU2Strong4D.two K) := by
  let x := K.mul (SU2Strong4D.two K) r
  have t0 : O.le K.zero (SU2Strong4D.two K) := by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have hx0 : O.le K.zero x := O.mul_nonneg _ _ t0 hr0
  have hx : O.le (K.add x x) K.one := by
    have e : K.add x x = K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) r := by
      show K.add (K.mul (K.add K.one K.one) r) (K.mul (K.add K.one K.one) r) = K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) r
      lib_ring
    rw [e]; exact hr
  have m := Sm_le K O (fun j => K.mul (cN K (j + 1)) (pwR K r j)) (fun j => pwR K x j) (fun j => by
    have c := cN_le_pow2 K O h1 j
    have := O.mul_le_mul_right _ _ _ c (AreaLower.pw_nn K O r hr0 h1 j)
    rw [← GKS2.pwR_mul] at this; exact this) 0 L
  have g := Sm_geom K O h1 x hx0 hx L 0
  exact O.le_trans _ _ _ m g

/-- **The cone product bound:** for p, q in Cone(r), r ≤ ¼: every character coefficient of pq is ≤ 4 r^{3n}. -/
theorem cone_product (h1 : O.le K.zero K.one) (r : R) (hr0 : O.le K.zero r)
    (hr : O.le (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) r) K.one) (n : Nat)
    (a b : List R) (ha : Bd K O r 0 a) (hb : Bd K O r 0 b) :
    O.le (dot K 0 a (fun j => dot K 0 b (fun k => cN K (cg j k n))))
      (K.mul (pwR K r (3 * n)) (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K))) := by
  have t0 : O.le K.zero (SU2Strong4D.two K) := by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have hr1 : O.le r K.one := by
    have g : O.le r (K.mul (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) r) := by
      have t1 : O.le K.one (SU2Strong4D.two K) := by
        have := O.add_le_add _ _ _ _ (O.le_refl K.one) h1; rw [DetChain.add_zero'] at this; exact this
      have f : O.le K.one (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) := by
        have := O.mul_le_mul_right _ _ _ t1 t0; rw [K.one_mul] at this; exact O.le_trans _ _ _ t1 this
      have := O.mul_le_mul_right _ _ _ f hr0; rw [K.one_mul] at this; exact this
    exact O.le_trans _ _ _ g hr
  have pb := prod_bound K O h1 r hr0 hr1 n a b ha hb
  refine O.le_trans _ _ _ pb ?_
  have sa := S_le_two K O h1 r hr0 hr a.length
  have sb := S_le_two K O h1 r hr0 hr b.length
  have sbn := Sm_nn K O (fun j => K.mul (cN K (j + 1)) (pwR K r j)) (fun j => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O r hr0 h1 j)) 0 b.length
  have m1 := O.mul_le_mul_right _ _ _ sa sbn
  have m2 := O.mul_le_mul_right _ _ _ sb t0
  rw [K.mul_comm _ (SU2Strong4D.two K), K.mul_comm _ (SU2Strong4D.two K)] at m2
  have m := O.le_trans _ _ _ m1 m2
  have p := O.mul_le_mul_right _ _ _ m (AreaLower.pw_nn K O r hr0 h1 (3 * n))
  rw [K.mul_comm _ (pwR K r _), K.mul_comm _ (pwR K r _)] at p
  exact p



end ConeBound

#print axioms ConeBound.dot_le
#print axioms ConeBound.term_le
#print axioms ConeBound.prod_bound
#print axioms ConeBound.S_le_two
#print axioms ConeBound.cone_product

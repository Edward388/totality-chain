/-
  ym/ConeGap — T45, G3: a weight in the cone gives the small-activity input of the strong-coupling gap (GapZd).
  For coefficients a_m, a_{m+1}, … in Cone(r) (0 ≤ a_n ≤ (n+1) r^{4n}) and functions χ_n with |χ_n| ≤ n+1
  (SU(2) characters), f = Σ a_n χ_n satisfies −ε ≤ f ≤ ε with ε = 2·(4r⁴)^m, whenever 2·4r⁴ ≤ 1.
  With r = 1/16 and m = 1: ε = 2⁻¹³. Lean 4 core only, no axioms.
-/
import ym.ConeBound
import ym.MigdalCone

namespace ConeGap

open YMChain LinkIntegral SU2Char ConeBound

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem neg_add (x y : R) : K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
  apply Eq.symm
  apply DetChain.neg_unique
  rw [DetChain.add_mid4, DetChain.add_neg', DetChain.add_neg', K.zero_add]

theorem neg_le (a b : R) (h : O.le a b) : O.le (K.neg b) (K.neg a) := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.add (K.neg a) (K.neg b)))
  have e1 : K.add a (K.add (K.neg a) (K.neg b)) = K.neg b := by
    rw [← K.add_assoc, K.add_comm a, DetChain.add_neg', K.zero_add]
  have e2 : K.add b (K.add (K.neg a) (K.neg b)) = K.neg a := by
    rw [K.add_comm (K.neg a), ← K.add_assoc, K.add_comm b, DetChain.add_neg', K.zero_add]
  rw [e1, e2] at this; exact this

/-- |Σ a_n χ_n| ≤ Σ a_n g_n for a_n ≥ 0 and |χ_n| ≤ g_n. -/
theorem dot_abs (g : Nat → R) (χ : Nat → R) (hχ : ∀ j, O.le (K.neg (g j)) (χ j) ∧ O.le (χ j) (g j)) :
    ∀ (m : Nat) (a : List R), (∀ x, memL x a → O.le K.zero x) →
      O.le (K.neg (SU2Char.dot K m a g)) (SU2Char.dot K m a χ) ∧ O.le (SU2Char.dot K m a χ) (SU2Char.dot K m a g)
  | _, [], _ => by
    refine ⟨?_, O.le_refl _⟩
    show O.le (K.neg K.zero) K.zero
    have e : K.neg K.zero = K.zero := by
      have := DetChain.add_neg' K K.zero; rw [DetChain.add_zero'] at this; exact this
    rw [e]; exact O.le_refl _
  | m, c :: a, h => by
    have hc : O.le K.zero c := h c (Or.inl rfl)
    obtain ⟨l, u⟩ := dot_abs g χ hχ (m + 1) a (fun x hx => h x (Or.inr hx))
    have l1 := O.mul_le_mul_right _ _ c (hχ m).1 hc
    have u1 := O.mul_le_mul_right _ _ c (hχ m).2 hc
    rw [DetChain.neg_mul_left] at l1
    constructor
    · show O.le (K.neg (K.add (K.mul c (g m)) (SU2Char.dot K (m + 1) a g))) (K.add (K.mul c (χ m)) (SU2Char.dot K (m + 1) a χ))
      rw [neg_add, K.mul_comm c, K.mul_comm c]
      exact O.add_le_add _ _ _ _ l1 l
    · show O.le (K.add (K.mul c (χ m)) (SU2Char.dot K (m + 1) a χ)) (K.add (K.mul c (g m)) (SU2Char.dot K (m + 1) a g))
      rw [K.mul_comm c, K.mul_comm c]
      exact O.add_le_add _ _ _ _ u1 u

theorem le_mul_both (a b c d : R) (hb : O.le K.zero b) (hc : O.le K.zero c) (h1 : O.le a b) (h2 : O.le c d) :
    O.le (K.mul a c) (K.mul b d) := by
  have s1 := O.mul_le_mul_right _ _ c h1 hc
  have s2 := O.mul_le_mul_right _ _ b h2 hb
  rw [K.mul_comm d, K.mul_comm c b] at s2
  exact O.le_trans _ _ _ s1 s2

/-- **Cone(r) ⇒ Σ (n+1) a_n ≤ 2 x^m, x = 4 r⁴, for 2x ≤ 1.** -/
theorem eps_bound (h1 : O.le K.zero K.one) (r x : R) (hr0 : O.le K.zero r)
    (hx : K.mul (MigdalCone.four K) (pwR K r 4) = x) (hxx : O.le (K.add x x) K.one)
    (m : Nat) (a : List R) (ha : Bd K O r m a) :
    O.le (SU2Char.dot K m a (fun j => cN K (j + 1))) (K.add (pwR K x m) (pwR K x m)) := by
  have hcn : ∀ j, O.le K.zero (cN K (j + 1)) := fun j => SU2CharExp.cN_nn K O h1 _
  have d := dot_le K O r (fun j => cN K (j + 1)) hcn m a ha
  have two0 : O.le K.zero (SU2Strong4D.two K) := by
    have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
  have hx0 : O.le K.zero x := by
    rw [← hx]
    exact O.mul_nonneg _ _ (O.mul_nonneg _ _ two0 two0) (AreaLower.pw_nn K O r hr0 h1 4)
  have term : ∀ j, O.le (K.mul (K.mul (cN K (j + 1)) (pwR K r (4 * j))) (cN K (j + 1))) (pwR K x j) := by
    intro j
    have p2 := AreaLower.pw_nn K O (SU2Strong4D.two K) two0 h1 j
    have pr := AreaLower.pw_nn K O r hr0 h1 (4 * j)
    have a1 := le_mul_both K O _ _ _ _ (O.mul_nonneg _ _ p2 pr) (hcn j)
      (O.mul_le_mul_right _ _ _ (cN_le_pow2 K O h1 j) pr) (cN_le_pow2 K O h1 j)
    have e : K.mul (K.mul (pwR K (SU2Strong4D.two K) j) (pwR K r (4 * j))) (pwR K (SU2Strong4D.two K) j) = pwR K x j := by
      rw [← hx, GKS2.pwR_mul]
      show _ = K.mul (pwR K (K.mul (SU2Strong4D.two K) (SU2Strong4D.two K)) j) (pwR K (pwR K r 4) j)
      rw [GKS2.pwR_mul, AreaG.pw_exp_mul]
      show K.mul (K.mul (pwR K (SU2Strong4D.two K) j) (pwR K (pwR K r 4) j)) (pwR K (SU2Strong4D.two K) j)
        = K.mul (K.mul (pwR K (SU2Strong4D.two K) j) (pwR K (SU2Strong4D.two K) j)) (pwR K (pwR K r 4) j)
      rw [K.mul_assoc, K.mul_comm (pwR K (pwR K r 4) j), ← K.mul_assoc]
    rw [e] at a1; exact a1
  have s := Sm_le K O _ (fun j => pwR K x j) term m a.length
  have g := Sm_geom K O h1 x hx0 hxx a.length m
  exact O.le_trans _ _ _ d (O.le_trans _ _ _ s g)

/-- **Small activity from the cone:** f = Σ_{n ≥ m} a_n χ_n with a ∈ Cone(r), |χ_n| ≤ n+1 obeys |f| ≤ 2 (4r⁴)^m. -/
theorem activity (h1 : O.le K.zero K.one) (r x : R) (hr0 : O.le K.zero r)
    (hx : K.mul (MigdalCone.four K) (pwR K r 4) = x) (hxx : O.le (K.add x x) K.one)
    (m : Nat) (a : List R) (ha : Bd K O r m a) (χ : Nat → R)
    (hχ : ∀ j, O.le (K.neg (cN K (j + 1))) (χ j) ∧ O.le (χ j) (cN K (j + 1))) :
    O.le (K.neg (K.add (pwR K x m) (pwR K x m))) (SU2Char.dot K m a χ) ∧
      O.le (SU2Char.dot K m a χ) (K.add (pwR K x m) (pwR K x m)) := by
  have e := eps_bound K O h1 r x hr0 hx hxx m a ha
  obtain ⟨l, u⟩ := dot_abs K O (fun j => cN K (j + 1)) χ hχ m a (Bd_nn K O r m a ha)
  refine ⟨O.le_trans _ _ _ ?_ l, O.le_trans _ _ _ u e⟩
  exact neg_le K O _ _ e

/-- **Cone(1/16), from index 1: |Σ_{n≥1} a_n χ_n| ≤ 2⁻¹³ (h = 1/2: ε = h¹⁴ + h¹⁴).** -/
theorem activity16 (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (a : List R) (ha : Bd K O (pwR K h 4) 1 a) (χ : Nat → R)
    (hχ : ∀ j, O.le (K.neg (cN K (j + 1))) (χ j) ∧ O.le (χ j) (cN K (j + 1))) :
    O.le (K.neg (K.add (pwR K h 14) (pwR K h 14))) (SU2Char.dot K 1 a χ) ∧
      O.le (SU2Char.dot K 1 a χ) (K.add (pwR K h 14) (pwR K h 14)) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [DetChain.add_zero', hh] at this; exact this
  have fh : K.mul (MigdalCone.four K) (K.mul h h) = K.one := by
    show K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul h h) = K.one
    have e : K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul h h)
        = K.mul (K.add h h) (K.add h h) := by lib_ring
    rw [e, hh, K.one_mul]
  have hx : K.mul (MigdalCone.four K) (pwR K (pwR K h 4) 4) = pwR K h 14 := by
    rw [Migdal.pw_pw]
    show K.mul (MigdalCone.four K) (pwR K h (14 + 2)) = pwR K h 14
    rw [GKS.pwR_add]
    show K.mul (MigdalCone.four K) (K.mul (pwR K h 14) (K.mul (K.mul K.one h) h)) = pwR K h 14
    rw [K.one_mul, K.mul_comm (pwR K h 14), ← K.mul_assoc, fh, K.one_mul]
  have hxx : O.le (K.add (pwR K h 14) (pwR K h 14)) K.one := by
    have e : K.add (pwR K h 14) (pwR K h 14) = pwR K h 13 := by
      show K.add (K.mul (pwR K h 13) h) (K.mul (pwR K h 13) h) = pwR K h 13
      have d : K.add (K.mul (pwR K h 13) h) (K.mul (pwR K h 13) h) = K.mul (pwR K h 13) (K.add h h) := by lib_ring
      rw [d, hh, K.mul_comm, K.one_mul]
    rw [e]; exact pw_anti K O h1 h h0 hle 13 0 (by decide)
  have := activity K O h1 (pwR K h 4) (pwR K h 14) (AreaLower.pw_nn K O h h0 h1 4) hx hxx 1 a ha χ hχ
  rw [show pwR K (pwR K h 14) 1 = K.mul K.one (pwR K h 14) from rfl, K.one_mul] at this
  exact this

end ConeGap

#print axioms ConeGap.dot_abs
#print axioms ConeGap.eps_bound
#print axioms ConeGap.activity
#print axioms ConeGap.activity16

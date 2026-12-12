/-
  ym/ChiBound — T45, G3: the SU(2) character bound |χ_n(y)| ≤ n + 1 for −2 ≤ y ≤ 2 (y = tr U), by algebra only.
  Invariant: χ_{n+1}² + χ_n² − y χ_{n+1} χ_n = 1 (from χ_{n+2} = y χ_{n+1} − χ_n). With |y| ≤ 2 the form dominates
  (χ_{n+1} ∓ χ_n)², so |χ_{n+1}| ≤ |χ_n| + 1. Lean 4 core only, no axioms.
-/
import ym.ConeGap

namespace ChiBound

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the n-th character at trace y -/
def c (y : R) (n : Nat) : R := ev K (chiC K n) y

theorem c_rec (y : R) (n : Nat) : c K y (n + 2) = K.add (K.mul y (c K y (n + 1))) (K.neg (c K y n)) := by
  have h := chi_rec K y n
  have e : c K y (n + 2) = K.add (K.add (c K y (n + 2)) (c K y n)) (K.neg (c K y n)) := by
    rw [K.add_assoc, K.add_comm (c K y n), DetChain.add_neg', DetChain.add_zero']
  rw [e]; unfold c; rw [h]

theorem c0 (y : R) : c K y 0 = K.one := by
  show K.add K.one (K.mul y K.zero) = K.one; lib_ring

theorem c1 (y : R) : c K y 1 = y := by
  show K.add K.zero (K.mul y (K.add K.one (K.mul y K.zero))) = y; lib_ring

/-- the invariant form -/
def Q (y u v : R) : R := K.add (K.add (K.mul u u) (K.mul v v)) (K.neg (K.mul y (K.mul u v)))

theorem Q_inv (y : R) : ∀ n, Q K y (c K y (n + 1)) (c K y n) = K.one
  | 0 => by
    rw [c1, c0]; show K.add (K.add (K.mul y y) (K.mul K.one K.one)) (K.neg (K.mul y (K.mul y K.one))) = K.one; lib_ring
  | n + 1 => by
    have ih := Q_inv y n
    rw [c_rec]
    have e : Q K y (K.add (K.mul y (c K y (n + 1))) (K.neg (c K y n))) (c K y (n + 1)) = Q K y (c K y (n + 1)) (c K y n) := by
      unfold Q; lib_ring
    rw [e]; exact ih

theorem neg_le (a b : R) (h : O.le a b) : O.le (K.neg b) (K.neg a) := ConeGap.neg_le K O a b h

/-- x² ≤ 1 ⇒ −1 ≤ x ≤ 1 -/
theorem sq_le_one (h1 : O.le K.zero K.one) (x : R) (hx : O.le (K.mul x x) K.one) :
    O.le (K.neg K.one) x ∧ O.le x K.one := by
  have up : ∀ z : R, O.le (K.mul z z) K.one → O.le z K.one := by
    intro z hz
    cases O.le_total z K.one with
    | inl h => exact h
    | inr h =>
      have z0 : O.le K.zero z := O.le_trans _ _ _ h1 h
      have := O.mul_le_mul_right _ _ z h z0
      rw [K.one_mul] at this
      exact O.le_trans _ _ _ this hz
  refine ⟨?_, up x hx⟩
  have hn : O.le (K.mul (K.neg x) (K.neg x)) K.one := by
    have e : K.mul (K.neg x) (K.neg x) = K.mul x x := by lib_ring
    rw [e]; exact hx
  have := neg_le K O _ _ (up (K.neg x) hn)
  rw [DetChain.neg_neg'] at this; exact this

/-- a = b + e, e ≤ 0 ⇒ a ≤ b -/
theorem le_of_eq_add (a b e : R) (hab : a = K.add b e) (he : O.le e K.zero) : O.le a b := by
  have := O.add_le_add _ _ _ _ (O.le_refl b) he
  rw [DetChain.add_zero', ← hab] at this; exact this

/-- p ≤ q ⇒ p + (−q) ≤ 0 -/
theorem sub_nonpos (p q : R) (h : O.le p q) : O.le (K.add p (K.neg q)) K.zero := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg q))
  rw [K.add_comm q, DetChain.add_neg'] at this; exact this

/-- **One step:** Q(u, v) = 1, |y| ≤ 2, |v| ≤ k ⇒ |u| ≤ 1 + k. -/
theorem step (h1 : O.le K.zero K.one) (y u v k : R)
    (hy : O.le (K.neg (K.add K.one K.one)) y ∧ O.le y (K.add K.one K.one)) (hQ : Q K y u v = K.one)
    (hv : O.le (K.neg k) v ∧ O.le v k) :
    O.le (K.neg (K.add K.one k)) u ∧ O.le u (K.add K.one k) := by
  cases O.le_total K.zero (K.mul u v) with
  | inl hp =>
    -- (u − v)² ≤ 1
    have m := O.mul_le_mul_right _ _ _ hy.2 hp
    have sq : O.le (K.mul (K.add u (K.neg v)) (K.add u (K.neg v))) K.one := by
      have e : K.mul (K.add u (K.neg v)) (K.add u (K.neg v))
          = K.add (Q K y u v) (K.add (K.mul y (K.mul u v)) (K.neg (K.mul (K.add K.one K.one) (K.mul u v)))) := by
        unfold Q; lib_ring
      rw [hQ] at e
      exact le_of_eq_add K O _ _ _ e (sub_nonpos K O _ _ m)
    obtain ⟨l, r⟩ := sq_le_one K O h1 _ sq
    constructor
    · have := O.add_le_add _ _ _ _ l hv.1
      have e : K.add (K.add u (K.neg v)) v = u := by lib_ring
      have e2 : K.add (K.neg K.one) (K.neg k) = K.neg (K.add K.one k) := (ConeGap.neg_add K _ _).symm
      rw [e, e2] at this; exact this
    · have := O.add_le_add _ _ _ _ r hv.2
      have e : K.add (K.add u (K.neg v)) v = u := by lib_ring
      rw [e] at this; exact this
  | inr hn =>
    -- (u + v)² ≤ 1
    have hn' : O.le K.zero (K.neg (K.mul u v)) := by
      have := neg_le K O _ _ hn
      have e : K.neg K.zero = K.zero := by
        have := DetChain.add_neg' K K.zero; rw [DetChain.add_zero'] at this; exact this
      rw [e] at this; exact this
    have m := O.mul_le_mul_right _ _ _ hy.1 hn'
    have sq : O.le (K.mul (K.add u v) (K.add u v)) K.one := by
      have e : K.mul (K.add u v) (K.add u v)
          = K.add (Q K y u v) (K.add (K.mul (K.neg (K.add K.one K.one)) (K.neg (K.mul u v))) (K.neg (K.mul y (K.neg (K.mul u v))))) := by
        unfold Q; lib_ring
      rw [hQ] at e
      exact le_of_eq_add K O _ _ _ e (sub_nonpos K O _ _ m)
    obtain ⟨l, r⟩ := sq_le_one K O h1 _ sq
    have nv := neg_le K O _ _ hv.1
    rw [DetChain.neg_neg'] at nv
    have nv2 := neg_le K O _ _ hv.2
    constructor
    · have := O.add_le_add _ _ _ _ l nv2
      have e : K.add (K.add u v) (K.neg v) = u := by lib_ring
      have e2 : K.add (K.neg K.one) (K.neg k) = K.neg (K.add K.one k) := (ConeGap.neg_add K _ _).symm
      rw [e, e2] at this; exact this
    · have := O.add_le_add _ _ _ _ r nv
      have e : K.add (K.add u v) (K.neg v) = u := by lib_ring
      rw [e] at this; exact this

/-- **|χ_n(y)| ≤ n + 1 for |y| ≤ 2.** -/
theorem chi_bound (h1 : O.le K.zero K.one) (y : R)
    (hy : O.le (K.neg (K.add K.one K.one)) y ∧ O.le y (K.add K.one K.one)) :
    ∀ n, O.le (K.neg (cN K (n + 1))) (c K y n) ∧ O.le (c K y n) (cN K (n + 1)) := by
  have two : ∀ n, (O.le (K.neg (cN K (n + 1))) (c K y n) ∧ O.le (c K y n) (cN K (n + 1))) ∧
      (O.le (K.neg (cN K (n + 2))) (c K y (n + 1)) ∧ O.le (c K y (n + 1)) (cN K (n + 2))) := by
    intro n
    induction n with
    | zero =>
      have e1 : cN K 1 = K.one := SU2CharExp.cN_one K
      have e2 : cN K 2 = K.add K.one K.one := by show K.add K.one (K.add K.one K.zero) = _; rw [DetChain.add_zero']
      rw [e1, e2, c0, c1]
      exact ⟨⟨O.le_trans _ _ _ (neg_le K O _ _ h1) (by
        have e : K.neg K.zero = K.zero := by
          have := DetChain.add_neg' K K.zero; rw [DetChain.add_zero'] at this; exact this
        rw [e]; exact h1), O.le_refl _⟩, hy⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have s := step K O h1 y (c K y (n + 2)) (c K y (n + 1)) (cN K (n + 2)) hy (Q_inv K y (n + 1)) ih.2
      exact s
  exact fun n => (two n).1

/-- **G3: a weight in Cone(1/16) is uniformly close to 1.** For K.one :: a ∈ Cone(1/16) (h = 1/2) and every trace
  y ∈ [−2, 2], the plaquette weight w(y) = Σ_n a_n χ_n(y) = 1 + Σ_{n≥1} a_n χ_n(y) satisfies |w(y) − 1| ≤ 2·h¹⁴ = 2⁻¹³:
  the small-activity input (ε) of the strong-coupling gap GapZd.gap_Zd. -/
theorem weight_near_one (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (a : List R) (ha : ConeBound.Bd K O (pwR K h 4) 0 (K.one :: a)) (y : R)
    (hy : O.le (K.neg (K.add K.one K.one)) y ∧ O.le y (K.add K.one K.one)) :
    SU2Char.dot K 0 (K.one :: a) (c K y) = K.add K.one (SU2Char.dot K 1 a (c K y)) ∧
    O.le (K.neg (K.add (pwR K h 14) (pwR K h 14))) (SU2Char.dot K 1 a (c K y)) ∧
      O.le (SU2Char.dot K 1 a (c K y)) (K.add (pwR K h 14) (pwR K h 14)) := by
  refine ⟨?_, ConeGap.activity16 K O h1 h hh h0 a ha.2 (c K y) (chi_bound K O h1 y hy)⟩
  show K.add (K.mul K.one (c K y 0)) (SU2Char.dot K 1 a (c K y)) = _
  rw [K.one_mul, c0]

end ChiBound

#print axioms ChiBound.Q_inv
#print axioms ChiBound.chi_bound
#print axioms ChiBound.weight_near_one

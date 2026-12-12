/-
  ym/SymLimit — T45, cycle 4 (towards (A)): lattice symmetries survive the continuum limit.

  Ordered commutative ring (YMChain.ORing) with an element h (a half: h + h = 1) and decidable
  equality. Two-sided closeness: Near x y ε := x ≤ y + ε ∧ y ≤ x + ε.
    le_of_near_all     if x ≤ y + ε for every ε > 0, then x ≤ y
    lim_unique         a sequence that comes ε-near both x and y, for every ε > 0, forces x = y
    sym_limit          if every lattice correlation is invariant under σ (S n (σ c) = S n c) and
                       S n → S two-sidedly at every c, then S (σ c) = S c
  So hypercubic invariance, gauge invariance and reflection symmetry hold in any continuum limit;
  full rotation invariance needs restoration (the lattice has only the hypercubic group).

  Lean 4 core only, proofs by hand, no axioms.
-/
import YMChain

namespace SymLimit

open YMChain

variable {R : Type} [DecidableEq R] (K : DetChain.CRing R) (O : ORing K)

def Pos (x : R) : Prop := O.le K.zero x ∧ x ≠ K.zero

def Near (x y ε : R) : Prop := O.le x (K.add y ε) ∧ O.le y (K.add x ε)

omit [DecidableEq R] in
theorem add_le_add_left' (a b c : R) (h : O.le a b) : O.le (K.add c a) (K.add c b) := by
  have := O.add_le_add _ _ _ _ h (O.le_refl c)
  rw [K.add_comm a c, K.add_comm b c] at this
  exact this

omit [DecidableEq R] in
theorem sub_nonneg_of_le (x y : R) (h : O.le x y) : O.le K.zero (K.add y (K.neg x)) := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg x))
  rw [K.add_neg] at this
  exact this

/-- If `x ≤ y + ε` for every `ε > 0` then `x ≤ y` (with a half `h`, `0 ≤ h`, `h ≠ 0`). -/
theorem le_of_near_all (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (hne : h ≠ K.zero)
    (x y : R) (hx : ∀ ε, Pos K O ε → O.le x (K.add y ε)) : O.le x y := by
  cases O.le_total x y with
  | inl hxy => exact hxy
  | inr hyx =>
    -- y ≤ x; δ = x − y ≥ 0; if δ = 0 done; else ε = h δ gives x ≤ y + hδ, i.e. δ ≤ hδ, so hδ ≤ 0
    by_cases hd : K.add x (K.neg y) = K.zero
    · have : x = y := by
        have e := congrArg (fun t => K.add t y) hd
        show x = y
        have e' : K.add (K.add x (K.neg y)) y = K.add K.zero y := e
        rw [K.add_assoc, DetChain.add_neg' K y, DetChain.add_zero', K.zero_add] at e'
        exact e'
      rw [this]; exact O.le_refl _
    · have hδ : O.le K.zero (K.add x (K.neg y)) := sub_nonneg_of_le K O y x hyx
      have hε : Pos K O (K.mul h (K.add x (K.neg y))) :=
        ⟨O.mul_nonneg _ _ h0 hδ, fun e => hd (O.pos_mul_eq_zero _ _ h0 hne e)⟩
      have h1 := hx _ hε
      -- x − y ≤ h (x − y)
      have h2 := O.add_le_add _ _ _ _ h1 (O.le_refl (K.neg y))
      rw [K.add_comm y, K.add_assoc, K.add_neg, DetChain.add_zero'] at h2
      -- (h + h)(x−y) = x − y ≤ h(x−y)  ⇒  h(x−y) ≤ 0
      have h3 : O.le (K.add (K.mul h (K.add x (K.neg y))) (K.mul h (K.add x (K.neg y))))
          (K.add K.zero (K.mul h (K.add x (K.neg y)))) := by
        rw [← DetChain.right_distrib, hh, K.one_mul, K.zero_add]; exact h2
      have h4 : O.le (K.mul h (K.add x (K.neg y))) K.zero := by
        have := O.add_le_add _ _ _ _ h3 (O.le_refl (K.neg (K.mul h (K.add x (K.neg y)))))
        rw [K.add_assoc, K.add_neg, DetChain.add_zero', K.add_assoc, K.add_neg, DetChain.add_zero'] at this
        exact this
      exact absurd (O.le_antisymm _ _ h4 hε.1) hε.2

/-- **Limits are unique.** -/
theorem lim_unique (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (hne : h ≠ K.zero)
    (xs : Nat → R) (x y : R)
    (hx : ∀ ε, Pos K O ε → ∃ n, Near K O (xs n) x (K.mul h ε) ∧ Near K O (xs n) y (K.mul h ε)) : x = y := by
  have half_sum : ∀ ε, K.add (K.mul h ε) (K.mul h ε) = ε := fun ε => by
    rw [← DetChain.right_distrib, hh, K.one_mul]
  have key : ∀ a b : R, (∀ ε, Pos K O ε → ∃ n, Near K O (xs n) a (K.mul h ε) ∧ Near K O (xs n) b (K.mul h ε)) →
      O.le a b := fun a b hab => le_of_near_all K O h hh h0 hne a b (fun ε hε => by
        obtain ⟨n, ⟨_, ha2⟩, ⟨hb1, _⟩⟩ := hab ε hε
        -- a ≤ x_n + hε ≤ b + hε + hε = b + ε
        have := O.le_trans _ _ _ ha2 (O.add_le_add _ _ _ _ hb1 (O.le_refl (K.mul h ε)))
        rw [K.add_assoc, half_sum] at this
        exact this)
  exact O.le_antisymm _ _ (key x y hx) (key y x (fun ε hε => by
    obtain ⟨n, hn1, hn2⟩ := hx ε hε
    exact ⟨n, hn2, hn1⟩))

/-- **Symmetries pass to the limit.** -/
theorem sym_limit {Cf : Type} (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (hne : h ≠ K.zero)
    (S : Nat → Cf → R) (Slim : Cf → R) (σ : Cf → Cf)
    (hinv : ∀ n c, S n (σ c) = S n c)
    (hconv : ∀ c ε, Pos K O ε → ∃ N, ∀ n, N ≤ n → Near K O (S n c) (Slim c) (K.mul h ε)) (c : Cf) :
    Slim (σ c) = Slim c :=
  lim_unique K O h hh h0 hne (fun n => S n c) (Slim (σ c)) (Slim c) (fun ε hε => by
    obtain ⟨N1, h1⟩ := hconv (σ c) ε hε
    obtain ⟨N2, h2⟩ := hconv c ε hε
    refine ⟨N1 + N2, ?_, h2 (N1 + N2) (Nat.le_add_left N2 N1)⟩
    have := h1 (N1 + N2) (Nat.le_add_right N1 N2)
    rw [hinv] at this
    exact this)

end SymLimit

#print axioms SymLimit.add_le_add_left'
#print axioms SymLimit.sub_nonneg_of_le
#print axioms SymLimit.le_of_near_all
#print axioms SymLimit.lim_unique
#print axioms SymLimit.sym_limit

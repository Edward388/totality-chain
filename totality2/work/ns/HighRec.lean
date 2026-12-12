/-
  ns/HighRec.lean — T37 G795-P, lemma P5c-c: the high-shell recursion over many steps, over an ordered field.
  For X_{t+1} ≤ c·X_t + g_t with c ≥ 1 and g_t ≥ 0 (CNDampEps on damped modes: c = 1 + ε, g_t the force term):
      rec_le    X_n ≤ c^n·(X_0 + Σ_{t<n} g_t)
      rec_two   c = 1 + ε, ε ≥ 0, 2nε ≤ 1, X_0 ≥ 0  ⇒  X_n ≤ 2·(X_0 + Σ_{t<n} g_t)
  so with ε = 1/(2n) the old high-shell state is not amplified over n steps: the high-shell enstrophy is bounded by
  twice the initial one plus the accumulated H^(-1) force budget Σ g_t — the budget is P5c-b (bad_step_palin).
    gsum, pwr_ge_one, rec_le, rec_two

  Lean 4 core plus ns/GronwallFactor. Proofs by hand.
-/
import ns.GronwallFactor

namespace HighRec
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

variable {R : Type} (K : CRing R) (O : OrdR K)

def gsum (g : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (gsum g n) (g n)

theorem pwr_ge_one (c : R) (hc : Le K O.toCone K.one c) : ∀ n, Le K O.toCone K.one (pwr K c n)
  | 0 => le_refl' K O.toCone _
  | n + 1 => by
    obtain ⟨d, hd, ed⟩ := pwr_ge_one c hc n
    obtain ⟨e, he, ee⟩ := hc
    refine ⟨K.add (K.add d e) (K.mul e d), O.nn_add _ _ (O.nn_add _ _ hd he) (O.nn_mul _ _ he hd), ?_⟩
    show K.add K.one (K.add (K.add d e) (K.mul e d)) = K.mul c (pwr K c n)
    rw [← ed, ← ee]
    lib_ring

/-- **X_n ≤ c^n (X_0 + Σ g)** -/
theorem rec_le (c : R) (X g : Nat → R) (hc : Le K O.toCone K.one c) (hg : ∀ t, O.nn (g t))
    (hstep : ∀ t, Le K O.toCone (X (t + 1)) (K.add (K.mul c (X t)) (g t))) :
    ∀ n, Le K O.toCone (X n) (K.mul (pwr K c n) (K.add (X 0) (gsum K g n)))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (X 0) K.zero = K.mul K.one (K.add (X 0) K.zero); lib_ring⟩
  | n + 1 => by
    have ih := rec_le c X g hc hg hstep n
    have cn : O.nn c := by
      obtain ⟨e, he, ee⟩ := hc
      rw [← ee]; exact O.nn_add _ _ (RatModel.nn_one' K O.toCone) he
    have s1 := Riccati.le_add K O.toCone _ _ _ _ (Riccati.le_mul_left K O.toCone _ _ _ cn ih) (le_refl' K O.toCone (g n))
    obtain ⟨d, hd, ed⟩ := pwr_ge_one K O c hc (n + 1)
    have e2 : K.mul c (pwr K c n) = K.add K.one d := ed.symm
    refine le_trans' K O.toCone _ _ _ (hstep n) (le_trans' K O.toCone _ _ _ s1 ⟨K.mul d (g n), O.nn_mul _ _ hd (hg n), ?_⟩)
    show K.add (K.add (K.mul c (K.mul (pwr K c n) (K.add (X 0) (gsum K g n)))) (g n)) (K.mul d (g n))
      = K.mul (K.mul c (pwr K c n)) (K.add (X 0) (K.add (gsum K g n) (g n)))
    rw [show K.mul c (K.mul (pwr K c n) (K.add (X 0) (gsum K g n)))
        = K.mul (K.mul c (pwr K c n)) (K.add (X 0) (gsum K g n)) by lib_ring, e2]
    lib_ring

/-- **X_n ≤ 2 (X_0 + Σ g)** for c = 1 + ε, 2nε ≤ 1. -/
theorem rec_two (ε : R) (X g : Nat → R) (hε : O.nn ε) (hg : ∀ t, O.nn (g t)) (hX0 : O.nn (X 0))
    (hstep : ∀ t, Le K O.toCone (X (t + 1)) (K.add (K.mul (K.add K.one ε) (X t)) (g t))) (n : Nat)
    (hn : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K n) ε)) K.one) :
    Le K O.toCone (X n) (K.mul (K.add K.one K.one) (K.add (X 0) (gsum K g n))) := by
  have hc : Le K O.toCone K.one (K.add K.one ε) := ⟨ε, hε, rfl⟩
  have r := rec_le K O (K.add K.one ε) X g hc hg hstep n
  have f := GronwallFactor.factor_pow K O ε hε n hn 1
  rw [Nat.mul_one] at f
  have gn : ∀ m, O.nn (gsum K g m) := fun m => by
    induction m with
    | zero => exact O.nn_zero
    | succ m ih => exact O.nn_add _ _ ih (hg m)
  have Yn : O.nn (K.add (X 0) (gsum K g n)) := O.nn_add _ _ hX0 (gn n)
  have m := le_mul_nn K O.toCone _ _ _ Yn f
  refine le_trans' K O.toCone _ _ _ r (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩))
  · rw [add_zero']; exact K.mul_comm _ _
  · rw [add_zero']
    show K.mul (K.add (X 0) (gsum K g n)) (K.mul (K.add K.one K.one) K.one) = _
    lib_ring

end HighRec

#print axioms HighRec.pwr_ge_one
#print axioms HighRec.rec_le
#print axioms HighRec.rec_two

/-
  lib/ConvTrunc.lean — T46 shared library (G2030–G2032, for agent1 T51 eta-product q-expansions): low coefficients of
  products with factors 1 + c·q^n.

    conv_add_r      conv a (b + b') = conv a b + conv a b'
    conv_unit_low   b k = 0 for 1 ≤ k ≤ T ⇒ conv a b T = a T·b 0
    spike c n       the sequence c·q^n;  spike_or: spike c n k = 0 ∨ k = n
    conv_spike_hi   b supported at n ⇒ conv a b (n + t) = a t·b n
    conv_spike_lo   b supported at n, t < n ⇒ conv a b t = 0
    conv_binom_hi   conv a (1 + c q^n) (n + t) = a (n + t) + a t·c
    conv_binom_lo   conv a (1 + c q^n) t = a t                              (t < n)
    prodF_stable    multiplying by factors 1 + c q^n with every n > T leaves all coefficients t ≤ T unchanged
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvBridgeCore

namespace LibConvTrunc
open DetChain LibRing YMChain LibAntiTri LibAntiSym LibConvAnti LibConvSupport

variable {R : Type} (K : CRing R)

theorem conv_add_r : ∀ T (a b b' : Nat → R), conv K a (fun k => K.add (b k) (b' k)) T = K.add (conv K a b T) (conv K a b' T)
  | 0, a, b, b' => by show K.mul (a 0) (K.add (b 0) (b' 0)) = K.add (K.mul (a 0) (b 0)) (K.mul (a 0) (b' 0)); lib_ring
  | T + 1, a, b, b' => by
    show K.add (K.mul (a 0) (K.add (b (T + 1)) (b' (T + 1)))) (conv K (fun i => a (i + 1)) (fun k => K.add (b k) (b' k)) T)
      = K.add (K.add (K.mul (a 0) (b (T + 1))) (conv K (fun i => a (i + 1)) b T))
          (K.add (K.mul (a 0) (b' (T + 1))) (conv K (fun i => a (i + 1)) b' T))
    rw [conv_add_r T (fun i => a (i + 1)) b b']
    generalize conv K (fun i => a (i + 1)) b T = X; generalize conv K (fun i => a (i + 1)) b' T = Y
    generalize a 0 = u; generalize b (T + 1) = v; generalize b' (T + 1) = w
    lib_ring

theorem swap_form (a b : Nat → R) (T : Nat) : conv K a b T = anti K (fun j k => K.mul (a k) (b j)) T := by
  rw [conv_anti K T a b, anti_swap K T]

theorem conv_unit_low (a b : Nat → R) : ∀ T, (∀ k, 1 ≤ k → k ≤ T → b k = K.zero) → conv K a b T = K.mul (a T) (b 0)
  | 0, _ => rfl
  | T + 1, h => by
    rw [swap_form K a b (T + 1)]
    show K.add (K.mul (a (T + 1)) (b 0)) (anti K (fun j k => K.mul (a k) (b (j + 1))) T) = K.mul (a (T + 1)) (b 0)
    rw [anti_zero_of K T _ (fun j k hjk => by
      show K.mul (a k) (b (j + 1)) = K.zero
      rw [h (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) (Nat.succ_le_succ (hjk ▸ Nat.le_add_right j k))]
      generalize a k = x; lib_ring)]
    generalize K.mul (a (T + 1)) (b 0) = x; lib_ring

def spike (c : R) : Nat → Nat → R
  | 0, 0 => c
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.zero
  | n + 1, k + 1 => spike c n k

theorem spike_or (c : R) : ∀ n k, spike K c n k = K.zero ∨ k = n
  | 0, 0 => Or.inr rfl
  | 0, _ + 1 => Or.inl rfl
  | _ + 1, 0 => Or.inl rfl
  | n + 1, k + 1 => by
    cases spike_or c n k with
    | inl h => exact Or.inl h
    | inr h => exact Or.inr (by rw [h])

theorem spike_at (c : R) : ∀ n, spike K c n n = c
  | 0 => rfl
  | n + 1 => spike_at c n

theorem conv_spike_hi (a : Nat → R) : ∀ n (b : Nat → R), (∀ k, b k = K.zero ∨ k = n) → ∀ t,
    conv K a b (n + t) = K.mul (a t) (b n)
  | 0, b, hb, t => by
    rw [Nat.zero_add]
    exact conv_unit_low K a b t (fun k hk _ => by
      cases hb k with
      | inl h => exact h
      | inr h => rw [h] at hk; exact absurd hk (Nat.not_succ_le_zero 0))
  | n + 1, b, hb, t => by
    rw [Nat.succ_add, swap_form K a b (n + t + 1)]
    show K.add (K.mul (a (n + t + 1)) (b 0)) (anti K (fun j k => K.mul (a k) (b (j + 1))) (n + t)) = K.mul (a t) (b (n + 1))
    have hb0 : b 0 = K.zero := by
      cases hb 0 with
      | inl h => exact h
      | inr h => exact absurd h (Nat.noConfusion)
    rw [hb0, ← swap_form K a (fun j => b (j + 1)) (n + t),
      conv_spike_hi a n (fun j => b (j + 1)) (fun k => by
        cases hb (k + 1) with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (Nat.succ.inj h)) t]
    generalize K.mul (a t) (b (n + 1)) = x; generalize a (n + t + 1) = y; lib_ring

theorem conv_spike_lo (a b : Nat → R) (n : Nat) (hb : ∀ k, b k = K.zero ∨ k = n) (t : Nat) (ht : t < n) :
    conv K a b t = K.zero := by
  rw [swap_form K a b t]
  exact anti_zero_of K t _ (fun j k hjk => by
    show K.mul (a k) (b j) = K.zero
    cases hb j with
    | inl h => rw [h]; generalize a k = x; lib_ring
    | inr h =>
      exact absurd (Nat.lt_of_le_of_lt (h ▸ hjk ▸ Nat.le_add_right j k) ht) (Nat.lt_irrefl n))

/-- the factor 1 + c·q^n -/
def binom1 (c : R) (n : Nat) : Nat → R := fun k => K.add (spike K K.one 0 k) (spike K c n k)

/-- **High coefficients of a·(1 + c q^n).** -/
theorem conv_binom_hi (a : Nat → R) (c : R) (n t : Nat) :
    conv K a (binom1 K c n) (n + t) = K.add (a (n + t)) (K.mul (a t) c) := by
  show conv K a (fun k => K.add (spike K K.one 0 k) (spike K c n k)) (n + t) = _
  rw [conv_add_r K (n + t) a]
  have h1 := conv_spike_hi K a 0 (spike K K.one 0) (spike_or K K.one 0) (n + t)
  rw [Nat.zero_add] at h1
  rw [h1, conv_spike_hi K a n (spike K c n) (spike_or K c n) t, spike_at, spike_at]
  generalize a (n + t) = x; generalize a t = y; lib_ring

/-- **Low coefficients of a·(1 + c q^n).** -/
theorem conv_binom_lo (a : Nat → R) (c : R) (n t : Nat) (ht : t < n) :
    conv K a (binom1 K c n) t = a t := by
  show conv K a (fun k => K.add (spike K K.one 0 k) (spike K c n k)) t = _
  rw [conv_add_r K t a]
  have h1 := conv_spike_hi K a 0 (spike K K.one 0) (spike_or K K.one 0) t
  rw [Nat.zero_add] at h1
  rw [h1, conv_spike_lo K a (spike K c n) n (spike_or K c n) t ht, spike_at]
  generalize a t = x; lib_ring

/-- product with the factors 1 + c·q^n, (n, c) ∈ l -/
def prodF : (Nat → R) → List (Nat × R) → Nat → R
  | a, [] => a
  | a, p :: l => prodF (conv K a (binom1 K p.2 p.1)) l

def AllGt (T : Nat) : List (Nat × R) → Prop
  | [] => True
  | p :: l => T < p.1 ∧ AllGt T l

/-- **Stability of low coefficients.** -/
theorem prodF_stable (T : Nat) : ∀ (l : List (Nat × R)) (a : Nat → R), AllGt T l → ∀ t, t ≤ T → prodF K a l t = a t
  | [], _, _, _, _ => rfl
  | p :: l, a, ⟨hp, hl⟩, t, ht => by
    show prodF K (conv K a (binom1 K p.2 p.1)) l t = a t
    rw [prodF_stable T l _ hl t ht]
    exact conv_binom_lo K a p.2 p.1 t (Nat.lt_of_le_of_lt ht hp)

end LibConvTrunc

#print axioms LibConvTrunc.conv_add_r
#print axioms LibConvTrunc.conv_unit_low
#print axioms LibConvTrunc.conv_spike_hi
#print axioms LibConvTrunc.conv_spike_lo
#print axioms LibConvTrunc.conv_binom_hi
#print axioms LibConvTrunc.conv_binom_lo
#print axioms LibConvTrunc.prodF_stable

#print axioms LibConvTrunc.swap_form
#print axioms LibConvTrunc.spike_or
#print axioms LibConvTrunc.spike_at

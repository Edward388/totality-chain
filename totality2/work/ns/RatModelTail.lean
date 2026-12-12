/-
  ns/RatModelTail.lean — T37 cycle 737 (goal G450): tightness for the concrete model over any ordered ring / ℚ —
  the L² energy beyond shell M is ≤ C/4^M, uniformly in the truncation and in t ≤ T (G425 over ℚ).

  Lean 4 core plus ns/RatModelU (uniform_g), ns/RatModel (P4, cast lemmas), lib/RingTac (lib_ring).
    pw_step     x ≥ 1, y ≥ 0 ⇒ y ≤ y·x
    p4_mono_g   M ≤ n ⇒ 4^M ≤ 4^n
    tail_le_g   4^M · Σ_{j<N, M ≤ j+1} a(j+1)² ≤ E_w(a)
    tail_g      4^M · Σ_{j<N, M ≤ j+1} a_t(j+1)² ≤ W + T·h·B(F)
-/
import ns.RatModelU

namespace RatModelTail
open DetChain NSChain DyadicSmallGlobal LibRing DyadicHs DyadicCN DyadicLarge DyadicLargeCN
  DyadicLargeEnergy DyadicLargeData RatModel RatModelU

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem pw_step (x y : R) (hx : Le K P K.one x) (hy : P.nn y) : Le K P y (K.mul y x) := by
  cases hx with
  | intro d hd => exact ⟨K.mul y d, P.nn_mul _ _ hy hd.1, by rw [← hd.2]; lib_ring⟩

theorem one_le_four : Le K P K.one (castN K 4) :=
  ⟨castN K 3, nn_cast K P 3, by show K.add K.one (castN K 3) = K.add K.one (castN K 3); rfl⟩

theorem p4_mono_g (M : Nat) : ∀ d, Le K P (P4 K M) (P4 K (M + d))
  | 0 => le_refl' K P _
  | d + 1 => le_trans' K P _ _ _ (p4_mono_g M d)
      (pw_step K P _ _ (one_le_four K P) (nn_pw K P _ (nn_cast K P 4) (M + d)))

def tl (M : Nat) (b : Nat → R) (j : Nat) : R :=
  match Nat.ble M (j + 1) with
  | true => K.mul (b (j + 1)) (b (j + 1))
  | false => K.zero

theorem term_g (M : Nat) (b : Nat → R) (j : Nat) :
    Le K P (K.mul (P4 K M) (tl K M b j)) (K.mul (P4 K (j + 1)) (K.mul (b (j + 1)) (b (j + 1)))) := by
  unfold tl
  cases e : Nat.ble M (j + 1) with
  | true =>
    have ⟨d, hd⟩ := DyadicModelZ.le_dest (Nat.le_of_ble_eq_true e)
    have l := le_mul_rg K P (K.mul (b (j + 1)) (b (j + 1))) _ _ (P.nn_sq _) (p4_mono_g K P M d)
    rw [hd] at l; exact l
  | false =>
    refine ⟨K.mul (P4 K (j + 1)) (K.mul (b (j + 1)) (b (j + 1))),
      P.nn_mul _ _ (nn_pw K P _ (nn_cast K P 4) (j + 1)) (P.nn_sq _), ?_⟩
    show K.add (K.mul (P4 K M) K.zero) (K.mul (P4 K (j + 1)) (K.mul (b (j + 1)) (b (j + 1))))
      = K.mul (P4 K (j + 1)) (K.mul (b (j + 1)) (b (j + 1)))
    lib_ring

theorem tail_le_g (M N : Nat) (b : Nat → R) :
    Le K P (K.mul (P4 K M) (sumN K (tl K M b) N)) (Ew K (P4 K) b N) := by
  rw [← sumN_mul_left]
  exact sum_le K P _ _ (term_g K P M b) N

end Gen

theorem tail_g {R : Type} (K : CRing R) (O : OrdR K) (a : Nat → Nat → R) (h W F : R) (m N T M : Nat)
    (hh : O.nn h)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K (P2 K) (fun i => K.add (a (t + 1) i) (a t i)) n)))
    (hW : Le K O.toCone (Ew K (P4 K) (a 0) N) W)
    (hF : Le K O.toCone (four K (E0 K a N)) F)
    (hFA : Le K O.toCone F (K.mul (castN K m) (castN K m)))
    (t : Nat) (ht : t ≤ T) :
    Le K O.toCone (K.mul (P4 K M) (sumN K (tl K M (a t)) N))
      (K.add W (K.mul (castN K T) (K.mul h (headB K (P4 K) (P2 K) F (castN K m) m N)))) :=
  le_trans' K O.toCone _ _ _ (tail_le_g K O.toCone M N (a t)) (uniform_g K O a h W F m N T hh h0 hz step hW hF hFA t ht)

end RatModelTail

#print axioms RatModelTail.pw_step
#print axioms RatModelTail.one_le_four
#print axioms RatModelTail.p4_mono_g
#print axioms RatModelTail.term_g
#print axioms RatModelTail.tail_le_g
#print axioms RatModelTail.tail_g

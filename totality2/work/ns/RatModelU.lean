/-
  ns/RatModelU.lean — T37 cycle 734 (goal G447): the horizon, truncation-uniform and mode bounds (G416–G422)
  for the concrete model over any ordered ring, in particular ℚ.

  Lean 4 core plus ns/RatModel (model_gen, ratOrd), ns/DyadicModelMode (term_le), lib/RingTac (lib_ring).
    sumN_const_g   Σ_{j<t} X = t·X
    le_mul_rg      x ≤ y, c ≥ 0 ⇒ x·c ≤ y·c
    headB_mono     E ≤ F ⇒ B(E) ≤ B(F)
    uniform_g      E_w(a_0) ≤ W, 4E₀ ≤ F ≤ A², t ≤ T ⇒ E_w(a_t) ≤ W + T·h·B(F)
    mode_g         … ⇒ 4^{n+1}·a_t(n+1)² ≤ W + T·h·B(F)   (n < N)
    uniform_rat    uniform_g over ℚ
-/
import ns.RatModel
import ns.DyadicModelMode

namespace RatModelU
open DetChain NSChain DyadicSmallGlobal LibRing DyadicHs DyadicCN DyadicLarge DyadicLargeCN
  DyadicLargeEnergy DyadicLargeData RatModel DyadicModelMode

section Gen
variable {R : Type} (K : CRing R)

theorem sumN_const_g (X : R) : ∀ t, sumN K (fun _ => X) t = K.mul (castN K t) X
  | 0 => by show K.zero = K.mul K.zero X; lib_ring
  | t + 1 => by
    show K.add (sumN K (fun _ => X) t) X = K.mul (K.add K.one (castN K t)) X
    rw [sumN_const_g X t]; lib_ring

variable (P : Cone K)

theorem le_mul_rg (c x y : R) (hc : P.nn c) (h : Le K P x y) : Le K P (K.mul x c) (K.mul y c) := by
  cases h with
  | intro d hd =>
    exact ⟨K.mul d c, P.nn_mul _ _ hd.1 hc, by rw [← hd.2]; lib_ring⟩

theorem ite_le (c : Prop) (inst : Decidable c) (x y : R) (h : c → Le K P x y) :
    Le K P (@ite _ c inst x K.zero) (@ite _ c inst y K.zero) := by
  cases inst with
  | isTrue p => exact h p
  | isFalse _ => exact le_refl' K P _

theorem ite_nn (c : Prop) (inst : Decidable c) (x : R) (h : c → P.nn x) :
    P.nn (@ite _ c inst x K.zero) := by
  cases inst with
  | isTrue p => exact h p
  | isFalse _ => exact P.nn_zero

theorem headB_mono (w c : Nat → R) (E F A : R) (n0 N : Nat) (hq : ∀ n, P.nn (qq K w c n)) (hA : P.nn A)
    (hEF : Le K P E F) : Le K P (headB K w c E A n0 N) (headB K w c F A n0 N) := by
  unfold headB
  apply sum_le K P
  intro n
  exact ite_le K P _ _ _ _ (fun _ => le_mul_nn K P _ _ _ (hq n) (le_mul_rg K P A E F hA hEF))

theorem nn_headB (w c : Nat → R) (F A : R) (n0 N : Nat) (hq : ∀ n, P.nn (qq K w c n)) (hA : P.nn A)
    (hF : P.nn F) : P.nn (headB K w c F A n0 N) := by
  unfold headB
  apply sumN_nn K P
  intro n
  exact ite_nn K P _ _ _ (fun _ => P.nn_mul _ _ (hq n) (P.nn_mul _ _ hF hA))

theorem nn_four (E : R) (hE : P.nn E) : P.nn (four K E) :=
  P.nn_add _ _ (P.nn_add _ _ hE hE) (P.nn_add _ _ hE hE)

end Gen

theorem uniform_g {R : Type} (K : CRing R) (O : OrdR K) (a : Nat → Nat → R) (h W F : R) (m N T : Nat)
    (hh : O.nn h)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K (P2 K) (fun i => K.add (a (t + 1) i) (a t i)) n)))
    (hW : Le K O.toCone (Ew K (P4 K) (a 0) N) W)
    (hF : Le K O.toCone (four K (E0 K a N)) F)
    (hFA : Le K O.toCone F (K.mul (castN K m) (castN K m)))
    (t : Nat) (ht : t ≤ T) :
    Le K O.toCone (Ew K (P4 K) (a t) N)
      (K.add W (K.mul (castN K T) (K.mul h (headB K (P4 K) (P2 K) F (castN K m) m N)))) := by
  have hA2 := le_trans' K O.toCone _ _ _ hF hFA
  have hb := model_gen K O a h m N hh h0 hz step hA2 t
  rw [sumN_const_g] at hb
  have e0 : O.nn (four K (E0 K a N)) := nn_four K O.toCone _ (sq_sum_nonneg K O.toCone (fun n => a 0 (n + 1)) N)
  have hFn : O.nn F := by
    cases hF with
    | intro d hd => rw [← hd.2]; exact O.nn_add _ _ e0 hd.1
  have hq := nn_qq_g K O.toCone
  have hAm := nn_cast K O.toCone m
  have hB := headB_mono K O.toCone (P4 K) (P2 K) _ _ (castN K m) m N hq hAm hF
  have hX := le_mul_nn K O.toCone h _ _ hh hB
  have hY := le_mul_nn K O.toCone (castN K t) _ _ (nn_cast K O.toCone t) hX
  have hT := le_mul_rg K O.toCone (K.mul h (headB K (P4 K) (P2 K) F (castN K m) m N)) _ _
    (O.nn_mul _ _ hh (nn_headB K O.toCone _ _ F _ m N hq hAm hFn)) (cast_mono K O.toCone t T ht)
  exact le_trans' K O.toCone _ _ _ hb
    (le_add' K O.toCone _ _ _ _ hW (le_trans' K O.toCone _ _ _ hY hT))

theorem mode_g {R : Type} (K : CRing R) (O : OrdR K) (a : Nat → Nat → R) (h W F : R) (m N T : Nat)
    (hh : O.nn h)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K (P2 K) (fun i => K.add (a (t + 1) i) (a t i)) n)))
    (hW : Le K O.toCone (Ew K (P4 K) (a 0) N) W)
    (hF : Le K O.toCone (four K (E0 K a N)) F)
    (hFA : Le K O.toCone F (K.mul (castN K m) (castN K m)))
    (n t : Nat) (hn : n < N) (ht : t ≤ T) :
    Le K O.toCone (K.mul (P4 K (n + 1)) (K.mul (a t (n + 1)) (a t (n + 1))))
      (K.add W (K.mul (castN K T) (K.mul h (headB K (P4 K) (P2 K) F (castN K m) m N)))) :=
  le_trans' K O.toCone _ _ _
    (term_le K O.toCone (fun j => K.mul (P4 K (j + 1)) (K.mul (a t (j + 1)) (a t (j + 1))))
      (fun j => O.nn_mul _ _ (nn_pw K O.toCone _ (nn_cast K O.toCone 4) (j + 1)) (O.nn_sq _)) n N hn)
    (uniform_g K O a h W F m N T hh h0 hz step hW hF hFA t ht)

theorem uniform_rat (a : Nat → Nat → LibRat.Q) (h W F : LibRat.Q) (m N T : Nat) (hh : ratOrd.nn h)
    (h0 : ∀ t, a t 0 = LibRat.ratR.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = LibRat.ratR.zero)
    (step : ∀ t n, LibRat.ratR.add (a (t + 1) (n + 1)) (LibRat.ratR.neg (a t (n + 1)))
      = LibRat.ratR.mul h (LibRat.ratR.add (LibRat.ratR.neg (LibRat.ratR.mul (castN LibRat.ratR 3)
          (LibRat.ratR.mul (P4 LibRat.ratR (n + 1)) (LibRat.ratR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN LibRat.ratR (P2 LibRat.ratR) (fun i => LibRat.ratR.add (a (t + 1) i) (a t i)) n)))
    (hW : Le LibRat.ratR ratOrd.toCone (Ew LibRat.ratR (P4 LibRat.ratR) (a 0) N) W)
    (hF : Le LibRat.ratR ratOrd.toCone (four LibRat.ratR (E0 LibRat.ratR a N)) F)
    (hFA : Le LibRat.ratR ratOrd.toCone F (LibRat.ratR.mul (castN LibRat.ratR m) (castN LibRat.ratR m)))
    (t : Nat) (ht : t ≤ T) :
    Le LibRat.ratR ratOrd.toCone (Ew LibRat.ratR (P4 LibRat.ratR) (a t) N)
      (LibRat.ratR.add W (LibRat.ratR.mul (castN LibRat.ratR T)
        (LibRat.ratR.mul h (headB LibRat.ratR (P4 LibRat.ratR) (P2 LibRat.ratR) F (castN LibRat.ratR m) m N)))) :=
  uniform_g LibRat.ratR ratOrd a h W F m N T hh h0 hz step hW hF hFA t ht

end RatModelU

#print axioms RatModelU.sumN_const_g
#print axioms RatModelU.le_mul_rg
#print axioms RatModelU.ite_le
#print axioms RatModelU.ite_nn
#print axioms RatModelU.headB_mono
#print axioms RatModelU.nn_headB
#print axioms RatModelU.nn_four
#print axioms RatModelU.uniform_g
#print axioms RatModelU.mode_g
#print axioms RatModelU.uniform_rat

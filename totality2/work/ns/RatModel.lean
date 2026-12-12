/-
  ns/RatModel.lean — T37 cycle 731 (goal G444): the concrete supercritical dyadic model over any ordered ring, in
  particular over ℚ (lib/RatField from lib_shared), so the large-data bound applies to non-integer data and time
  steps (the integer schemes are degenerate: ns/IntVanish).

  Lean 4 core plus ns/DyadicLargeData (cn_large_data), lib/RatField (ratR, ratPos, rat_total, rat_antisymm,
  rat_noZD), lib/RingTac (lib_ring).
    ratOrd        ℚ as an OrdR (cone of nonnegative numerators, total, antisymmetric, no zero divisors)
    crit_g        q_n M_n = ν w_n k_n for w = k = 4ⁿ, c = M = 2ⁿ, ν = 3 (any ring)
    cast_le_p2    n ≤ 2ⁿ as ring elements; cast_mono  m ≤ n ⇒ m ≤ n
    model_gen     E_w(a_t) ≤ E_w(a_0) + Σ_{j<t} h·B for data with 4E₀ ≤ A², A = m·1 (any OrdR)
    model_rat     the same over ℚ
-/
import ns.DyadicLargeData
import lib.RatField
import ns.DyadicModelZ

namespace RatModel
open DetChain NSChain DyadicSmallGlobal LibRing DyadicHs DyadicCN DyadicLarge DyadicLargeCN
  DyadicLargeEnergy DyadicLargeData

section Gen
variable {R : Type} (K : CRing R)

def P2 (n : Nat) : R := pw K (castN K 2) n
def P4 (n : Nat) : R := pw K (castN K 4) n

theorem p4_sq : ∀ n, P4 K n = K.mul (P2 K n) (P2 K n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (P4 K n) (castN K 4) = K.mul (K.mul (P2 K n) (castN K 2)) (K.mul (P2 K n) (castN K 2))
    rw [p4_sq n]
    show K.mul (K.mul (P2 K n) (P2 K n)) (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))
      = K.mul (K.mul (P2 K n) (K.add K.one (K.add K.one K.zero))) (K.mul (P2 K n) (K.add K.one (K.add K.one K.zero)))
    lib_ring

theorem crit_g (n : Nat) :
    K.mul (qq K (P4 K) (P2 K) n) (P2 K n) = K.mul (castN K 3) (K.mul (P4 K n) (P4 K n)) := by
  unfold qq
  show K.mul (K.mul (K.add (K.mul (P4 K n) (castN K 4)) (K.neg (P4 K n))) (P2 K n)) (P2 K n)
    = K.mul (castN K 3) (K.mul (P4 K n) (P4 K n))
  rw [p4_sq K n]
  show K.mul (K.mul (K.add (K.mul (K.mul (P2 K n) (P2 K n)) (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))
      (K.neg (K.mul (P2 K n) (P2 K n)))) (P2 K n)) (P2 K n)
    = K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul (K.mul (P2 K n) (P2 K n)) (K.mul (P2 K n) (P2 K n)))
  lib_ring

variable (P : Cone K)

theorem nn_one' : P.nn K.one := by
  have := P.nn_sq K.one
  rw [show K.mul K.one K.one = K.one by lib_ring] at this; exact this

theorem nn_cast : ∀ n, P.nn (castN K n)
  | 0 => P.nn_zero
  | n + 1 => P.nn_add _ _ (nn_one' K P) (nn_cast n)

theorem nn_pw (x : R) (hx : P.nn x) : ∀ n, P.nn (pw K x n)
  | 0 => nn_one' K P
  | n + 1 => P.nn_mul _ _ (nn_pw x hx n) hx

theorem cast_add (m : Nat) : ∀ d, castN K (m + d) = K.add (castN K m) (castN K d)
  | 0 => by show castN K m = K.add (castN K m) K.zero; lib_ring
  | d + 1 => by
    show K.add K.one (castN K (m + d)) = K.add (castN K m) (K.add K.one (castN K d))
    rw [cast_add m d]; lib_ring

theorem cast_mono (m n : Nat) (h : m ≤ n) : Le K P (castN K m) (castN K n) := by
  have ⟨d, hd⟩ := DyadicModelZ.le_dest h
  exact ⟨castN K d, nn_cast K P d, by rw [← hd, cast_add]⟩

theorem one_le_p2 : ∀ n, Le K P K.one (P2 K n)
  | 0 => le_refl' K P _
  | n + 1 => by
    have ⟨d, hd⟩ := one_le_p2 n
    refine ⟨K.add (K.add d d) K.one, P.nn_add _ _ (P.nn_add _ _ hd.1 hd.1) (nn_one' K P), ?_⟩
    show K.add K.one (K.add (K.add d d) K.one) = K.mul (P2 K n) (K.add K.one (K.add K.one K.zero))
    rw [← hd.2]; lib_ring

theorem cast_le_p2 : ∀ n, Le K P (castN K n) (P2 K n)
  | 0 => ⟨K.one, nn_one' K P, by show K.add K.zero K.one = K.one; lib_ring⟩
  | n + 1 => by
    have ⟨d, hd⟩ := cast_le_p2 n
    have ⟨e, he⟩ := one_le_p2 K P n
    refine ⟨K.add d e, P.nn_add _ _ hd.1 he.1, ?_⟩
    show K.add (K.add K.one (castN K n)) (K.add d e) = K.mul (P2 K n) (K.add K.one (K.add K.one K.zero))
    have r : K.mul (P2 K n) (K.add K.one (K.add K.one K.zero)) = K.add (P2 K n) (P2 K n) := by lib_ring
    have r2 : K.add (P2 K n) (P2 K n) = K.add (K.add (castN K n) d) (K.add K.one e) := by rw [hd.2, he.2]
    rw [r, r2]; lib_ring

theorem nn_qq_g (n : Nat) : P.nn (qq K (P4 K) (P2 K) n) := by
  unfold qq
  have e : K.mul (K.add (P4 K (n + 1)) (K.neg (P4 K n))) (P2 K n)
      = K.mul (castN K 3) (K.mul (P4 K n) (P2 K n)) := by
    show K.mul (K.add (K.mul (P4 K n) (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero))))) (K.neg (P4 K n))) (P2 K n)
      = K.mul (K.add K.one (K.add K.one (K.add K.one K.zero))) (K.mul (P4 K n) (P2 K n))
    lib_ring
  rw [e]
  exact P.nn_mul _ _ (nn_cast K P 3) (P.nn_mul _ _ (nn_pw K P _ (nn_cast K P 4) n) (nn_pw K P _ (nn_cast K P 2) n))

theorem model_gen (O : OrdR K) (a : Nat → Nat → R) (h : R) (m N : Nat) (hh : O.nn h)
    (h0 : ∀ t, a t 0 = K.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K (P2 K) (fun i => K.add (a (t + 1) i) (a t i)) n)))
    (hA2 : Le K O.toCone (four K (E0 K a N)) (K.mul (castN K m) (castN K m))) :
    ∀ t, Le K O.toCone (Ew K (P4 K) (a t) N)
      (K.add (Ew K (P4 K) (a 0) N)
        (sumN K (fun _ => K.mul h (headB K (P4 K) (P2 K) (four K (E0 K a N)) (castN K m) m N)) t)) :=
  cn_large_data K O (P4 K) (P2 K) (P4 K) (P2 K) a h (castN K 3) (castN K m) m N hh (nn_cast K O.toCone 3)
    (fun n => nn_pw K O.toCone _ (nn_cast K O.toCone 4) n) (fun n => nn_pw K O.toCone _ (nn_cast K O.toCone 4) n)
    h0 hz step (nn_qq_g K O.toCone) (fun n _ => crit_g K n) hA2 (nn_cast K O.toCone m)
    (fun n hn => le_trans' K O.toCone _ _ _ (cast_mono K O.toCone m n hn) (cast_le_p2 K O.toCone n))

end Gen

open LibRat in
def ratCone : Cone ratR where
  nn := ratPos.nn
  nn_zero := ratPos.nn_zero
  nn_add := ratPos.nn_add
  nn_mul := ratPos.nn_mul
  nn_sq := ratPos.nn_sq

open LibRat in
def ratOrd : OrdR ratR where
  toCone := ratCone
  total := fun x y => by
    cases rat_total (ratR.add y (ratR.neg x)) with
    | inl p => exact Or.inl ⟨_, p, by lib_ring⟩
    | inr p => exact Or.inr ⟨_, p, by lib_ring⟩
  antisym := fun x y h1 h2 => by
    cases h1 with
    | intro d hd => cases h2 with
      | intro e he =>
        have hde : e = ratR.neg d := by
          have s : ratR.add d e = ratR.zero := by
            have : ratR.add d e = ratR.add (ratR.add (ratR.add x d) e) (ratR.neg x) := by lib_ring
            rw [this, hd.2, he.2]; lib_ring
          have : e = ratR.add (ratR.add d e) (ratR.neg d) := by lib_ring
          rw [this, s]; lib_ring
        have d0 : d = ratR.zero := rat_antisymm d hd.1 (by rw [← hde]; exact he.1)
        rw [← hd.2, d0]; lib_ring
  noZD := rat_noZD

theorem model_rat (a : Nat → Nat → LibRat.Q) (h : LibRat.Q) (m N : Nat) (hh : ratOrd.nn h)
    (h0 : ∀ t, a t 0 = LibRat.ratR.zero) (hz : ∀ t n, N + 1 ≤ n → a t n = LibRat.ratR.zero)
    (step : ∀ t n, LibRat.ratR.add (a (t + 1) (n + 1)) (LibRat.ratR.neg (a t (n + 1)))
      = LibRat.ratR.mul h (LibRat.ratR.add (LibRat.ratR.neg (LibRat.ratR.mul (castN LibRat.ratR 3)
          (LibRat.ratR.mul (P4 LibRat.ratR (n + 1)) (LibRat.ratR.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN LibRat.ratR (P2 LibRat.ratR) (fun i => LibRat.ratR.add (a (t + 1) i) (a t i)) n)))
    (hA2 : Le LibRat.ratR ratOrd.toCone (four LibRat.ratR (E0 LibRat.ratR a N))
      (LibRat.ratR.mul (castN LibRat.ratR m) (castN LibRat.ratR m))) :
    ∀ t, Le LibRat.ratR ratOrd.toCone (Ew LibRat.ratR (P4 LibRat.ratR) (a t) N)
      (LibRat.ratR.add (Ew LibRat.ratR (P4 LibRat.ratR) (a 0) N)
        (sumN LibRat.ratR (fun _ => LibRat.ratR.mul h
          (headB LibRat.ratR (P4 LibRat.ratR) (P2 LibRat.ratR) (four LibRat.ratR (E0 LibRat.ratR a N))
            (castN LibRat.ratR m) m N)) t)) :=
  model_gen LibRat.ratR ratOrd a h m N hh h0 hz step hA2

end RatModel

#print axioms RatModel.p4_sq
#print axioms RatModel.crit_g
#print axioms RatModel.nn_one'
#print axioms RatModel.nn_cast
#print axioms RatModel.nn_pw
#print axioms RatModel.cast_add
#print axioms RatModel.one_le_p2
#print axioms RatModel.cast_mono
#print axioms RatModel.cast_le_p2
#print axioms RatModel.nn_qq_g
#print axioms RatModel.model_gen
#print axioms RatModel.ratOrd
#print axioms RatModel.model_rat

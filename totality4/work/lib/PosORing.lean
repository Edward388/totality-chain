/-
  lib/PosORing.lean — T46 shared library: an ordered ring from a total, antisymmetric positive cone without zero divisors.

    ofPos      (K, P : LibCS.Pos K) with x ≥ 0 ∨ −x ≥ 0, (x ≥ 0 ∧ −x ≥ 0 ⇒ x = 0), NoZD  ⇒  YMChain.ORing K   (a ≤ b :⇔ P.nn (b − a))
    ratO       the rationals (RatField.ratPos)       rat_dec   x = 0 ∨ x ≠ 0
    rat_one_ne, newton_rat   1 ≠ 0; Newton's inequality for every list of rationals
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RatField
import lib.NewtonAll

namespace LibPosORing
open DetChain LibRing LibCS YMChain

variable {R : Type} (K : CRing R) (P : Pos K)
  (htot : ∀ x, P.nn x ∨ P.nn (K.neg x)) (hanti : ∀ x, P.nn x → P.nn (K.neg x) → x = K.zero) (hnz : NoZD K)

theorem nn_eq {x y : R} (h : x = y) (hx : P.nn x) : P.nn y := h ▸ hx

def ofPos : ORing K where
  le a b := P.nn (K.add b (K.neg a))
  le_refl a := nn_eq K P (show K.zero = K.add a (K.neg a) by lib_ring) P.nn_zero
  le_trans a b c hab hbc := nn_eq K P (by lib_ring) (P.nn_add _ _ hab hbc)
  le_antisymm a b hab hba := by
    have h := hanti _ hab (nn_eq K P (show K.add a (K.neg b) = K.neg (K.add b (K.neg a)) by lib_ring) hba)
    have : b = K.add (K.add b (K.neg a)) a := by lib_ring
    rw [this, h]; lib_ring
  le_total a b := by
    rcases htot (K.add b (K.neg a)) with h | h
    · exact Or.inl h
    · exact Or.inr (nn_eq K P (show K.neg (K.add b (K.neg a)) = K.add a (K.neg b) by lib_ring) h)
  add_le_add a b c d hab hcd := nn_eq K P (show K.add (K.add b (K.neg a)) (K.add d (K.neg c)) = K.add (K.add b d) (K.neg (K.add a c)) by lib_ring)
    (P.nn_add _ _ hab hcd)
  mul_nonneg a b ha hb := nn_eq K P (show K.mul (K.add a (K.neg K.zero)) (K.add b (K.neg K.zero)) = K.add (K.mul a b) (K.neg K.zero) by lib_ring)
    (P.nn_mul _ _ ha hb)
  mul_le_mul_right a b c hab hc := nn_eq K P (show K.mul (K.add b (K.neg a)) (K.add c (K.neg K.zero)) = K.add (K.mul b c) (K.neg (K.mul a c)) by lib_ring)
    (P.nn_mul _ _ hab hc)
  pos_cancel a b c hc hc0 h := by
    rcases htot (K.add b (K.neg a)) with hba | hab
    · exact hba
    · have h1 : P.nn (K.mul (K.add b (K.neg a)) c) :=
        nn_eq K P (show K.add (K.mul b c) (K.neg (K.mul a c)) = K.mul (K.add b (K.neg a)) c by lib_ring) h
      have h2 : P.nn (K.neg (K.mul (K.add b (K.neg a)) c)) :=
        nn_eq K P (show K.mul (K.neg (K.add b (K.neg a))) (K.add c (K.neg K.zero)) = K.neg (K.mul (K.add b (K.neg a)) c) by lib_ring)
          (P.nn_mul _ _ hab hc)
      have hz := hanti _ h1 h2
      rcases hnz _ _ hz with hd | hd
      · show P.nn (K.add b (K.neg a)); rw [hd]; exact P.nn_zero
      · exact absurd hd hc0
  pos_mul_eq_zero a b _ ha h := by
    rcases hnz _ _ h with hd | hd
    · exact absurd hd ha
    · exact hd

end LibPosORing

namespace LibRatORing
open DetChain LibRing LibRat

def ratO : YMChain.ORing ratR := LibPosORing.ofPos ratR ratPos rat_total rat_antisymm rat_noZD

theorem rat_dec (x : LibRat.Q) : x = ratR.zero ∨ x ≠ ratR.zero :=
  match Int.decEq x.num 0 with
  | isTrue h => Or.inl (zero_eq x h)
  | isFalse h => Or.inr (fun e => h (num_eq_zero_of x e))

theorem rat_one_ne : ratR.one ≠ ratR.zero := fun h => Nat.noConfusion (Int.ofNat.inj (num_eq_zero_of _ h))

/-- **Newton's inequality for every list of rationals.** -/
theorem newton_rat (j m : Nat) (l : List LibRat.Q) (hl : l.length = j + 1 + m) : LibNewtonRev.NI ratR ratO j m l :=
  LibNewtonAll.newton_all ratR ratO rat_one_ne j m l hl

end LibRatORing

#print axioms LibPosORing.ofPos
#print axioms LibRatORing.ratO
#print axioms LibRatORing.rat_dec
#print axioms LibRatORing.newton_rat
#print axioms LibRatORing.rat_one_ne

#print axioms LibPosORing.nn_eq

/-
  lib/IntORing.lean — T46 shared library: the integers as a YMChain.ORing (without axioms), and Newton/Maclaurin over ℤ.

    intO          YMChain.ORing LibInt.intR with a ≤ b :⇔ ∃ n, b − a = n  (core Int.le lemmas use propext; not used)
    int_dec       a = 0 ∨ a ≠ 0
    newton_int    Newton's inequality for every list of integers (NewtonAll.newton_all at intO)
    strict_int    strict Newton for positive integers that are not all equal
  So every ORing theorem of the lib (Newton, Maclaurin, AM–GM, Cauchy–Schwarz on ORing, …) applies to integers.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntOrder
import lib.NewtonStrict
import lib.MaclaurinAll

namespace LibIntORing
open DetChain LibRing LibInt LibCS LibIntOrder YMChain

def le (a b : Int) : Prop := intPos.nn (intR.add b (intR.neg a))

theorem nn_eq {x y : Int} (h : x = y) (hx : intPos.nn x) : intPos.nn y := h ▸ hx

def intO : ORing intR where
  le := le
  le_refl a := ⟨0, by show intR.add a (intR.neg a) = intR.zero; lib_ring⟩
  le_trans a b c hab hbc := nn_eq (by show intR.add (intR.add b (intR.neg a)) (intR.add c (intR.neg b)) = intR.add c (intR.neg a); lib_ring)
    (intPos.nn_add _ _ hab hbc)
  le_antisymm a b hab hba := by
    have h := int_antisymm (intR.add b (intR.neg a)) hab (nn_eq (by show intR.add a (intR.neg b) = intR.neg (intR.add b (intR.neg a)); lib_ring) hba)
    have : b = intR.add (intR.add b (intR.neg a)) a := by lib_ring
    rw [this, h]; show a = intR.add intR.zero a; lib_ring
  le_total a b := by
    rcases int_total (intR.add b (intR.neg a)) with h | h
    · exact Or.inl h
    · exact Or.inr (nn_eq (by show intR.neg (intR.add b (intR.neg a)) = intR.add a (intR.neg b); lib_ring) h)
  add_le_add a b c d hab hcd := nn_eq (by show intR.add (intR.add b (intR.neg a)) (intR.add d (intR.neg c)) = intR.add (intR.add b d) (intR.neg (intR.add a c)); lib_ring)
    (intPos.nn_add _ _ hab hcd)
  mul_nonneg a b ha hb := nn_eq (by show intR.mul (intR.add a (intR.neg intR.zero)) (intR.add b (intR.neg intR.zero)) = intR.add (intR.mul a b) (intR.neg intR.zero); lib_ring)
    (intPos.nn_mul _ _ ha hb)
  mul_le_mul_right a b c hab hc := nn_eq (by show intR.mul (intR.add b (intR.neg a)) (intR.add c (intR.neg intR.zero)) = intR.add (intR.mul b c) (intR.neg (intR.mul a c)); lib_ring)
    (intPos.nn_mul _ _ hab hc)
  pos_cancel a b c hc hc0 h := by
    rcases int_total (intR.add b (intR.neg a)) with hba | hab
    · exact hba
    · -- (a − b)c ≥ 0 and (b − a)c ≥ 0 ⇒ (b − a)c = 0 ⇒ b = a
      have h1 : intPos.nn (intR.mul (intR.add b (intR.neg a)) c) :=
        nn_eq (by show intR.add (intR.mul b c) (intR.neg (intR.mul a c)) = intR.mul (intR.add b (intR.neg a)) c; lib_ring) h
      have h2 : intPos.nn (intR.neg (intR.mul (intR.add b (intR.neg a)) c)) :=
        nn_eq (by show intR.mul (intR.neg (intR.add b (intR.neg a))) (intR.add c (intR.neg intR.zero)) = intR.neg (intR.mul (intR.add b (intR.neg a)) c); lib_ring)
          (intPos.nn_mul _ _ hab hc)
      have hz := int_antisymm _ h1 h2
      rcases int_noZD _ _ hz with hd | hd
      · show intPos.nn (intR.add b (intR.neg a)); rw [hd]; exact ⟨0, rfl⟩
      · exact absurd hd hc0
  pos_mul_eq_zero a b _ ha h := by
    rcases int_noZD _ _ h with hd | hd
    · exact absurd hd ha
    · exact hd

theorem int_dec (a : Int) : a = intR.zero ∨ a ≠ intR.zero :=
  match Int.decEq a 0 with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

theorem one_ne : intR.one ≠ intR.zero := fun h => Nat.noConfusion (Int.ofNat.inj h)

/-- **Newton's inequality for every list of integers.** -/
theorem newton_int (j m : Nat) (l : List Int) (hl : l.length = j + 1 + m) : LibNewtonRev.NI intR intO j m l :=
  LibNewtonAll.newton_all intR intO one_ne j m l hl

/-- **Strict Newton for positive integers that are not all equal.** -/
theorem strict_int (j m : Nat) (l : List Int) (hl : l.length = j + 1 + (m + 1))
    (hx : ∀ x, List.Mem x l → intO.le intR.zero x ∧ x ≠ intR.zero) (hd : ∃ a b, List.Mem a l ∧ List.Mem b l ∧ a ≠ b) :
    intR.mul (intR.mul (intR.mul (castN intR (j + 1)) (castN intR (j + 2))) (castN intR (m + 1 + 1))) (intR.mul (LibNewton.esym intR l j) (LibNewton.esym intR l (j + 2)))
      ≠ intR.mul (intR.mul (intR.mul (castN intR (j + 1)) (castN intR (j + 1))) (castN intR (m + 1))) (intR.mul (LibNewton.esym intR l (j + 1)) (LibNewton.esym intR l (j + 1))) :=
  LibNewtonStrict.newton_strict intR intO int_dec one_ne j m l hl hx hd

/-- **Maclaurin for positive integers.** -/
theorem maclaurin_int (l : List Int) (hx : ∀ x, List.Mem x l → intO.le intR.zero x ∧ x ≠ intR.zero) :
    ∀ k, k + 1 ≤ l.length → intO.le (intR.mul (LibMaclaurinN.aseq intR l 0) (pw intR (LibMaclaurinN.aseq intR l (k + 1)) k))
      (pw intR (LibMaclaurinN.aseq intR l k) (k + 1)) :=
  LibMaclaurinAll.maclaurin_all intR intO one_ne l hx

end LibIntORing

#print axioms LibIntORing.intO
#print axioms LibIntORing.int_dec
#print axioms LibIntORing.one_ne
#print axioms LibIntORing.newton_int
#print axioms LibIntORing.strict_int
#print axioms LibIntORing.maclaurin_int

#print axioms LibIntORing.nn_eq

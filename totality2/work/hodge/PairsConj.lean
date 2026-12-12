/-
  hodge/PairsConj.lean — T41 cycle 1450 (goal G834 — done): complex conjugation preserves pair decomposability.
  For m = m' + 2 and entries in (0, m):
    gcd_pred     gcd(m − 1, m) = 1
    pairs_conj   allPairs m k (m − c) = allPairs m k c
  (m − c is the twist by m − 1 by ConjTwist.conj_twist, then PairsOrbit.pairs_orbit).

  Lean 4 core plus hodge/PairsOrbit, hodge/ConjTwist, hodge/FamIndec2 (gcd_one_of), hodge/UnitMul (one_of_dvd_one),
  hodge/BalAppend (add_cancel).
-/
import hodge.PairsOrbit
import hodge.ConjTwist

namespace PairsConj
open PairsSplit

theorem gcd_pred (m' : Nat) : Nat.gcd (m' + 1) (m' + 1 + 1) = 1 := by
  apply FamIndec2.gcd_one_of
  intro d ⟨a, ha⟩ ⟨b, hb⟩
  cases Nat.lt_or_ge a b with
  | inl hab =>
    have ⟨c, hc⟩ := Nat.le.dest hab
    rw [← hc, show d * (a + 1 + c) = d * a + d * (1 + c) by rw [show a + 1 + c = a + (1 + c) by lib_nat, Nat.mul_add],
      ← ha] at hb
    exact UnitMul.one_of_dvd_one d (1 + c) (BalAppend.add_cancel _ _ _ hb)
  | inr hba =>
    have l : d * b ≤ d * a := Nat.mul_le_mul_left d hba
    rw [← ha, ← hb] at l
    exact absurd l (Nat.not_succ_le_self _)

theorem pairs_conj (m' k : Nat) (c : List Nat) (hr : c.all (inR (m' + 1 + 1)) = true) :
    allPairs (m' + 1 + 1) k (c.map (fun x => m' + 1 + 1 - x)) = allPairs (m' + 1 + 1) k c := by
  rw [← ConjTwist.conj_twist (m' + 1) c hr]
  exact PairsOrbit.pairs_orbit m' (m' + 1) k c (gcd_pred m') hr

end PairsConj

#print axioms PairsConj.gcd_pred
#print axioms PairsConj.pairs_conj

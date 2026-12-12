/-
  hodge/OrbitGood.lean — T41 cycle 316 (goal G54): a balanced irreducible character with entries < m has a whole
  Galois orbit of balanced irreducible characters; applied to the d = 5 family (APDoubleAll5).

  Lean 4 core plus hodge/TwistBal (bal_twist, tw), hodge/TwistIndec (indec_twist), hodge/APDoubleAll5.
-/
import hodge.TwistIndec
import hodge.APDoubleAll5

namespace OrbitGood
open Indecomp TwistBal TwistIndec

theorem orbit_good (m' t : Nat) (ht : Nat.gcd t (m' + 1 + 1) = 1) (c : List Nat)
    (hlt : c.all (fun x => Nat.blt x (m' + 1 + 1)) = true)
    (hb : bal (m' + 1 + 1) c = true) (hi : indec (m' + 1 + 1) c = true) :
    bal (m' + 1 + 1) (tw (m' + 1 + 1) t c) = true ∧ indec (m' + 1 + 1) (tw (m' + 1 + 1) t c) = true :=
  ⟨bal_twist _ t (Nat.succ_pos _) ht c hb, indec_twist m' t ht c hlt hi⟩

/-- **The whole orbit of the d = 5 character (p = 10 + 2r) is balanced and irreducible.** -/
theorem d5e_orbit (r t : Nat) (ht : Nat.gcd t (98 + 20 * r + 1 + 1) = 1) :
    bal (98 + 20 * r + 1 + 1) (tw (98 + 20 * r + 1 + 1) t (APDoubleIrr5.coE.map (APDoubleIrr5.evE r))) = true ∧
    indec (98 + 20 * r + 1 + 1) (tw (98 + 20 * r + 1 + 1) t (APDoubleIrr5.coE.map (APDoubleIrr5.evE r))) = true := by
  have ⟨h1, h2⟩ := APDoubleAll5.d5e_both r
  have e : 50 + 10 * r + (50 + 10 * r) = 98 + 20 * r + 1 + 1 := by lib_nat
  rw [e] at h1
  have hlt : (APDoubleIrr5.coE.map (APDoubleIrr5.evE r)).all (fun x => Nat.blt x (98 + 20 * r + 1 + 1)) = true := by
    have := (APDoubleIrr5.okRow_parts 51 10 100 20 APDoubleIrr5.coE APDoubleIrr5.coE_ok.1).2
    have s := APPairIrrGen.small_lt 100 20 r _ this
    rw [APDoubleIrr5.map_map', show 100 + 20 * r = 98 + 20 * r + 1 + 1 by lib_nat] at s
    exact s
  exact orbit_good _ t ht _ hlt h1 h2

end OrbitGood

#print axioms OrbitGood.orbit_good
#print axioms OrbitGood.d5e_orbit

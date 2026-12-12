/-
  hodge/PairsOrbit.lean — T41 cycle 1448 (goal G833 — done): "union of complementary pairs" is constant on Galois
  orbits. For m = m' + 2, a unit t and entries in (0, m):
    inR_lt       entries in (0, m) are < m
    pairs_orbit  allPairs m k (t·c) = allPairs m k c
  (forward: TwistPairs.twist_pairs; backward: twist by the inverse v of t, TwistIndec.inv_unit / untwist).
  So badP is a union of Galois orbits and one representative per orbit decides it.

  Lean 4 core plus hodge/TwistPairs, hodge/TwistIndec (inv_unit, untwist), hodge/TwistHalf (twist_inR).
-/
import hodge.TwistPairs
import hodge.TwistIndec

namespace PairsOrbit
open PairsSplit

theorem inR_lt (m : Nat) : ∀ c : List Nat, c.all (inR m) = true → c.all (fun x => Nat.blt x m) = true
  | [], _ => rfl
  | x :: c, h => by
    have h' : (inR m x && c.all (inR m)) = true := h
    show (Nat.blt x m && c.all (fun x => Nat.blt x m)) = true
    rw [andR (andL h'), inR_lt m c (andR h')]
    rfl

theorem pairs_orbit (m' t k : Nat) (c : List Nat) (hg : Nat.gcd t (m' + 1 + 1) = 1) (hr : c.all (inR (m' + 1 + 1)) = true) :
    allPairs (m' + 1 + 1) k (GaloisOrbit.twist (m' + 1 + 1) t c) = allPairs (m' + 1 + 1) k c := by
  cases h : allPairs (m' + 1 + 1) k c with
  | true => exact TwistPairs.twist_pairs m' t hg k c hr h
  | false =>
    cases h2 : allPairs (m' + 1 + 1) k (GaloisOrbit.twist (m' + 1 + 1) t c) with
    | false => rfl
    | true =>
      have ⟨v, hv⟩ := UnitInv.inverse t m' hg
      have hvu := TwistIndec.inv_unit v t _ (Nat.succ_pos _) hv
      have hr2 := TwistHalf.twist_inR (m' + 1) t hg c hr
      have b := TwistPairs.twist_pairs m' v hvu k _ hr2 h2
      have u := TwistIndec.untwist (m' + 1 + 1) t v (Nat.succ_pos _) hv c (inR_lt _ c hr)
      have u' : GaloisOrbit.twist (m' + 1 + 1) v (GaloisOrbit.twist (m' + 1 + 1) t c) = c := u
      rw [u', h] at b
      exact Bool.noConfusion b

end PairsOrbit

#print axioms PairsOrbit.inR_lt
#print axioms PairsOrbit.pairs_orbit

/-
  T330 piece 2762. found/Pnp2762 -- H67 path (i), piece K6f-21d4: the PrefL oracle finds the fill witness.
  The oracle Pq n L f ps u asks PrefL on the honest input with prefix u and witness length L - |u|. By
  Pnp2761.pref_iff it is a prefix oracle for QW n L f ps on all prefixes of length at most L (pq_ok, pq_ok'), so by
  Pnp2760.srch_V0 the code found by the greedy search with this oracle satisfies the fill condition of
  Pnp2758.good_setW1 (pref_V0). Subtraction is handled by add_sub' and ss without the propext-carrying core lemmas.
    * ss, add_sub', Qps, Pq, pq_ok, pq_ok', pref_V0.
  CIC dependence: none.
-/
import found.Pnp2761
namespace Found.Pnp2762
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp2512 (NG)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2665 (RW toV)
open Found.Pnp2673 (pairsOf)
open Found.Pnp2759 (Ext srch)
open Found.Pnp2760 (QW)
open Found.Pnp2761 (PrefL pIn)

theorem ss (b : Nat) : forall a : Nat, (b + 1) - (a + 1) = b - a
  | 0 => rfl
  | a + 1 => congrArg Nat.pred (ss b a)

theorem add_sub' : forall (b a : Nat), a ≤ b -> a + (b - a) = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | b + 1, 0, _ => Nat.zero_add (b + 1)
  | b + 1, a + 1, h => by
    rw [ss b a, Nat.succ_add, add_sub' b a (Nat.le_of_succ_le_succ h)]

/-- The code of the pairs (z, f z) for z in ps. -/
def Qps (f : List Bool -> Bool) (ps : List (List Bool)) : List Bool := enc (tr (pairsOf f ps).length) (Found.Pnp2629.pchain (pairsOf f ps))

/-- The PrefL oracle on prefixes. -/
def Pq (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) (u : List Bool) : Bool :=
  PrefL (pIn n L (Qps f ps) u (L - u.length))

theorem pq_ok (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) :
    forall u, u.length ≤ L -> Pq n L f ps u = true -> Ext L (QW n L f ps) u :=
  fun u hu h => (Found.Pnp2761.pref_iff n L f ps u (L - u.length) (add_sub' L u.length hu)).mp h

theorem pq_ok' (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) :
    forall u, u.length ≤ L -> Ext L (QW n L f ps) u -> Pq n L f ps u = true :=
  fun u hu h => (Found.Pnp2761.pref_iff n L f ps u (L - u.length) (add_sub' L u.length hu)).mpr h

/-- **The PrefL search finds the fill witness.** -/
theorem pref_V0 (n L : Nat) (f : List Bool -> Bool) (ps : List (List Bool)) :
    List.Mem (toV L (srch (Pq n L f ps) L [])) (filt (rightAll f ps) (RW n L L)) \/ filt (rightAll f ps) (RW n L L) = [] :=
  Found.Pnp2760.srch_V0 n L f ps (Pq n L f ps) (pq_ok n L f ps) (pq_ok' n L f ps)

end Found.Pnp2762

#print axioms Found.Pnp2762.ss
#print axioms Found.Pnp2762.add_sub'
#print axioms Found.Pnp2762.pq_ok
#print axioms Found.Pnp2762.pq_ok'
#print axioms Found.Pnp2762.pref_V0

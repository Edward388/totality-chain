/-
  hodge/PermInv.lean — T41 cycle 162: the Hodge condition depends only on the multiset of entries, every m.

  Lean 4 core plus hodge/HodgeIff (HodgeList, lsumL), hodge/FermatGens (tsum), lib/Semi.
    lsumL_perm    a ~ b (List.Perm)  ⇒  Σ_a g = Σ_b g
    tsum_perm     a ~ b  ⇒  T_t(a) = T_t(b)
    hodge_perm    a ~ b, a Hodge  ⇒  b Hodge
  With PairCancel and HalfEntry this lets a pair or the entry m/2 be removed from any position, e.g. 31 from
  (1, 31, 33, 35, 39, 47) at m = 62.
-/
import hodge.HodgeIff
import hodge.FermatGens
import lib.Semi

namespace PermInv
open FTAChain FrobChain QRChain ESChain FermatPrime FermatFull HodgeChain HodgeIff FermatGens

theorem lsumL_perm (g : Nat → Nat) {a b : List Nat} (h : a.Perm b) : lsumL g a = lsumL g b := by
  induction h with
  | nil => rfl
  | cons x _ ih => show g x + lsumL g _ = g x + lsumL g _; rw [ih]
  | swap x y l => show g y + (g x + lsumL g l) = g x + (g y + lsumL g l); lib_nat
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem tsum_perm (m t : Nat) {a b : List Nat} (h : a.Perm b) : tsum m t a = tsum m t b := by
  induction h with
  | nil => rfl
  | cons x _ ih => show (t * x) % m + tsum m t _ = (t * x) % m + tsum m t _; rw [ih]
  | swap x y l => show (t * y) % m + ((t * x) % m + tsum m t l) = (t * x) % m + ((t * y) % m + tsum m t l); lib_nat
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **The Hodge condition is invariant under reordering.** -/
theorem hodge_perm (m : Nat) {a b : List Nat} (h : a.Perm b) (ha : HodgeList m a) : HodgeList m b := by
  intro t ht
  rw [← lsumL_perm _ h, ← lsumL_perm _ h]
  exact ha t ht

end PermInv

#print axioms PermInv.lsumL_perm
#print axioms PermInv.tsum_perm
#print axioms PermInv.hodge_perm

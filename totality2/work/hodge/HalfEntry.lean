/-
  hodge/HalfEntry.lean — T41 cycle 159: the entry m/2 is neutral for the Hodge condition, every even m.

  Lean 4 core plus hodge/HodgeIff (lsumL_append), FTAChain (rem_add_mul), QRChain (rem_of_lt,
  add_right_cancel'), ESChain (rem_eq_mod), lib/Semi. With m = 2q:
    half_mod      t odd  ⇒  ⟨t q⟩_m = q          (every odd twist fixes the entry m/2)
    half_cancel   a ++ [q] Hodge  ⇒  a Hodge     (when every unit t has ⟨t q⟩ = q)
    half_append   a Hodge  ⇒  a ++ [q] Hodge
    half62        every unit of 62 fixes 31 (rfl)
  Reading: the open character (1, 31, 33, 35, 39, 47) of m = 62 is Hodge iff its five entries without 31 are
  balanced, i.e. the entry 31 = m/2 carries no Hodge information; the obstruction sits in the odd-length rest.
-/
import hodge.HodgeIff
import lib.Semi

namespace HalfEntry
open FTAChain FrobChain QRChain ESChain FermatPrime FermatFull HodgeChain HodgeIff

theorem half_mod (q' j : Nat) : ((j + j + 1) * (q' + 1)) % ((q' + q' + 1) + 1) = q' + 1 := by
  rw [← rem_eq_mod, show (j + j + 1) * (q' + 1) = j * ((q' + q' + 1) + 1) + (q' + 1) by lib_nat,
    rem_add_mul]
  exact rem_of_lt _ _ (by
    show q' + 1 < (q' + q' + 1) + 1
    exact Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_left q' q')))

theorem half_cancel (q' : Nat) (a : List Nat)
    (hfix : ∀ t, t ∈ FermatPrime.units ((q' + q' + 1) + 1) → (t * (q' + 1)) % ((q' + q' + 1) + 1) = q' + 1)
    (h : HodgeList ((q' + q' + 1) + 1) (a ++ [q' + 1])) : HodgeList ((q' + q' + 1) + 1) a := by
  intro t ht
  have e := h t ht
  rw [lsumL_append, lsumL_append] at e
  have e' : lsumL (fun i => 2 * (t * i % ((q' + q' + 1) + 1))) a + ((q' + q' + 1) + 1)
      = lsumL (fun _ => (q' + q' + 1) + 1) a + ((q' + q' + 1) + 1) := by
    have l : lsumL (fun i => 2 * (t * i % ((q' + q' + 1) + 1))) [q' + 1] = (q' + q' + 1) + 1 := by
      show 2 * (t * (q' + 1) % ((q' + q' + 1) + 1)) + 0 = (q' + q' + 1) + 1
      rw [hfix t ht]; lib_nat
    have r : lsumL (fun _ => (q' + q' + 1) + 1) [q' + 1] = (q' + q' + 1) + 1 := by
      show (q' + q' + 1) + 1 + 0 = (q' + q' + 1) + 1; rfl
    rw [l, r] at e; exact e
  exact add_right_cancel' _ _ _ e'

theorem half_append (q' : Nat) (a : List Nat)
    (hfix : ∀ t, t ∈ FermatPrime.units ((q' + q' + 1) + 1) → (t * (q' + 1)) % ((q' + q' + 1) + 1) = q' + 1)
    (h : HodgeList ((q' + q' + 1) + 1) a) : HodgeList ((q' + q' + 1) + 1) (a ++ [q' + 1]) := by
  intro t ht
  rw [lsumL_append, lsumL_append, h t ht]
  show lsumL (fun _ => (q' + q' + 1) + 1) a + (2 * (t * (q' + 1) % ((q' + q' + 1) + 1)) + 0)
      = lsumL (fun _ => (q' + q' + 1) + 1) a + ((q' + q' + 1) + 1 + 0)
  rw [hfix t ht]; lib_nat

def fix62 : Bool := (FermatPrime.units 62).all (fun t => Nat.beq ((t * 31) % 62) 31)
theorem fix62_ok : fix62 = true := rfl

theorem half62 : ∀ t, t ∈ FermatPrime.units ((30 + 30 + 1) + 1) → (t * (30 + 1)) % ((30 + 30 + 1) + 1) = 30 + 1 :=
  fun t ht => Nat.eq_of_beq_eq_true (all_mem _ (FermatPrime.units 62) fix62_ok t ht)

end HalfEntry

#print axioms HalfEntry.half_mod
#print axioms HalfEntry.half_cancel
#print axioms HalfEntry.half_append
#print axioms HalfEntry.fix62_ok
#print axioms HalfEntry.half62

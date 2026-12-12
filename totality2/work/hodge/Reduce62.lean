/-
  hodge/Reduce62.lean — T41 cycle 165: the open character of m = 62 reduced to a balanced 5-list.

  Lean 4 core plus hodge/HalfEntry (half_cancel, half62), hodge/PermInv (hodge_perm), hodge/HodgeIff (all_mem).
    c62_hodge     (1, 31, 33, 35, 39, 47) satisfies Shioda's condition at every unit of 62 (rfl)
    rest62        (1, 33, 35, 39, 47) is balanced: 2T_t = 5·62 at every unit t, i.e. T_t = 155
  The certified open character of OpenCert62 is the neutral entry 31 plus an odd-length balanced list: its
  arithmetic content (the Hodge sums) sits entirely in this 5-list.
-/
import hodge.HalfEntry
import hodge.PermInv

namespace Reduce62
open FTAChain FrobChain QRChain ESChain FermatPrime FermatFull HodgeChain HodgeIff

def c62 : List Nat := [1, 31, 33, 35, 39, 47]
def r62 : List Nat := [1, 33, 35, 39, 47]

def chk : Bool := (FermatPrime.units 62).all (fun t =>
  Nat.beq (lsumL (fun i => 2 * (t * i % 62)) c62) (lsumL (fun _ => 62) c62))
theorem chk_ok : chk = true := rfl

theorem c62_hodge : HodgeList 62 c62 := fun t ht =>
  Nat.eq_of_beq_eq_true (all_mem _ (FermatPrime.units 62) chk_ok t ht)

theorem perm62 : c62.Perm (r62 ++ [31]) :=
  List.Perm.cons 1 ((List.Perm.swap 33 31 _).trans (List.Perm.cons 33 ((List.Perm.swap 35 31 _).trans
    (List.Perm.cons 35 ((List.Perm.swap 39 31 _).trans (List.Perm.cons 39 (List.Perm.swap 47 31 _)))))))

/-- **The rest of the m = 62 open character is balanced.** -/
theorem rest62 : HodgeList ((30 + 30 + 1) + 1) r62 :=
  HalfEntry.half_cancel 30 r62 HalfEntry.half62 (PermInv.hodge_perm 62 perm62 c62_hodge)

end Reduce62

#print axioms Reduce62.chk_ok
#print axioms Reduce62.c62_hodge
#print axioms Reduce62.perm62
#print axioms Reduce62.rest62

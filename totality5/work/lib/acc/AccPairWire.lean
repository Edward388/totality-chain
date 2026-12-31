/-
  lib/acc/AccPairWire.lean — T46 shared library, P vs NP cell 5' (round 486, W62a in wires). The number of blocks a
  gate touches is at most its fan-in (nonzero weights mod 6 among the first 6k inputs): tch_le_fanin. Hence every
  depth-2 MOD_6 circuit C2 computing AccPairFk.fk whose gates have fan-in at most F has k*k <= k + F*W, W the total
  fan-in (dep2_fkW): with n = 6k inputs, W >= (n^2/36 - n/6)/F.
    fanin, ind_or, ind_any, gsum_shift, tch_le_fanin, dep2_fkW
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairFk
import lib.acc.AccPairTouch3
namespace LibAccPairWire
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccRowSig (C2)
open LibAccPairTouch (tch anyT)
open LibAccPairTouch3 (nz)
open LibAccPairFk (fk dep2_fkF)

/-- fan-in: nonzero weights mod 6 among the first N inputs. -/
def fanin (a : Nat → Nat) (N : Nat) : Nat := gsum (fun j => ind (nz (a j))) N

theorem ind_or (p q : Bool) : ind (p || q) ≤ ind p + ind q := by
  cases p <;> cases q <;> decide

theorem ind_any (p : Nat → Bool) : ∀ N, ind (anyT p N) ≤ gsum (fun t => ind (p t)) N
  | 0 => Nat.zero_le _
  | N + 1 => Nat.le_trans (ind_or (anyT p N) (p N)) (Nat.add_le_add_right (ind_any p N) _)

theorem gsum_shift (f : Nat → Nat) (m : Nat) : ∀ n, gsum f (m + n) = gsum f m + gsum (fun t => f (m + t)) n
  | 0 => rfl
  | n + 1 => by
    show gsum f (m + n) + f (m + n) = gsum f m + (gsum (fun t => f (m + t)) n + f (m + n))
    rw [gsum_shift f m n, Nat.add_assoc]

theorem tch_le_fanin (a : Nat → Nat) : ∀ k, gsum (fun b => ind (tch a b)) k ≤ fanin a (6 * k)
  | 0 => Nat.zero_le _
  | k + 1 => by
    show gsum (fun b => ind (tch a b)) k + ind (tch a k) ≤ gsum (fun j => ind (nz (a j))) (6 * k + 6)
    rw [gsum_shift]
    exact Nat.add_le_add (tch_le_fanin a k) (ind_any _ 6)

/-- **Depth-2 MOD_6 circuits for fk, in wires.** -/
theorem dep2_fkW (n r k F : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C2 n r a h T x = fk x k)
    (hF : ∀ g, g < r → fanin (a g) (6 * k) ≤ F) :
    k * k ≤ k + F * gsum (fun g => fanin (a g) (6 * k)) r := by
  have p := dep2_fkF n r k F a h T hC (fun g hg => Nat.le_trans (tch_le_fanin (a g) k) (hF g hg))
  exact Nat.le_trans p (Nat.add_le_add_left (Nat.mul_le_mul_left F
    (gsum_le _ _ r (fun g _ => tch_le_fanin (a g) k))) k)

end LibAccPairWire

#print axioms LibAccPairWire.ind_or
#print axioms LibAccPairWire.ind_any
#print axioms LibAccPairWire.gsum_shift
#print axioms LibAccPairWire.tch_le_fanin
#print axioms LibAccPairWire.dep2_fkW

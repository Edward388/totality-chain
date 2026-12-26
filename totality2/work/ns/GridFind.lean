/-
  ns/GridFind.lean — T37 goal NS-CN1c-9e4j (3q3) (the grid point as data): if some grid list v (length n, entries
  <= Mx) has |F v q| <= b for every q < n, then a search through the enumeration ns/Kuhn8.allL (Mx + 1) n with a
  Boolean test (bleQ) returns such a list as data, with no choice principle (ns/FindW). Applied to
  F v q = Fq(gs(clv v))_q and b = L/lam of ns/GridCNIn.cn_grid_fq_in, this gives the CN step coefficients as a
  function of the datum.
    bdB, bd_of, bdB_of       the Boolean test of |x| <= b
    allB, allB_of, of_allB   a Boolean "for all q < n"
    allLt_of                 entries <= Mx give membership data for allL (Mx + 1)
    find_grid                the search
  Lean 4 core plus ns/FindW, ns/Kuhn8, ns/GridFix, hodge/BleOf, hodge/PpLip. Proofs by hand.
-/
import ns.FindW
import ns.Kuhn8
import ns.GridFix
import hodge.BleOf
import hodge.PpLip
import ns.BdLip

namespace GridFind
open LibRat LibRing Kuhn3 BdLip QBle

local notation "A" => ratR.add
local notation "N" => ratR.neg

/-- The Boolean test of |x| <= b. -/
def bdB (x b : Q) : Bool := bleQ zeroQ (A b (N x)) && bleQ zeroQ (A b x)

theorem and_t : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | true, false, h => Bool.noConfusion h
  | false, _, h => Bool.noConfusion h

theorem nn_of_t (x : Q) (h : bleQ zeroQ x = true) : ratPos.nn x :=
  match BleOf.ble_cases zeroQ x with
  | Or.inl p => PpLip.nn_of_ble x p.2
  | Or.inr p => Bool.noConfusion (h.symm.trans p.1)

theorem bd_of (x b : Q) (h : bdB x b = true) : Bd x b := ⟨nn_of_t _ (and_t h).1, nn_of_t _ (and_t h).2⟩

theorem bdB_of (x b : Q) (h : Bd x b) : bdB x b = true := by
  show (bleQ zeroQ (A b (N x)) && bleQ zeroQ (A b x)) = true
  rw [GridFix.ble_of_nn _ h.1, GridFix.ble_of_nn _ h.2]
  all_goals rfl

/-- A Boolean "for all q < n". -/
def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allB f k && f k

theorem allB_of (f : Nat → Bool) : ∀ n, (∀ q, q < n → f q = true) → allB f n = true
  | 0, _ => rfl
  | k + 1, h => by
    show (allB f k && f k) = true
    rw [allB_of f k (fun q hq => h q (Nat.lt_succ_of_lt hq)), h k (Nat.lt_succ_self k)]
    all_goals rfl

theorem of_allB (f : Nat → Bool) : ∀ n, allB f n = true → ∀ q, q < n → f q = true
  | 0, _, q, hq => absurd hq (Nat.not_succ_le_zero q)
  | k + 1, h, q, hq =>
    match Nat.lt_or_ge q k with
    | Or.inl l => of_allB f k (and_t h).1 q l
    | Or.inr g => by
      have e : q = k := Nat.le_antisymm (Nat.le_of_lt_succ hq) g
      rw [e]
      exact (and_t h).2

theorem allLt_of (Mx : Nat) : ∀ v : List Nat, (∀ q, q < v.length → atN v q ≤ Mx) → Kuhn8.AllLt (Mx + 1) v
  | [], _ => trivial
  | _ :: v, h => ⟨Nat.lt_succ_of_le (h 0 (Nat.succ_pos _)),
      allLt_of Mx v (fun q hq => h (q + 1) (Nat.succ_lt_succ hq))⟩

/-- **The grid point as data.** -/
def find_grid (n Mx : Nat) (F : List Nat → Nat → Q) (b : Q)
    (h : ∃ v : List Nat, v.length = n ∧ (∀ q, q < n → atN v q ≤ Mx) ∧ ∀ q, q < n → Bd (F v q) b) :
    {v : List Nat // ∀ q, q < n → Bd (F v q) b} :=
  let r := FindW.find_w (fun v => allB (fun q => bdB (F v q) b) n) (Kuhn8.allL (Mx + 1) n)
    (Exists.elim h (fun v hv => ⟨v,
      Kuhn8.allL_mem (Mx + 1) n v hv.1 (allLt_of Mx v (by rw [hv.1]; exact hv.2.1)),
      allB_of _ n (fun q hq => bdB_of _ _ (hv.2.2 q hq))⟩))
  ⟨r.1, fun q hq => bd_of _ _ (of_allB _ n r.2.2 q hq)⟩

end GridFind

#print axioms GridFind.bdB
#print axioms GridFind.and_t
#print axioms GridFind.nn_of_t
#print axioms GridFind.bd_of
#print axioms GridFind.bdB_of
#print axioms GridFind.allB
#print axioms GridFind.allB_of
#print axioms GridFind.of_allB
#print axioms GridFind.allLt_of
#print axioms GridFind.find_grid

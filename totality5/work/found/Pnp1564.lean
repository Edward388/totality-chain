/-
  T330 piece 1564. found/Pnp1564 -- the window cell from a checked claim and the predecessor values
  (route (a)-2, PNP_MAP note 91 progress 199, step (c3-b) paths (1)+(2)): with the predecessor value
  list read along the claim predecessor list prP k C (j + 1) (as iVals of Pnp1486 is), position
  r + r + e + 1 holds the value of the claimed node (vals_at, Pnp1477). Together with rdC_clm
  (Pnp1563): when the claim of (r, e) of block j + 1 passes the universal check and is (true, u),
  cell i of register r at the start of block j + 1 is cell i - segI(bottom of u) b of register r in
  the value f u of node u; when it is (false, _), it is the cell of the first configuration
  (rdC_look).

  rdC_look.
    * rdC_look.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1563
import found.Pnp1477

namespace Found.Pnp1564

open Found.Pnp20 (Cfg)
open Found.Pnp672 (cellB)
open Found.Pnp690 (look)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp741 (dflt)
open Found.Pnp731 (nthC)
open Found.Pnp743 (rdC nthLL)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1286 (LCk clm)
open Found.Pnp1287 (tp prP)
open Found.Pnp1563 (segE)

/-- The window cell from a checked claim, read in the predecessor values. -/
theorem rdC_look (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (f : Nat -> V2) (k : Nat)
    (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j r i : Nat) (hr : r < k)
    (hck : forall w', LCk (tp b H r (segE b i (nthP (H (j + 1)) r).1) (j + 1)) (j + 1)
      (C (j + 1) r (segE b i (nthP (H (j + 1)) r).1)).1 (C (j + 1) r (segE b i (nthP (H (j + 1)) r).1)).2 w') :
    rdC c b H (mapFst (look f (prP k C (j + 1)))) (j + 1) r i =
      match clm (C (j + 1) r (segE b i (nthP (H (j + 1)) r).1)).1 (C (j + 1) r (segE b i (nthP (H (j + 1)) r).1)).2 with
      | none => cellB (c.regs r) i
      | some u => nthC (nthLL (f u).1.2 r) (i - segI b (nthP (H u) r).1 * b) := by
  rw [Found.Pnp1563.rdC_clm c b H _ (j + 1) r i _ _ hck]
  have hd : segE b i (nthP (H (j + 1)) r).1 < 2 := by
    show (match Nat.beq (segI b i) (segI b (nthP (H (j + 1)) r).1) with | true => 0 | false => 1) < 2
    cases Nat.beq (segI b i) (segI b (nthP (H (j + 1)) r).1) with
    | true => exact Nat.zero_lt_succ 1
    | false => exact Nat.lt_succ_self 1
  rw [Found.Pnp1477.vals_at f k C j r _ hr hd]
  cases h : clm (C (j + 1) r (segE b i (nthP (H (j + 1)) r).1)).1 (C (j + 1) r (segE b i (nthP (H (j + 1)) r).1)).2 with
  | none => rfl
  | some u => rfl

end Found.Pnp1564

#print axioms Found.Pnp1564.rdC_look

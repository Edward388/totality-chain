/-
  T330 piece 1563. found/Pnp1563 -- the window cell read through a checked claim (route (a)-2,
  PNP_MAP note 91 progress 198, step (c3-b) path (1)): rdC (Pnp743) reads cell i of register r at
  the start of block w from the last block before w that touched the segment of i (lastB of the
  touch predicate tp, Pnp1287), which is the bottom segment (e = 0) or the next one (e = 1). When the
  universal claim check LCk (Pnp1286) holds for every test block with the claim (fl, u) of
  (r, e), the last toucher is exactly the claim (lck_iff), so rdC is read off the claim: the first
  configuration when the claim is empty, the value of block u otherwise (rdC_clm). The direction e
  is the segment test of i against the bottom.

  segE, rdC_clm.
    * rdC_clm.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1286
import found.Pnp1287
import found.Pnp743

namespace Found.Pnp1563

open Found.Pnp20 (Cfg)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP touchH)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0 rdC nthLL)
open Found.Pnp731 (nthC)
open Found.Pnp1286 (LCk clm)
open Found.Pnp1287 (tp)

/-- The direction of cell i against the bottom segment. -/
def segE (b i bot : Nat) : Nat := match Nat.beq (segI b i) (segI b bot) with | true => 0 | false => 1

/-- The window cell read off a checked claim. -/
theorem rdC_clm (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r i : Nat)
    (fl : Bool) (u : Nat)
    (hck : forall w', LCk (tp b H r (segE b i (nthP (H w) r).1) w) w fl u w') :
    rdC c b H vals w r i =
      match clm fl u with
      | none => cellB (c.regs r) i
      | some w' => nthC (nthLL (nthA v0 vals (r + r + segE b i (nthP (H w) r).1 + 1)).2 r)
          (i - segI b (nthP (H w') r).1 * b) := by
  have e := (Found.Pnp1286.lck_iff _ w fl u).mp hck
  show (match lastB (touchH b H r (segI b (nthP (H w) r).1 + segE b i (nthP (H w) r).1)) w with
    | none => cellB (c.regs r) i
    | some w' => nthC (nthLL (nthA v0 vals (r + r + segE b i (nthP (H w) r).1 + 1)).2 r)
        (i - segI b (nthP (H w') r).1 * b)) = _
  have e' : lastB (touchH b H r (segI b (nthP (H w) r).1 + segE b i (nthP (H w) r).1)) w = clm fl u := e
  rw [e']

end Found.Pnp1563

#print axioms Found.Pnp1563.rdC_clm

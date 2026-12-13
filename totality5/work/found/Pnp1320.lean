/-
  T330 piece 1320. found/Pnp1320 -- the source of a window cell (route (a)-2, step (viii), PNP_MAP
  note 91 progress 44, part (c4): rdC (Pnp743) reads cell i of register r at the start of block w.
  With lo the bottom of the window (nthP (H w) r).1, the cell lies in the segment of lo (d = 0) or the
  next one (d = 1); srcV is the last earlier block touching that segment. srcL is the cell list it
  wrote for r (entry r + r + d + 1 of the predecessor values), or [] when there is none, and srcK the
  start of that list. When the start configuration has r empty (as Cfg.mk 0 emp), rdC is a plain
  list read: rdC i = nthC (srcL d) (i - srcK d) (rdC_src0 for the segment of lo, rdC_src1 for the
  next), which is what the checker's skip-and-decode (Pnp1318) computes).

  srcV, srcL, srcK; beq_t, beq_f, rdC_src0, rdC_src1.
    * srcV, srcL, srcK; rdC_src0, rdC_src1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1319
import found.Pnp743

namespace Found.Pnp1320

open Found.Pnp20 (Cfg)
open Found.Pnp707 (segI)
open Found.Pnp731 (nthC)
open Found.Pnp740 (nthP touchH)
open Found.Pnp692 (lastB)
open Found.Pnp743 (Val v0 rdC nthLL)
open Found.Pnp741 (nthA)

/-- The last block before w touching segment (segment of lo) + d of register r. -/
def srcV (b : Nat) (H : Nat -> List (Prod Nat Nat)) (w r d : Nat) : Option Nat :=
  lastB (touchH b H r (segI b (nthP (H w) r).1 + d)) w

/-- The cell list the source wrote for r. -/
def srcL (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r d : Nat) : List (Option Bool) :=
  match srcV b H w r d with
  | none => []
  | some _ => nthLL (nthA v0 vals (r + r + d + 1)).2 r

/-- The position of the first cell of that list. -/
def srcK (b : Nat) (H : Nat -> List (Prod Nat Nat)) (w r d : Nat) : Nat :=
  match srcV b H w r d with
  | none => 0
  | some w' => segI b (nthP (H w') r).1 * b

theorem beq_t : forall (a b : Nat), a = b -> Nat.beq a b = true
  | 0, _, h => by rw [<- h]; rfl
  | a + 1, _, h => by rw [<- h]; exact beq_t a a rfl

theorem beq_f : forall (a b : Nat), Not (a = b) -> Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => beq_f a b (fun e => h (congrArg Nat.succ e))

/-- A cell in the segment of the window bottom. -/
theorem rdC_src0 (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r i : Nat)
    (hc : c.regs r = []) (h : segI b i = segI b (nthP (H w) r).1) :
    rdC c b H vals w r i = nthC (srcL b H vals w r 0) (i - srcK b H w r 0) := by
  unfold rdC
  rw [beq_t _ _ h]
  show (match lastB (touchH b H r (segI b (nthP (H w) r).1 + 0)) w with
    | none => Found.Pnp672.cellB (c.regs r) i
    | some w' => nthC (nthLL (nthA v0 vals (r + r + 0 + 1)).2 r) (i - segI b (nthP (H w') r).1 * b)) = _
  unfold srcL srcK srcV
  rw [hc]
  cases lastB (touchH b H r (segI b (nthP (H w) r).1 + 0)) w with
  | none => rfl
  | some w' => rfl

/-- A cell in the next segment. -/
theorem rdC_src1 (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r i : Nat)
    (hc : c.regs r = []) (h : Not (segI b i = segI b (nthP (H w) r).1)) :
    rdC c b H vals w r i = nthC (srcL b H vals w r 1) (i - srcK b H w r 1) := by
  unfold rdC
  rw [beq_f _ _ h]
  show (match lastB (touchH b H r (segI b (nthP (H w) r).1 + 1)) w with
    | none => Found.Pnp672.cellB (c.regs r) i
    | some w' => nthC (nthLL (nthA v0 vals (r + r + 1 + 1)).2 r) (i - segI b (nthP (H w') r).1 * b)) = _
  unfold srcL srcK srcV
  rw [hc]
  cases lastB (touchH b H r (segI b (nthP (H w) r).1 + 1)) w with
  | none => rfl
  | some w' => rfl

end Found.Pnp1320

#print axioms Found.Pnp1320.beq_t
#print axioms Found.Pnp1320.beq_f
#print axioms Found.Pnp1320.rdC_src0
#print axioms Found.Pnp1320.rdC_src1

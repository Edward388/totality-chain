/-
  lib/acc/AccDepSupB.lean — T46 shared library (P vs NP cell 5' round 1737, block form of LibAccDepSup).
  W5 restrictions free whole blocks (25 bits of one layer), so the greedy free set is taken over blocks: the block
  support supD of output i holds block b when some input B b + j (j < B) is in the dependency support depB.
  After the greedy free set of the block supports every output reaches at most one free block (dep_flatB), and
  with the inputs outside the free blocks fixed it depends only on that block (dep_blk), which is the hypothesis
  blkDep of LibAccBlkLit.blk_lit.
    supD, supDL, memF_supD, supD_true, dep_flatB, dep_blk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepSup
import lib.acc.AccBlkLit

namespace LibAccDepSupB
set_option autoImplicit false
open LibAccW5SplitG (upG)
open LibAccW5Reach (orN)
open LibAccSmallLayer (MemF chosenL indep)
open LibAccFlatGate (memB mem_of_memB)
open LibAccFlatLayB (orN_true)
open LibAccDepSup (depB bndOK upG_dep)

/-- block support of output i. -/
def supD (G : Nat) (L : List LibAccDepGen.Lay) (B i : Nat) : Nat → Bool := fun b => orN (fun j => depB G L i (B * b + j)) B

def supDL (G : Nat) (L : List LibAccDepGen.Lay) (B : Nat) : Nat → List (Nat → Bool)
  | 0 => []
  | K + 1 => supD G L B K :: supDL G L B K

theorem memF_supD (G : Nat) (L : List LibAccDepGen.Lay) (B i : Nat) : ∀ K, i < K → MemF (supD G L B i) (supDL G L B K)
  | 0, h => absurd h (Nat.not_lt_zero i)
  | K + 1, h => by
    cases Nat.lt_or_ge i K with
    | inl hl => exact Or.inr (memF_supD G L B i K hl)
    | inr hge =>
      have : i = K := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      rw [this]; exact Or.inl rfl

theorem supD_true (G : Nat) (L : List LibAccDepGen.Lay) (B i b j : Nat) (hj : j < B) (hd : depB G L i (B * b + j) = true) :
    supD G L B i b = true :=
  orN_true _ j hd B hj

/-- **dep_flatB**: after the greedy free set of the block supports, an output reaches at most one free block. -/
theorem dep_flatB (G : Nat) (L : List LibAccDepGen.Lay) (B K n T i : Nat) (hi : i < K) (b1 b2 : Nat)
    (s1 : supD G L B i b1 = true) (s2 : supD G L B i b2 = true)
    (f1 : memB b1 (chosenL (supDL G L B K) n T n) = true) (f2 : memB b2 (chosenL (supDL G L B K) n T n) = true) :
    b1 = b2 :=
  indep (supDL G L B K) n T (supD G L B i) (memF_supD G L B i K hi) b1 b2 (mem_of_memB _ _ f1) (mem_of_memB _ _ f2) s1 s2

/-- **dep_blk**: if every input in the support of output i outside block b is fixed (equal for v and v'), the
    output depends only on block b. -/
theorem dep_blk (G : Nat) (L : List LibAccDepGen.Lay) (B b i : Nat) (hi : i < G) (hb : bndOK G L) (v v' : Nat → Nat)
    (hoff : ∀ t, depB G L i t = true → LibAccBlkLit.inBlk B b t = false → v t = v' t)
    (hon : ∀ t, LibAccBlkLit.inBlk B b t = true → v t = v' t) : upG L v i = upG L v' i :=
  upG_dep G L v v' i hi hb (fun t hd => by
    cases e : LibAccBlkLit.inBlk B b t with
    | true => exact hon t e
    | false => exact hoff t hd e)

end LibAccDepSupB

#print axioms LibAccDepSupB.memF_supD
#print axioms LibAccDepSupB.supD_true
#print axioms LibAccDepSupB.dep_flatB
#print axioms LibAccDepSupB.dep_blk

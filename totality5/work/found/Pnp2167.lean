/-
  T330 piece 2167. found/Pnp2167 -- the instruction list of the table dispatch (route (a)-2, concrete
  checker H10 step (v), part (E6) F6d). blk is one block of 16 instructions of the dispatch USelAt
  (Pnp2119): a read with three exits, an increment of the position, a jump to the target, and an
  increment on the other exit. USelS lists K blocks one after another (block i at 16 i), USelL ends them
  with the jump to the last exit. usel_of_code: a program holding USelL at o has the layout USelAt at o.

  blk, blk_len, blk_of_code, USelS, uselS_len, usel_blocks, USelL, usel_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2166

namespace Found.Pnp2167

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp802 (IIncAt)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1929 (code_app code_cons code_eq ins_eq)
open Found.Pnp1922 (IIncAtL IIncAt_of_code)
open Found.Pnp2119 (USelAt)

def blk (o k2 p t T : Nat) : List IIns :=
  .rdx k2 p (o + 8) (o + 1) (o + 9) :: (IIncAtL (o + 1) p t ++ (.base (.jmp T) :: IIncAtL (o + 9) p t))

theorem blk_len (o k2 p t T : Nat) : (blk o k2 p t T).length = 16 := rfl

theorem blk_of_code (q : List IIns) (o k2 p t T : Nat) (h : CodeAt q o (blk o k2 p t T)) :
    inthI q o = some (.rdx k2 p (o + 8) (o + 1) (o + 9)) /\ IIncAt q (o + 1) p t /\
      inthI q (o + 8) = some (.base (.jmp T)) /\ IIncAt q (o + 9) p t := by
  obtain ⟨i0, r0⟩ := code_cons q _ _ _ h
  obtain ⟨c1, r1⟩ := code_app q _ _ _ r0
  obtain ⟨i8, r8⟩ := code_cons q _ _ _ r1
  refine ⟨i0, IIncAt_of_code q _ p t c1, ins_eq q _ _ _ (Nat.add_assoc o 1 7) i8, IIncAt_of_code q _ p t (code_eq q _ _ _ ?_ r8)⟩
  show o + 1 + 7 + 1 = o + 9
  rw [Nat.add_assoc, Nat.add_assoc]

def USelS (o k2 p t : Nat) (T : Nat -> Nat) : Nat -> List IIns
  | 0 => []
  | n + 1 => USelS o k2 p t T n ++ blk (o + 16 * n) k2 p t (T n)

theorem uselS_len (o k2 p t : Nat) (T : Nat -> Nat) : forall n, (USelS o k2 p t T n).length = 16 * n
  | 0 => rfl
  | n + 1 => by
    show (USelS o k2 p t T n ++ blk (o + 16 * n) k2 p t (T n)).length = 16 * (n + 1)
    rw [Found.Pnp668.len_app, uselS_len o k2 p t T n, blk_len]
    rfl

theorem usel_blocks (q : List IIns) (o k2 p t : Nat) (T : Nat -> Nat) : forall n, CodeAt q o (USelS o k2 p t T n) ->
    forall i, i < n -> CodeAt q (o + 16 * i) (blk (o + 16 * i) k2 p t (T i))
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    obtain ⟨c1, c2⟩ := code_app q _ _ _ h
    rw [uselS_len] at c2
    cases Found.Pnp2092.lt_or_ge' i n with
    | inl l => exact usel_blocks q o k2 p t T n c1 i l
    | inr g =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
      rw [e]
      exact c2

def USelL (o k2 p t K : Nat) (T : Nat -> Nat) (P : Nat) : List IIns :=
  USelS o k2 p t T K ++ [.base (.jmp P)]

theorem usel_of_code (q : List IIns) (o k2 p t K : Nat) (T : Nat -> Nat) (P : Nat) (h : CodeAt q o (USelL o k2 p t K T P)) :
    USelAt q o k2 p t K T P := by
  obtain ⟨c1, c2⟩ := code_app q _ _ _ h
  rw [uselS_len] at c2
  have bf := fun i (hi : i < K) => blk_of_code q _ k2 p t (T i) (usel_blocks q o k2 p t T K c1 i hi)
  exact ⟨fun i hi => (bf i hi).1, fun i hi => (bf i hi).2.1, fun i hi => (bf i hi).2.2.1, fun i hi => (bf i hi).2.2.2,
    (code_cons q _ _ _ c2).1⟩

end Found.Pnp2167

#print axioms Found.Pnp2167.blk
#print axioms Found.Pnp2167.blk_len
#print axioms Found.Pnp2167.blk_of_code
#print axioms Found.Pnp2167.USelS
#print axioms Found.Pnp2167.uselS_len
#print axioms Found.Pnp2167.usel_blocks
#print axioms Found.Pnp2167.USelL
#print axioms Found.Pnp2167.usel_of_code

/-
  T330 piece 1304. found/Pnp1304 -- the clocked short-read translation (route (a)-2, step (viii),
  PNP_MAP note 91 progress 42: each instruction a of a program P on registers below T becomes a block
  of 8 instructions at w + 8 a: a pop of the clock register C (empty goes to the end E), then the
  instruction with its targets t moved to block t, w + 8 min(t, L) (L the length of P, so targets past
  it go to the exit block L). Each simulated register r has two unary counters, above Ab T r and
  below Be T r, moved by every push and pop of r, and an indexed read first tests the above counter
  (wBody). wcat lays the blocks out; placed_wcat shows that block n sits at w + 8 n, and placed_pre
  moves a placement behind a prefix).

  padJ, mnL, adr, Ab, Be, wBody, wBlk, wcat; len_app, len_padJ, len_wBody, len_wBlk, len_wcat,
  inth_appL, placed_app, placed_pre, mn_lt, mn_ge, e8, placed_wcat.
    * Ab, Be, wBlk, wcat; len_wcat, placed_wcat.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1202
import found.Pnp1289

namespace Found.Pnp1304

open Found.Pnp774 (IIns inthI)

/-- The list L sits in q from o on. -/
def PlacedAt (q : List IIns) (o : Nat) (L : List IIns) : Prop :=
  forall j, j < L.length -> inthI q (o + j) = inthI L j

theorem len_app : forall (A B : List IIns), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add B.length).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B, Nat.add_right_comm]

/-- n unreachable jumps. -/
def padJ : Nat -> List IIns
  | 0 => []
  | n + 1 => .base (.jmp 0) :: padJ n

/-- The smaller of a and L, all cases written out. -/
def mnL : Nat -> Nat -> Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a + 1, L + 1 => mnL a L + 1

/-- The address of block t: w + 8 min(t, L) (targets past the program go to the exit block L). -/
def adr (w L t : Nat) : Nat := w + 8 * mnL t L

/-- The above-m counter of simulated register r (registers T + 1 .. 2T). -/
def Ab (T r : Nat) : Nat := r + (T + 1)

/-- The below-m counter of simulated register r (registers 2T + 1 .. 3T). -/
def Be (T r : Nat) : Nat := r + (T + T + 1)

/-- The seven instructions after the clock pop of block a (block start o = w + 8 a). A push or pop
    of r also moves the counters of r: a push takes a one from the below counter if there is one and
    adds a one to the above counter otherwise, a pop does the reverse. A read tests the above counter:
    empty means at most m bits, so the read is native; otherwise the bit is put back and the read takes
    the empty branch. -/
def wBody (T w L a : Nat) : IIns -> List IIns
  | .base (.push r b) =>
    [.base (.push r b), .base (.pop (Be T r) (w + 8 * a + 3) (w + 8 * a + 4) (w + 8 * a + 4)),
     .base (.push (Ab T r) true), .base (.jmp (adr w L (a + 1))), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0)]
  | .base (.pop r e z o) =>
    [.base (.pop r (adr w L e) (w + 8 * a + 2) (w + 8 * a + 5)),
     .base (.pop (Ab T r) (w + 8 * a + 3) (w + 8 * a + 4) (w + 8 * a + 4)),
     .base (.push (Be T r) true), .base (.jmp (adr w L z)),
     .base (.pop (Ab T r) (w + 8 * a + 6) (w + 8 * a + 7) (w + 8 * a + 7)),
     .base (.push (Be T r) true), .base (.jmp (adr w L o))]
  | .base (.jmp l) => [.base (.jmp (adr w L l)), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0),
     .base (.jmp 0), .base (.jmp 0)]
  | .rdx k i e z o =>
    [.base (.pop (Ab T i) (w + 8 * a + 2) (w + 8 * a + 3) (w + 8 * a + 3)),
     .rdx k i (adr w L e) (adr w L z) (adr w L o),
     .base (.push (Ab T i) true), .base (.jmp (adr w L e)), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0)]

def wBlk (T C E w L a : Nat) (ins : IIns) : List IIns :=
  .base (.pop C E (w + 8 * a + 1) (w + 8 * a + 1)) :: wBody T w L a ins

def wcat (T C E w L : Nat) : Nat -> List IIns -> List IIns
  | _, [] => []
  | a, ins :: P => wBlk T C E w L a ins ++ wcat T C E w L (a + 1) P

theorem len_padJ : forall n, (padJ n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_padJ n)

theorem len_wBody (T w L a : Nat) : forall ins : IIns, (wBody T w L a ins).length = 7
  | .base (.push _ _) => rfl
  | .base (.pop _ _ _ _) => rfl
  | .base (.jmp _) => rfl
  | .rdx _ _ _ _ _ => rfl

theorem len_wBlk (T C E w L a : Nat) (ins : IIns) : (wBlk T C E w L a ins).length = 8 :=
  congrArg Nat.succ (len_wBody T w L a ins)

theorem len_wcat (T C E w L : Nat) : forall (a : Nat) (P : List IIns), (wcat T C E w L a P).length = 8 * P.length
  | _, [] => rfl
  | a, ins :: P => by
    show (wBlk T C E w L a ins ++ wcat T C E w L (a + 1) P).length = 8 * (P.length + 1)
    rw [len_app, len_wBlk, len_wcat T C E w L (a + 1) P, Nat.mul_succ, Nat.add_comm]

theorem inth_appL : forall (A B : List IIns) (j : Nat), j < A.length -> inthI (A ++ B) j = inthI A j
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, j + 1, h => inth_appL A B j (Nat.lt_of_succ_lt_succ h)

/-- A placement inside the left part of an append. -/
theorem placed_app (A B L : List IIns) (o : Nat) (h : PlacedAt A o L) (hl : o + L.length <= A.length) :
    PlacedAt (A ++ B) o L := fun j hj => by
  rw [inth_appL A B (o + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj o) hl)]
  exact h j hj

/-- A placement moved behind a prefix. -/
theorem placed_pre (pre B L : List IIns) (o : Nat) (h : PlacedAt B o L) : PlacedAt (pre ++ B) (pre.length + o) L :=
  fun j hj => by
    rw [Nat.add_assoc, Found.Pnp1202.inth_app pre B (o + j)]
    exact h j hj

theorem mn_lt : forall (a L : Nat), a < L -> mnL a L = a
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, L + 1, h => congrArg Nat.succ (mn_lt a L (Nat.lt_of_succ_lt_succ h))

theorem mn_ge : forall (a L : Nat), L <= a -> mnL a L = L
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, L + 1, h => congrArg Nat.succ (mn_ge a L (Nat.le_of_succ_le_succ h))

theorem e8 (n : Nat) : 8 + 8 * n = 8 * (n + 1) := by
  rw [Nat.mul_succ, Nat.add_comm]

/-- Block n of P sits at 8 n. -/
theorem placed_wcat (T C E w L : Nat) : forall (P : List IIns) (a n : Nat) (ins : IIns), inthI P n = some ins ->
    PlacedAt (wcat T C E w L a P) (8 * n) (wBlk T C E w L (a + n) ins)
  | [], _, _, _, h => nomatch h
  | i :: P, a, 0, ins, h => by
    cases h
    show PlacedAt (wBlk T C E w L a i ++ wcat T C E w L (a + 1) P) (8 * 0) (wBlk T C E w L (a + 0) i)
    exact placed_app _ _ _ _ (fun j _ => by rw [Nat.mul_zero, Nat.zero_add]; rfl) (Nat.le_of_eq (by rw [Nat.mul_zero, Nat.zero_add]; rfl))
  | i :: P, a, n + 1, ins, h => by
    have ih := placed_wcat T C E w L P (a + 1) n ins h
    have hp := placed_pre (wBlk T C E w L a i) (wcat T C E w L (a + 1) P) _ _ ih
    rw [len_wBlk, e8, Nat.add_assoc, Nat.add_comm 1 n] at hp
    exact hp

end Found.Pnp1304

#print axioms Found.Pnp1304.len_app
#print axioms Found.Pnp1304.len_padJ
#print axioms Found.Pnp1304.len_wBody
#print axioms Found.Pnp1304.len_wBlk
#print axioms Found.Pnp1304.len_wcat
#print axioms Found.Pnp1304.inth_appL
#print axioms Found.Pnp1304.placed_app
#print axioms Found.Pnp1304.placed_pre
#print axioms Found.Pnp1304.mn_lt
#print axioms Found.Pnp1304.mn_ge
#print axioms Found.Pnp1304.e8
#print axioms Found.Pnp1304.placed_wcat

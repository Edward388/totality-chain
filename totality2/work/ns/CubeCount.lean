/-
  ns/CubeCount.lean — T37 cycle 945 (goal G624c, piece 4): counting lattice modes in a cube.
  The integers with |x| ≤ n form an explicit list of length 2n + 1, the cube [−n, n]³ ⊂ ℤ³ an explicit list of
  length (2n + 1)·((2n + 1)·(2n + 1)), and so (NodupLen.len_le) any duplicate-free list of modes k with
  |k|_∞ ≤ n has at most (2n + 1)³ members.

  Lean 4 core plus ns/NodupLen; own list lemmas (core List.length_map / length_append use propext).
-/
import ns.NodupLen

namespace CubeCount

abbrev Mode := Int × Int × Int

/-- the integers of absolute value at most n -/
def ilist : Nat → List Int
  | 0 => [0]
  | n + 1 => Int.ofNat (n + 1) :: Int.negSucc n :: ilist n

theorem ilist_len : ∀ n, (ilist n).length = 2 * n + 1
  | 0 => rfl
  | n + 1 => by
    show (ilist n).length + 1 + 1 = 2 * (n + 1) + 1
    rw [ilist_len n]; rfl

theorem le_succ_cases {a n : Nat} (h : a ≤ n + 1) : a = n + 1 ∨ a ≤ n := by
  cases Nat.eq_or_lt_of_le h with
  | inl e => exact Or.inl e
  | inr l => exact Or.inr (Nat.le_of_lt_succ l)

theorem mem_ilist : ∀ (n : Nat) (x : Int), x.natAbs ≤ n → x ∈ ilist n
  | 0, x, h => by
    have h0 : x.natAbs = 0 := Nat.eq_zero_of_le_zero h
    have e : x = 0 := by
      cases x with
      | ofNat k =>
        have : k = 0 := h0
        rw [this]; rfl
      | negSucc k => exact nomatch h0
    rw [e]; exact List.Mem.head _
  | n + 1, x, h => by
    cases le_succ_cases h with
    | inl e =>
      cases x with
      | ofNat k =>
        have : k = n + 1 := e
        rw [this]; exact List.Mem.head _
      | negSucc k =>
        have : k + 1 = n + 1 := e
        have hk : k = n := Nat.succ.inj this
        rw [hk]; exact List.Mem.tail _ (List.Mem.head _)
    | inr l => exact List.Mem.tail _ (List.Mem.tail _ (mem_ilist n x l))

theorem len_app {β : Type} : ∀ (l m : List β), (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [len_app l m, Nat.add_right_comm]

def row (a b : Int) : List Int → List Mode
  | [] => []
  | c :: cs => (a, b, c) :: row a b cs

def plane (a : Int) (M : List Int) : List Int → List Mode
  | [] => []
  | b :: bs => row a b M ++ plane a M bs

def cube (M : List Int) : List Int → List Mode
  | [] => []
  | a :: as => plane a M M ++ cube M as

theorem row_len (a b : Int) : ∀ (M : List Int), (row a b M).length = M.length
  | [] => rfl
  | _ :: cs => by
    show (row a b cs).length + 1 = cs.length + 1
    rw [row_len a b cs]

theorem plane_len (a : Int) (M : List Int) : ∀ (B : List Int), (plane a M B).length = B.length * M.length
  | [] => (Nat.zero_mul _).symm
  | _ :: bs => by
    show (row a _ M ++ plane a M bs).length = (bs.length + 1) * M.length
    rw [len_app, row_len, plane_len a M bs, Nat.succ_mul, Nat.add_comm]

theorem cube_len (M : List Int) : ∀ (A : List Int), (cube M A).length = A.length * (M.length * M.length)
  | [] => (Nat.zero_mul _).symm
  | _ :: as => by
    show (plane _ M M ++ cube M as).length = (as.length + 1) * (M.length * M.length)
    rw [len_app, plane_len, cube_len M as, Nat.succ_mul, Nat.add_comm]

theorem mem_row (a b c : Int) : ∀ (M : List Int), c ∈ M → (a, b, c) ∈ row a b M
  | [], h => nomatch h
  | _ :: cs, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_row a b c cs h')

theorem mem_plane (a b c : Int) (M : List Int) (hc : c ∈ M) : ∀ (B : List Int), b ∈ B → (a, b, c) ∈ plane a M B
  | [], h => nomatch h
  | _ :: bs, h => by
    cases h with
    | head => exact List.mem_append_left _ (mem_row a _ c M hc)
    | tail _ h' => exact List.mem_append_right _ (mem_plane a b c M hc bs h')

theorem mem_cube (a b c : Int) (M : List Int) (hb : b ∈ M) (hc : c ∈ M) :
    ∀ (A : List Int), a ∈ A → (a, b, c) ∈ cube M A
  | [], h => nomatch h
  | _ :: as, h => by
    cases h with
    | head => exact List.mem_append_left _ (mem_plane _ b c M hc M hb)
    | tail _ h' => exact List.mem_append_right _ (mem_cube a b c M hb hc as h')

/-- the sup norm bound |k|_∞ ≤ n -/
def InCube (n : Nat) (k : Mode) : Prop := k.1.natAbs ≤ n ∧ k.2.1.natAbs ≤ n ∧ k.2.2.natAbs ≤ n

/-- at most (2n + 1)³ distinct modes have |k|_∞ ≤ n -/
theorem count_cube (n : Nat) (l : List Mode) (hd : List.Pairwise (fun a b => a ≠ b) l)
    (hc : ∀ k, k ∈ l → InCube n k) :
    l.length ≤ (2 * n + 1) * ((2 * n + 1) * (2 * n + 1)) := by
  have h := NodupLen.len_le l (cube (ilist n) (ilist n)) hd (fun k hk => by
    have q := hc k hk
    exact mem_cube k.1 k.2.1 k.2.2 (ilist n) (mem_ilist n _ q.2.1) (mem_ilist n _ q.2.2) (ilist n)
      (mem_ilist n _ q.1))
  rw [cube_len, ilist_len] at h
  exact h

end CubeCount

#print axioms CubeCount.ilist_len
#print axioms CubeCount.mem_ilist
#print axioms CubeCount.cube_len
#print axioms CubeCount.mem_cube
#print axioms CubeCount.count_cube

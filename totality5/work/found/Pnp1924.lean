/-
  T330 piece 1924. found/Pnp1924 -- generated instruction lists of the checker's length-L leaf layouts
  (route (a)-2, PNP_MAP note 91 progress 595, concrete checker H10-d): rep f n is the list of blocks
  f 0, ..., f (n - 1); when every block has c instructions it has c * n of them (rep_len) and its
  instruction c * j + r is instruction r of block j (rep_at). With it, the ladder LadAt (Pnp1505: a jump
  at Z, then L rungs push u true / jump back two at Z + 2 (a + 1)) and the dispatcher DispAt (Pnp1327: L
  pops then an exit jump) are lists (LadAtL, DispAtL), and a program holding them has the layouts
  (LadAt_of_code, DispAt_of_code). Position Z + 1 of the ladder is not used and holds a jump to E.

  rep, rep_len, rep_at, LadAtL, LadAt_of_code, DispAtL, DispAt_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1921
import found.Pnp1505
import found.Pnp1327

namespace Found.Pnp1924

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt)

/-- The blocks f 0, ..., f (n - 1) in order. -/
def rep (f : Nat -> List IIns) : Nat -> List IIns
  | 0 => []
  | n + 1 => rep f n ++ f n

theorem rep_len (f : Nat -> List IIns) (c : Nat) (hc : forall j, (f j).length = c) :
    forall n, (rep f n).length = c * n
  | 0 => rfl
  | n + 1 => by
    show (rep f n ++ f n).length = c * n + c
    rw [Found.Pnp668.len_app, rep_len f c hc n, hc n]

theorem rep_at (f : Nat -> List IIns) (c : Nat) (hc : forall j, (f j).length = c) :
    forall n j r, j < n -> r < c -> inthI (rep f n) (c * j + r) = inthI (f j) r
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, r, hj, hr => by
    show inthI (rep f n ++ f n) (c * j + r) = inthI (f j) r
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hl =>
      have hb : c * j + r < (rep f n).length := by
        rw [rep_len f c hc n]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr (c * j)) (Nat.mul_le_mul_left c hl)
      rw [Found.Pnp1304.inth_appL (rep f n) (f n) (c * j + r) hb]
      exact rep_at f c hc n j r hl hr
    | inr he =>
      rw [he, <- rep_len f c hc n]
      exact Found.Pnp1202.inth_app (rep f n) (f n) r

/-- One rung of the ladder: push u true, then jump back to Z + 2 a. -/
def rung (Z u a : Nat) : List IIns := [.base (.push u true), .base (.jmp (Z + 2 * a))]

def LadAtL (Z u E L : Nat) : List IIns := [.base (.jmp E), .base (.jmp E)] ++ rep (rung Z u) L

theorem two_succ (a : Nat) : 2 + (2 * a + 0) = 2 * (a + 1) := Nat.add_comm 2 (2 * a)

theorem LadAt_of_code (q : List IIns) (Z u E L : Nat) (h : CodeAt q Z (LadAtL Z u E L)) :
    Found.Pnp1505.LadAt q Z u E L := by
  have hrep : forall a r, a < L -> r < 2 -> inthI (LadAtL Z u E L) (2 + (2 * a + r)) = inthI (rung Z u a) r :=
    fun a r ha hr => (Found.Pnp1202.inth_app [.base (.jmp E), .base (.jmp E)] (rep (rung Z u) L) (2 * a + r)).trans
      (rep_at (rung Z u) 2 (fun _ => rfl) L a r ha hr)
  refine ⟨h 0 _ rfl, fun a ha => ?_, fun a ha => ?_⟩
  · rw [<- two_succ a]
    exact h (2 + (2 * a + 0)) _ ((hrep a 0 ha (Nat.succ_pos 1)).trans rfl)
  · have e : 2 + (2 * a + 1) = 2 * (a + 1) + 1 := by
      rw [<- two_succ a]
      rfl
    rw [Nat.add_assoc, <- e]
    exact h (2 + (2 * a + 1)) _ ((hrep a 1 ha (Nat.lt_succ_self 1)).trans rfl)

/-- One pop of the dispatcher. -/
def dpop (o u w j : Nat) : List IIns := [.base (.pop u (w + 8 * j) (o + j + 1) (o + j + 1))]

def DispAtL (o u w L : Nat) : List IIns := rep (dpop o u w) L ++ [.base (.jmp (w + 8 * L))]

theorem DispAt_of_code (q : List IIns) (o u w L : Nat) (h : CodeAt q o (DispAtL o u w L)) :
    Found.Pnp1327.DispAt q o u w L := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have hb : 1 * j + 0 < (rep (dpop o u w) L).length := by
      rw [rep_len (dpop o u w) 1 (fun _ => rfl) L]
      exact Nat.mul_lt_mul_of_pos_left hj (Nat.succ_pos 0)
    have q1 := h (1 * j + 0) _ ((Found.Pnp1304.inth_appL _ _ _ hb).trans
      (rep_at (dpop o u w) 1 (fun _ => rfl) L j 0 hj (Nat.succ_pos 0)))
    rw [Nat.add_zero, Nat.one_mul] at q1
    exact q1
  · have q1 := h ((rep (dpop o u w) L).length + 0) _ (Found.Pnp1202.inth_app _ [.base (.jmp (w + 8 * L))] 0)
    rw [rep_len (dpop o u w) 1 (fun _ => rfl) L, Nat.add_zero, Nat.one_mul] at q1
    exact q1

end Found.Pnp1924

#print axioms Found.Pnp1924.rep
#print axioms Found.Pnp1924.rep_len
#print axioms Found.Pnp1924.rep_at
#print axioms Found.Pnp1924.rung
#print axioms Found.Pnp1924.LadAtL
#print axioms Found.Pnp1924.two_succ
#print axioms Found.Pnp1924.LadAt_of_code
#print axioms Found.Pnp1924.dpop
#print axioms Found.Pnp1924.DispAtL
#print axioms Found.Pnp1924.DispAt_of_code

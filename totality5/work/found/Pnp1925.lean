/-
  T330 piece 1925. found/Pnp1925 -- program segments of repeated blocks (route (a)-2, PNP_MAP note 91
  progress 596, concrete checker H10-e): a program holding the block list rep f n (Pnp1924) holds each
  earlier block list (code_rep_pre) and each block f j at o plus the length of the blocks before it
  (code_rep); with blocks of c instructions that is o + c j (code_repC). With these, the push list of a
  pointer (PushesAt, Pnp1343), a placed list (PlacedAt, Pnp1304) and the clear chain (ClrsAt, Pnp880)
  follow from a program holding their lists (PushesAt_of_code, PlacedAt_of_code, ClrsAt_of_code).

  code_rep_pre, ex_add, code_rep, code_repC, PushesL, PushesAt_of_code, PlacedAt_of_code, ClrsAtL,
  ClrsAt_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1924
import found.Pnp1922
import found.Pnp1343
import found.Pnp880

namespace Found.Pnp1925

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1924 (rep)

theorem code_rep_pre (q : List IIns) (o : Nat) (f : Nat -> List IIns) (m : Nat) :
    forall d, CodeAt q o (rep f (m + d)) -> CodeAt q o (rep f m)
  | 0, h => h
  | d + 1, h => code_rep_pre q o f m d (Found.Pnp1921.code_left q o (rep f (m + d)) (f (m + d)) h)

theorem ex_add : forall (n j : Nat), j < n -> Exists fun d => n = j + 1 + d
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hl =>
      obtain ⟨d, e⟩ := ex_add n j hl
      exact ⟨d + 1, by rw [e]; rfl⟩
    | inr he => exact ⟨0, by rw [he]⟩

theorem code_rep (q : List IIns) (o : Nat) (f : Nat -> List IIns) (n j : Nat) (hj : j < n)
    (h : CodeAt q o (rep f n)) : CodeAt q (o + (rep f j).length) (f j) := by
  obtain ⟨d, e⟩ := ex_add n j hj
  rw [e] at h
  exact Found.Pnp1921.code_right q o (rep f j) (f j) (code_rep_pre q o f (j + 1) d h)

theorem code_repC (q : List IIns) (o : Nat) (f : Nat -> List IIns) (c : Nat) (hc : forall j, (f j).length = c)
    (n j : Nat) (hj : j < n) (h : CodeAt q o (rep f n)) : CodeAt q (o + c * j) (f j) := by
  have q1 := code_rep q o f n j hj h
  rw [Found.Pnp1924.rep_len f c hc j] at q1
  exact q1

/-- The pushes of the bits bs to register P. -/
def PushesL (P : Nat) : List Bool -> List IIns
  | [] => []
  | b :: bs => .base (.push P b) :: PushesL P bs

theorem PushesAt_of_code (q : List IIns) (P : Nat) : forall (o : Nat) (bs : List Bool),
    CodeAt q o (PushesL P bs) -> Found.Pnp1343.PushesAt q o P bs
  | _, [], _ => trivial
  | o, b :: bs, h => ⟨h 0 _ rfl, PushesAt_of_code q P (o + 1) bs (fun i ins hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      exact h (i + 1) ins hi)⟩

theorem PlacedAt_of_code (q : List IIns) (o : Nat) (L : List IIns) (h : CodeAt q o L)
    (hn : forall j, j < L.length -> Exists fun ins => inthI L j = some ins) : Found.Pnp1304.PlacedAt q o L :=
  fun j hj => by
    obtain ⟨ins, hi⟩ := hn j hj
    rw [hi]
    exact h j ins hi

def ClrsAtL (o : Nat) (cs : Nat -> Nat) (n : Nat) : List IIns :=
  rep (fun m => Found.Pnp1922.ClrAtL (o + m) (cs m) (o + m + 1)) n

theorem ClrsAt_of_code (q : List IIns) (o : Nat) (cs : Nat -> Nat) (n : Nat) (h : CodeAt q o (ClrsAtL o cs n)) :
    Found.Pnp880.ClrsAt q o cs n := fun m hm => by
  have q1 := code_repC q o (fun m => Found.Pnp1922.ClrAtL (o + m) (cs m) (o + m + 1)) 1 (fun _ => rfl) n m hm h
  rw [Nat.one_mul] at q1
  exact Found.Pnp1922.ClrAt_of_code q (o + m) (cs m) (o + m + 1) q1

end Found.Pnp1925

#print axioms Found.Pnp1925.code_rep_pre
#print axioms Found.Pnp1925.ex_add
#print axioms Found.Pnp1925.code_rep
#print axioms Found.Pnp1925.code_repC
#print axioms Found.Pnp1925.PushesL
#print axioms Found.Pnp1925.PushesAt_of_code
#print axioms Found.Pnp1925.PlacedAt_of_code
#print axioms Found.Pnp1925.ClrsAtL
#print axioms Found.Pnp1925.ClrsAt_of_code

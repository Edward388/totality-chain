/-
  T330 piece 1590. found/Pnp1590 -- emptying the pre-check block (route (a)-2, PNP_MAP note 91
  progress 228). The pre-check CoAt keeps all its own registers in one block B .. B + 25 (fields B, B + 1;
  temporaries B + 2 .. B + 9; the window R' = B + 10). Its runs (OffChkAt, Pnp1583; offchk_off, offchk_nil,
  Pnp1589) do not give the final values of every window register, so the tail empties the whole block
  whatever it holds: CoEndAt is ClrsAt (Pnp880) over fun m => B + m for 26 registers. coend_run: the
  block is empty and every register outside it is kept.

  CoEndAt, blk_ne, coend_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1589
import found.Pnp880

namespace Found.Pnp1590

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns)
open Found.Pnp880 (ClrsAt clrs_run)

def CoEndAt (q : List IIns) (o B : Nat) : Prop := ClrsAt q o (fun m => B + m) 26

/-- Different offsets in the block are different registers. -/
theorem blk_ne (B m m' : Nat) (h : m' < m) : Nat.beq (B + m) (B + m') = false :=
  Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left h B)

theorem coend_run (xs : List (List Bool)) (q : List IIns) (o B : Nat) (he : CoEndAt q o B) (x : Nat -> List Bool) :
    Exists fun N => Exists fun y => IRuns xs q N o x (o + 26) y /\ (forall m, m < 26 -> y (B + m) = []) /\
      forall i, (i < B \/ B + 26 <= i) -> y i = x i := by
  obtain ⟨N, y, R, z, k⟩ := clrs_run xs q 26 o (fun m => B + m) x he (fun m m' _ _ h => blk_ne B m m' h)
  refine ⟨N, y, R, z, fun i hi => k i (fun m hm => ?_)⟩
  cases hi with
  | inl h => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_add_right B m))
  | inr h => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm B) h)

end Found.Pnp1590

#print axioms Found.Pnp1590.blk_ne
#print axioms Found.Pnp1590.coend_run

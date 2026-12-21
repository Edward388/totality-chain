/-
  T330 piece 2138. found/Pnp2138 -- the chain of claim-cell tests (route (a)-2, concrete checker H10 step
  (v), part (E6) F5 (c)). The predecessor test scans the claim cells of all registers r < K and slots
  e < 2 (memPr, Pnp2131). mOr g i c is the same scan in machine order, from register i on for c
  registers, and mem_split joins it to memPr: memPr (i + c) = memPr i || mOr i c. or_chain: if the test of
  cell (r, e) at address a r e leaves every register as it was and goes to Yes when g r e holds, otherwise
  on to the next cell (a r 1, then a (r + 1) 0), then from a i 0 the run ends at Yes exactly when
  mOr g i c holds and at a K 0 otherwise, within c (Bc + Bc) steps.

  mOr, mem_split, or_chain.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2137

namespace Found.Pnp2138

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1286 (clm)
open Found.Pnp741 (dflt)
open Found.Pnp2123 (tB)
open Found.Pnp2131 (memPr)

/-- Some claim cell of the registers i, ..., i + c - 1 passes, in machine order. -/
def mOr (g : Nat -> Nat -> Bool) : Nat -> Nat -> Bool
  | _, 0 => false
  | i, c + 1 => (g i 0 || g i 1) || mOr g (i + 1) c

theorem mem_split (C : Nat -> Nat -> Prod Bool Nat) (u x : Nat) : forall (c i : Nat),
    memPr C u x (i + c) = (memPr C u x i ||
      mOr (fun r e => Nat.beq (dflt (clm (C r e).1 (C r e).2) u) x) i c)
  | 0, i => (Bool.or_false _).symm
  | c + 1, i => by
    have e : i + (c + 1) = i + 1 + c := by rw [Nat.add_assoc, Nat.add_comm 1 c]
    rw [e, mem_split C u x c (i + 1)]
    show ((memPr C u x i || (Nat.beq (dflt (clm (C i 0).1 (C i 0).2) u) x || Nat.beq (dflt (clm (C i 1).1 (C i 1).2) u) x)) ||
      mOr _ (i + 1) c) = (memPr C u x i || ((Nat.beq (dflt (clm (C i 0).1 (C i 0).2) u) x ||
        Nat.beq (dflt (clm (C i 1).1 (C i 1).2) u) x) || mOr _ (i + 1) c))
    rw [Bool.or_assoc]

section
variable (xs : List (List Bool)) (q : List IIns) (a : Nat -> Nat -> Nat) (Yes K Bc : Nat)
  (Inv : (Nat -> List Bool) -> Prop) (g : Nat -> Nat -> Bool)
  (hI : forall x y : Nat -> List Bool, (forall i, y i = x i) -> Inv x -> Inv y)
  (h0 : forall r, r < K -> forall x, Inv x -> Exists fun N => Exists fun y => N <= Bc /\
    IRuns xs q N (a r 0) x (tB (g r 0) Yes (a r 1)) y /\ forall i, y i = x i)
  (h1 : forall r, r < K -> forall x, Inv x -> Exists fun N => Exists fun y => N <= Bc /\
    IRuns xs q N (a r 1) x (tB (g r 1) Yes (a (r + 1) 0)) y /\ forall i, y i = x i)
include hI h0 h1

theorem or_chain : forall (c i : Nat), i + c = K -> forall x, Inv x ->
    Exists fun N => Exists fun y => N <= c * (Bc + Bc) /\
      IRuns xs q N (a i 0) x (tB (mOr g i c) Yes (a K 0)) y /\ forall j, y j = x j
  | 0, i, hc, x, _ => by
    rw [Nat.add_zero] at hc
    rw [hc]
    exact ⟨0, x, Nat.zero_le _, ⟨rfl, fun _ => rfl⟩, fun _ => rfl⟩
  | c + 1, i, hc, x, hx => by
    have hi : i < K := by rw [<- hc]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le c)) i)
    have hc' : i + 1 + c = K := by rw [<- hc, Nat.add_assoc, Nat.add_comm 1 c]
    have bnd : forall a1 a2, a1 <= Bc -> a2 <= Bc + c * (Bc + Bc) -> a1 + a2 <= (c + 1) * (Bc + Bc) := by
      intro a1 a2 b1 b2
      rw [Nat.succ_mul, Nat.add_comm (c * _) (Bc + Bc), Nat.add_assoc]
      exact Nat.add_le_add b1 b2
    obtain ⟨N1, y1, b1, R1, e1⟩ := h0 i hi x hx
    cases c0 : g i 0 with
    | true =>
      rw [c0] at R1
      have v : mOr g i (c + 1) = true := by
        show ((g i 0 || g i 1) || mOr g (i + 1) c) = true
        rw [c0]; rfl
      rw [v]
      exact ⟨N1, y1, bnd N1 0 b1 (Nat.zero_le _) |> fun h => by rw [Nat.add_zero] at h; exact h, R1, e1⟩
    | false =>
      rw [c0] at R1
      obtain ⟨N2, y2, b2, R2, e2⟩ := h1 i hi y1 (hI x y1 e1 hx)
      have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
      cases c1 : g i 1 with
      | true =>
        rw [c1] at R12
        have v : mOr g i (c + 1) = true := by
          show ((g i 0 || g i 1) || mOr g (i + 1) c) = true
          rw [c0, c1]; rfl
        rw [v]
        exact ⟨N1 + N2, y2, bnd N1 N2 b1 (Nat.le_trans b2 (Nat.le_add_right _ _)), R12, fun j => by rw [e2 j, e1 j]⟩
      | false =>
        rw [c1] at R12
        obtain ⟨N3, y3, b3, R3, e3⟩ := or_chain c (i + 1) hc' y2 (hI y1 y2 e2 (hI x y1 e1 hx))
        have v : mOr g i (c + 1) = mOr g (i + 1) c := by
          show ((g i 0 || g i 1) || mOr g (i + 1) c) = _
          rw [c0, c1]; rfl
        rw [v]
        refine ⟨N1 + (N2 + N3), y3, bnd N1 (N2 + N3) b1 (Nat.add_le_add b2 b3), iruns_seq xs q N1 _ _ _ _ _ _ _ R1
          (iruns_seq xs q N2 N3 _ _ _ _ _ _ (by rw [c1] at R2; exact R2) R3), fun j => by rw [e3 j, e2 j, e1 j]⟩

end

end Found.Pnp2138

#print axioms Found.Pnp2138.mem_split
#print axioms Found.Pnp2138.or_chain

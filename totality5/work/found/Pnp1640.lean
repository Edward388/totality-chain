/-
  T330 piece 1640. found/Pnp1640 -- the J check of one item as a decision (route (a)-2, PNP_MAP note
  91 progress 282, completeness step D6b): jitemD is jitem (Pnp1449) with the scan of jscanD (Pnp1639),
  so its reject branch also says why: some entry of the J list has the node number of the item.

  jitemD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1449
import found.Pnp1448
import found.Pnp1639

namespace Found.Pnp1640

set_option autoImplicit false

open Found.Pnp1449 (le_ex sorted_le ne_lt ne_gt)

open Found.Pnp1449 (JI)

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp801 (irun1_pop_nil)
open Found.Pnp1446 (jE)
open Found.Pnp1447 (JSt JStepAt)
open Found.Pnp1448 (jscan)






theorem jitemD (xs : List (List Bool)) (q : List IIns) (s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6 : Nat)
    (he : JStepAt q s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6)
    (hJv : Jv < R2 \/ R2 + 92 <= Jv) (hJn : Jn < R2 \/ R2 + 92 <= Jn) (hvn : Nat.beq Jv Jn = false)
    (hRR : forall c, c < 92 -> Nat.beq (R + 23) (R2 + c) = false) (hRn : Nat.beq (R + 23) Jn = false)
    (hRv : Nat.beq (R + 23) Jv = false) (W P nJ b : Nat)
    (hs : forall i, i + 1 < nJ -> binV (jE xs k P W i) < binV (jE xs k P W (i + 1)))
    (jv : List Bool) (x : Nat -> List Bool) (ji : JI xs k R2 W Jv Jn x P nJ b) (hb : b <= binV jv)
    (x23 : x (R + 23) = jv) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N s0 x Le y /\ JI xs k R2 W Jv Jn y P nJ (binV jv + 1) /\
        (forall i, i < nJ -> binV (jE xs k P W i) ≠ binV jv) /\ y (R + 23) = jv /\
        forall i, (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jn = false -> Nat.beq i Jv = false -> y i = x i) \/
      (IRuns xs q N s0 x Nn y /\ Exists fun i => i < nJ /\ binV (jE xs k P W i) = binV jv) := by
  have vs : forall a, a < b -> a < binV jv + 1 := fun a h => Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_of_lt_of_le h hb))
  cases ji with
  | inr B =>
    obtain ⟨xv, below⟩ := B
    exact ⟨1, x, Or.inl ⟨irun1_pop_nil xs q s0 Jv Le s1 s1 he.p0 x xv, Or.inr ⟨xv, fun i hi => vs _ (below i hi)⟩,
      fun i hi => ne_lt (Nat.lt_of_lt_of_le (below i hi) hb), x23, fun _ _ _ _ => rfl⟩⟩
  | inl A =>
    obtain ⟨idx, rem, st, e, below⟩ := A
    obtain ⟨N, y, r⟩ := Found.Pnp1639.jscanD xs q s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6 he hJv hJn hvn hRR hRn hRv W P jv rem idx x st x23
    cases r with
    | inl F =>
      obtain ⟨RF, i, _, hi2, eqi⟩ := F
      exact ⟨N, y, Or.inr ⟨RF, i, by rw [<- e]; exact Nat.lt_succ_of_le hi2, eqi⟩⟩
    | inr G =>
      obtain ⟨R1, i', hi', belowS, fin, y23, fr⟩ := G
      have pre : forall i, i < i' -> binV (jE xs k P W i) < binV jv := fun i hi => by
        cases Nat.lt_or_ge i idx with
        | inl h1 => exact Nat.lt_of_lt_of_le (below i h1) hb
        | inr h1 => exact belowS i h1 hi
      cases fin with
      | inl F1 =>
        obtain ⟨r', e1, st2, gt⟩ := F1
        have eN : i' + r' + 1 = nJ := by rw [e1]; exact e
        refine ⟨N, y, Or.inl ⟨R1, Or.inl ⟨i', r', st2, eN, fun i hi => Nat.lt_succ_of_le (Nat.le_of_lt (pre i hi))⟩,
          fun i hi => ?_, y23, fr⟩⟩
        cases Nat.lt_or_ge i i' with
        | inl h1 => exact ne_lt (pre i h1)
        | inr h1 =>
          obtain ⟨d, hd⟩ := le_ex h1
          have hn : i' + d < nJ := by rw [<- hd]; exact hi
          have t := sorted_le (fun j => binV (jE xs k P W j)) nJ hs i' d hn
          rw [<- hd] at t
          exact ne_gt (Nat.lt_of_lt_of_le gt t)
      | inr F2 =>
        obtain ⟨yv, e2, lt2⟩ := F2
        have last : forall i, i < nJ -> binV (jE xs k P W i) < binV jv := fun i hi => by
          cases Nat.lt_or_ge i i' with
          | inl h1 => exact pre i h1
          | inr h1 =>
            have hle : i <= i' := by
              have h2 : i < i' + 1 := by rw [e2, <- e] at *; exact hi
              exact Nat.le_of_lt_succ h2
            have hi2 : i = i' := Nat.le_antisymm hle h1
            rw [hi2]; exact lt2
        exact ⟨N, y, Or.inl ⟨R1, Or.inr ⟨yv, fun i hi => Nat.lt_succ_of_le (Nat.le_of_lt (last i hi))⟩,
          fun i hi => ne_lt (last i hi), y23, fr⟩⟩

end Found.Pnp1640

#print axioms Found.Pnp1640.jitemD

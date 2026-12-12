/-
  T330 piece 651. found/Pnp651 -- the codes of the tree loop stay short (route W, algorithmic
  side: length bounds on the states of Pnp648 along a run).

  The count of the loop never drops (stepG_mono, iterG_mono) and the empty stack is fixed
  (nil_fix), so along the whole run from [(m, x)] the count is at most the tree value (acc_le_tv).
  A binary number without high zeros of value at most 2^E has at most E + 1 bits (nz_bits). The
  code of a stack whose entries have fuel at most M and node codes of length at most Lc has length
  at most |S| (2 (2 M + 2 + Lc) + 2) (cList_len), and the code of a state is twice its parts plus
  four (stG_len).
    * stepG_mono, iterG_mono, nil_fix, iterG_mono2, acc_le_tv, nz_bits, cS_len, e_sm, e_xx, cList_len, stG_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp650
import found.Pnp636

namespace Found.Pnp651

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Pnp611 (val)
open Found.Pnp614 (cList)
open Found.Pnp631 (NZ nz_len pow_inv)
open Found.Pnp635 (mapF stepG iterG tv nd run_tree iter_add)
open Found.Pnp648 (cS stG sg_leaf sg_inner)

theorem stepG_mono {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (a : Nat) :
    forall S : List (Nat × α), a <= (stepG lf v kids a S).1
  | [] => Nat.le_refl a
  | (0, _) :: _ => Nat.le_refl a
  | (m + 1, x) :: S => by
    cases e : lf x with
    | true => rw [sg_leaf lf v kids a m x S e]; exact Nat.le_add_right a _
    | false => rw [sg_inner lf v kids a m x S e]; exact Nat.le_refl a

theorem iterG_mono {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (p : Nat × List (Nat × α)) :
    forall i : Nat, (iterG lf v kids 0 p).1 <= (iterG lf v kids i p).1
  | 0 => Nat.le_refl _
  | i + 1 => Nat.le_trans (iterG_mono lf v kids p i) (stepG_mono lf v kids _ _)

theorem nil_fix {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (a : Nat) :
    forall i : Nat, iterG lf v kids i (a, ([] : List (Nat × α))) = (a, [])
  | 0 => rfl
  | i + 1 => by
    show stepG lf v kids (iterG lf v kids i (a, [])).1 (iterG lf v kids i (a, [])).2 = (a, [])
    rw [nil_fix lf v kids a i]
    rfl

theorem iterG_mono2 {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (p : Nat × List (Nat × α))
    (j c : Nat) : (iterG lf v kids j p).1 <= (iterG lf v kids (j + c) p).1 := by
  rw [iter_add]
  exact iterG_mono lf v kids (iterG lf v kids j p) c

/-- Along the whole run the count is at most the tree value. -/
theorem acc_le_tv {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α)
    (hne : forall x, lf x = false -> Exists fun y => Exists fun ys => kids x = y :: ys) (m : Nat) (x : α) (j : Nat) :
    (iterG lf v kids j (0, [(m, x)])).1 <= tv lf v kids m x := by
  have r := (run_tree lf v kids hne m x).1
  cases Nat.lt_or_ge j (nd lf kids m x) with
  | inl h =>
    have ⟨c, e⟩ := Found.Pnp636.le_ex (Nat.le_of_lt h)
    have hm := iterG_mono2 lf v kids (0, [(m, x)]) j c
    rw [← e, r] at hm
    exact hm
  | inr h =>
    have ⟨c, e⟩ := Found.Pnp636.le_ex h
    have e2 : (iterG lf v kids j (0, [(m, x)])).1 = tv lf v kids m x := by
      rw [e, iter_add, r, nil_fix]
    exact Nat.le_of_eq e2

/-- Without high zeros, value at most 2^E means at most E + 1 bits. -/
theorem nz_bits (E : Nat) : forall a : List Bool, NZ a -> val a <= 2 ^ E -> a.length <= E + 1
  | [], _, _ => Nat.zero_le _
  | b :: bs, h, hv => by
    have h1 := nz_len b bs h
    have h2 : 2 * val (b :: bs) <= 2 ^ (E + 1) := by
      show 2 * val (b :: bs) <= 2 ^ E * 2
      rw [Nat.mul_comm (2 ^ E) 2]
      exact Nat.mul_le_mul_left 2 hv
    exact pow_inv _ _ (Nat.le_trans h1 h2)

theorem cS_len {α : Type} (cd : α -> List Bool) (p : Nat × α) : (cS cd p).length = p.1 + p.1 + 2 + (cd p.2).length := by
  show (enc (tr p.1) (cd p.2)).length = _
  rw [enc_len, tr_len]

theorem e_sm (L C : Nat) : (L + 1) * C = L * C + C := by lib_nat
theorem e_xx (X B : Nat) : X + X + 2 + B = B + (2 * X + 2) := by lib_nat

/-- The code of a stack. -/
theorem cList_len {α : Type} (cd : α -> List Bool) (M Lc : Nat) :
    forall S : List (Nat × α), (forall p, p ∈ S -> p.1 <= M /\ (cd p.2).length <= Lc) ->
      (cList (cS cd) S).length <= S.length * (2 * (M + M + 2 + Lc) + 2)
  | [], _ => Nat.zero_le _
  | p :: S, h => by
    have hp := h p (List.Mem.head S)
    have ih := cList_len cd M Lc S (fun q hq => h q (List.Mem.tail p hq))
    show (enc (cS cd p) (cList (cS cd) S)).length <= (S.length + 1) * (2 * (M + M + 2 + Lc) + 2)
    rw [enc_len, cS_len, e_sm S.length (2 * (M + M + 2 + Lc) + 2), e_xx (p.1 + p.1 + 2 + (cd p.2).length)]
    have hc : p.1 + p.1 + 2 + (cd p.2).length <= M + M + 2 + Lc :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hp.1 hp.1) 2) hp.2
    exact Nat.add_le_add ih (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 2)

/-- The code of a state. -/
theorem stG_len {α : Type} (cd : α -> List Bool) (a : List Bool) (S : List (Nat × α)) :
    (stG cd a S).length = a.length + a.length + 2 + ((cList (cS cd) S).length + (cList (cS cd) S).length + 2 + 0) := by
  show (enc a (enc (cList (cS cd) S) [])).length = _
  rw [enc_len, enc_len]
  rfl

end Found.Pnp651

#print axioms Found.Pnp651.stepG_mono
#print axioms Found.Pnp651.iterG_mono
#print axioms Found.Pnp651.nil_fix
#print axioms Found.Pnp651.iterG_mono2
#print axioms Found.Pnp651.acc_le_tv
#print axioms Found.Pnp651.nz_bits
#print axioms Found.Pnp651.cS_len
#print axioms Found.Pnp651.e_sm
#print axioms Found.Pnp651.e_xx
#print axioms Found.Pnp651.cList_len
#print axioms Found.Pnp651.stG_len

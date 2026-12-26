/-
  T330 piece 2754. found/Pnp2754 -- W53s attack (a') symmetric depth 2, step S6: the fan-in bound as a found class.
  From Pnp2752.sym_and: if a symmetric depth-2 MOD_6 circuit with 0/1 weights computes AND on 2^e 3^f + r inputs,
  then a class with fan-in k >= 2^e or k >= 3^f is found in the class list (sym_fanin). The search runs over the
  finite list with Nat.ble, so no excluded middle is used.
    * bigQ, lt_of_ble_false, bigQ_none, bigQ_some, sym_fanin.
  CIC dependence: none.
-/
import found.Pnp2752
namespace Found.Pnp2754
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2749 (zr)
open Found.Pnp2752 (cntS)

/-- The first class with fan-in at least A or at least B. -/
def bigQ (A B : Nat) : List (Prod Nat (Nat -> Nat)) -> Option (Prod Nat (Nat -> Nat))
  | [] => none
  | q :: cls => cond (Nat.ble A q.1 || Nat.ble B q.1) (some q) (bigQ A B cls)

theorem lt_of_ble_false (a b : Nat) (h : Nat.ble a b = false) : b < a := by
  cases Nat.lt_or_ge b a with
  | inl h1 => exact h1
  | inr h1 => rw [Nat.ble_eq_true_of_le h1] at h; exact Bool.noConfusion h

theorem bigQ_none (A B : Nat) : forall cls : List (Prod Nat (Nat -> Nat)), bigQ A B cls = none ->
    forall q, List.Mem q cls -> q.1 < A /\ q.1 < B
  | [], _, _, h => nomatch h
  | q :: cls, h, q', hq => by
    cases e1 : Nat.ble A q.1 with
    | true =>
      have : bigQ A B (q :: cls) = some q := by show cond (Nat.ble A q.1 || Nat.ble B q.1) _ _ = _; rw [e1]; rfl
      rw [this] at h; cases h
    | false =>
      cases e2 : Nat.ble B q.1 with
      | true =>
        have : bigQ A B (q :: cls) = some q := by show cond (Nat.ble A q.1 || Nat.ble B q.1) _ _ = _; rw [e1, e2]; rfl
        rw [this] at h; cases h
      | false =>
        have hrest : bigQ A B cls = none := by
          have : bigQ A B (q :: cls) = bigQ A B cls := by show cond (Nat.ble A q.1 || Nat.ble B q.1) _ _ = _; rw [e1, e2]; rfl
          rw [<- this]; exact h
        cases hq with
        | head => exact ⟨lt_of_ble_false _ _ e1, lt_of_ble_false _ _ e2⟩
        | tail _ h' => exact bigQ_none A B cls hrest q' h'

theorem bigQ_some (A B : Nat) : forall (cls : List (Prod Nat (Nat -> Nat))) (q : Prod Nat (Nat -> Nat)), bigQ A B cls = some q ->
    List.Mem q cls /\ (A ≤ q.1 \/ B ≤ q.1)
  | [], _, h => nomatch h
  | q0 :: cls, q, h => by
    cases e1 : Nat.ble A q0.1 with
    | true =>
      have : bigQ A B (q0 :: cls) = some q0 := by show cond (Nat.ble A q0.1 || Nat.ble B q0.1) _ _ = _; rw [e1]; rfl
      rw [this] at h; cases h; exact ⟨.head _, Or.inl (Nat.le_of_ble_eq_true e1)⟩
    | false =>
      cases e2 : Nat.ble B q0.1 with
      | true =>
        have : bigQ A B (q0 :: cls) = some q0 := by show cond (Nat.ble A q0.1 || Nat.ble B q0.1) _ _ = _; rw [e1, e2]; rfl
        rw [this] at h; cases h; exact ⟨.head _, Or.inr (Nat.le_of_ble_eq_true e2)⟩
      | false =>
        have : bigQ A B (q0 :: cls) = bigQ A B cls := by show cond (Nat.ble A q0.1 || Nat.ble B q0.1) _ _ = _; rw [e1, e2]; rfl
        rw [this] at h
        obtain ⟨hm, hq⟩ := bigQ_some A B cls q h
        exact ⟨.tail _ hm, hq⟩

/-- **A symmetric depth-2 MOD_6 circuit for AND has a class of large fan-in.** -/
theorem sym_fanin (r c0 e f : Nat) (cls : List (Prod Nat (Nat -> Nat)))
    (h : forall x : Nat -> Bool, Nat.beq (md 6 (c0 + cntS x (2 ^ e * 3 ^ f + r) cls)) 0 = Nat.beq (zr x (2 ^ e * 3 ^ f + r)) 0) :
    Exists fun q => List.Mem q cls /\ (2 ^ e ≤ q.1 \/ 3 ^ f ≤ q.1) := by
  cases hb : bigQ (2 ^ e) (3 ^ f) cls with
  | none =>
    have hs := bigQ_none _ _ cls hb
    exact (Found.Pnp2752.sym_and r c0 e f cls (fun q hq => (hs q hq).1) (fun q hq => (hs q hq).2) h).elim
  | some q => exact ⟨q, bigQ_some _ _ cls q hb⟩

end Found.Pnp2754

#print axioms Found.Pnp2754.lt_of_ble_false
#print axioms Found.Pnp2754.bigQ_none
#print axioms Found.Pnp2754.bigQ_some
#print axioms Found.Pnp2754.sym_fanin

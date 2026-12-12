/-
  T333 piece Mot96. found/Mot96 -- every polynomial in k variables has a total degree bound, and
  bounds can be raised (td_mono, td_exists).
    * td_zero, tdl_mono1, td_mono1, td_mono, tdl_exists, td_exists.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot95

namespace Found.Mot96

open Found.Mot1 (Fld)
open Found.Mot88 (tow)
open Found.Mot95 (TdL TdLe)

section
variable {R : Type} (F : Fld R)

theorem td_zero : forall (k : Nat) (D : Nat), TdLe F k (tow F k).K.zero D
  | 0, _ => trivial
  | _ + 1, _ => trivial

/-- Raising the bound by one along a list. -/
theorem tdl_mono1 {T : Type} (Zp : T -> Prop) (P : T -> Nat -> Prop) (hz : forall v, Zp v -> forall D, P v D)
    (hm : forall u D, P u D -> P u (D + 1)) : forall (us : List T) (D : Nat), TdL Zp P us D -> TdL Zp P us (D + 1)
  | [], _, _ => trivial
  | u :: [], 0, h => ⟨hm u 0 h.1, trivial⟩
  | u :: v :: _, 0, h => ⟨hm u 0 h.1, ⟨hz v (h.2 v (List.Mem.head _)) 0, fun w hw => h.2 w (List.Mem.tail _ hw)⟩⟩
  | u :: us, D + 1, h => ⟨hm u (D + 1) h.1, tdl_mono1 Zp P hz hm us D h.2⟩

theorem td_mono1 : forall (k : Nat) (p : (tow F k).T) (D : Nat), TdLe F k p D -> TdLe F k p (D + 1)
  | 0, _, _, _ => trivial
  | k + 1, p, D, h => tdl_mono1 (fun v => v = (tow F k).K.zero) (TdLe F k)
      (fun v hv D' => by rw [hv]; exact td_zero F k D') (fun u D' hu => td_mono1 k u D' hu) p.1 D h

theorem td_mono (k : Nat) (p : (tow F k).T) (D : Nat) (h : TdLe F k p D) : forall e, TdLe F k p (D + e)
  | 0 => h
  | e + 1 => td_mono1 F k p (D + e) (td_mono k p D h e)

theorem tdl_exists {T : Type} (Zp : T -> Prop) (P : T -> Nat -> Prop) (hz : forall v, Zp v -> forall D, P v D)
    (hm : forall u D, P u D -> P u (D + 1)) (he : forall u, Exists fun D => P u D) :
    forall us : List T, Exists fun D => TdL Zp P us D
  | [] => ⟨0, trivial⟩
  | u :: us => by
    have ⟨D1, h1⟩ := tdl_exists Zp P hz hm he us
    have ⟨D2, h2⟩ := he u
    have m1 : forall e, TdL Zp P us (D1 + e) := fun e => by
      induction e with
      | zero => exact h1
      | succ e ih => exact tdl_mono1 Zp P hz hm us (D1 + e) ih
    have m2 : forall e, P u (D2 + e) := fun e => by
      induction e with
      | zero => exact h2
      | succ e ih => exact hm u (D2 + e) ih
    refine ⟨D1 + D2 + 1, m2 (D1 + 1) |> fun t => ?_, m1 D2⟩
    have e : D2 + (D1 + 1) = D1 + D2 + 1 := by rw [Nat.add_comm D2 (D1 + 1), Nat.succ_add, Nat.add_succ]
    rw [<- e]
    exact t

/-- Every polynomial has a total degree bound. -/
theorem td_exists : forall (k : Nat) (p : (tow F k).T), Exists fun D => TdLe F k p D
  | 0, _ => ⟨0, trivial⟩
  | k + 1, p => tdl_exists (fun v => v = (tow F k).K.zero) (TdLe F k)
      (fun v hv D' => by rw [hv]; exact td_zero F k D') (fun u D' hu => td_mono1 F k u D' hu) (fun u => td_exists k u) p.1

end

end Found.Mot96

#print axioms Found.Mot96.td_zero
#print axioms Found.Mot96.tdl_mono1
#print axioms Found.Mot96.td_mono1
#print axioms Found.Mot96.td_mono
#print axioms Found.Mot96.tdl_exists
#print axioms Found.Mot96.td_exists

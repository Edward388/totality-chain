/-
  T330 piece 926. found/Pnp926 -- formula codes evaluated by a stack machine (route (a)-3, CVP in
  P_RM, step 1: the recursive evaluator evB of Pnp772 replaced by a machine whose single step
  looks at a bounded part of the state, as a register machine iteration needs).

  The state holds a mode (read a token, return a value, read a gate bit, done), a value, the rest of
  the code, a stack of pending frames (neg, first argument of and/or, second argument with the
  first value, gate boundary) and the wire values so far. From read mode on encFa f r with any
  stack K, exactly cst f steps reach return mode with value evV (rdV x vs) f, code r, stack K and
  the same wire values (run_enc); cst f <= 3 nodesF f (cst_le). A return to a gate boundary appends
  the value to the wire values and reads the next gate bit (Pnp929).
    * Fr, Md, St, retF, readF, gapF, stepF, itS, cst; succ_add', itS_add, itS_one, run_enc, cst_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp772

namespace Found.Pnp926

open Found.Pnp314 (FmV evV)
open Found.Pnp679 (rdW rdV)
open Found.Pnp760 (unA encFa decU decU_unA)
open Found.Pnp772 (nodesF)

inductive Fr where
  | ng : Fr
  | a1 : Fr
  | a2 : Bool -> Fr
  | o1 : Fr
  | o2 : Bool -> Fr
  | gt : Fr

inductive Md where
  | rd : Md
  | rt : Md
  | gp : Md
  | dn : Md

/-- The mode, the value, the rest of the code, the frames and the wire values. -/
structure St where
  md : Md
  v : Bool
  c : List Bool
  k : List Fr
  vs : List Bool

def retF (v : Bool) (c : List Bool) (vs : List Bool) : List Fr -> St
  | [] => ⟨.rt, v, c, [], vs⟩
  | .ng :: k => ⟨.rt, !v, c, k, vs⟩
  | .a1 :: k => ⟨.rd, v, c, .a2 v :: k, vs⟩
  | .a2 b :: k => ⟨.rt, b && v, c, k, vs⟩
  | .o1 :: k => ⟨.rd, v, c, .o2 v :: k, vs⟩
  | .o2 b :: k => ⟨.rt, b || v, c, k, vs⟩
  | .gt :: k => ⟨.gp, v, c, k, vs ++ [v]⟩

def readF (x : Nat -> Bool) (vs : List Bool) (v : Bool) (k : List Fr) : List Bool -> Option St
  | [] => none
  | [_] => none
  | [_, _] => none
  | false :: false :: false :: r => match decU r with
    | none => none
    | some (i, r') => some ⟨.rt, x i, r', k, vs⟩
  | false :: false :: true :: r => match decU r with
    | none => none
    | some (w, r') => some ⟨.rt, rdW vs w, r', k, vs⟩
  | false :: true :: b :: r => some ⟨.rt, b, r, k, vs⟩
  | true :: false :: false :: r => some ⟨.rd, v, r, .ng :: k, vs⟩
  | true :: false :: true :: r => some ⟨.rd, v, r, .a1 :: k, vs⟩
  | true :: true :: false :: r => some ⟨.rd, v, r, .o1 :: k, vs⟩
  | true :: true :: true :: _ => none

/-- A gate bit: 0 ends the circuit, 1 starts a gate formula above a boundary frame. -/
def gapF (v : Bool) (k : List Fr) (vs : List Bool) : List Bool -> Option St
  | [] => none
  | false :: r => some ⟨.dn, v, r, k, vs⟩
  | true :: r => some ⟨.rd, v, r, .gt :: k, vs⟩

/-- One step. A return with an empty stack and the done mode are fixed points. -/
def stepF (x : Nat -> Bool) (s : St) : Option St :=
  match s.md with
  | .rd => readF x s.vs s.v s.k s.c
  | .rt => some (retF s.v s.c s.vs s.k)
  | .gp => gapF s.v s.k s.vs s.c
  | .dn => some s

def itS (x : Nat -> Bool) : Nat -> St -> Option St
  | 0, s => some s
  | n + 1, s => match stepF x s with
    | none => none
    | some s' => itS x n s'

/-- The exact number of steps for a formula. -/
def cst : FmV (Sum Nat Nat) -> Nat
  | .var _ => 1
  | .cst _ => 1
  | .neg f => cst f + 2
  | .and f g => cst f + cst g + 3
  | .or f g => cst f + cst g + 3

theorem succ_add' (a : Nat) : forall b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (succ_add' a b)

theorem itS_add (x : Nat -> Bool) : forall (a b : Nat) (s s' : St),
    itS x a s = some s' -> itS x (a + b) s = itS x b s'
  | 0, b, s, s', h => by
    cases h
    rw [Nat.zero_add]
  | a + 1, b, s, s', h => by
    rw [succ_add' a b]
    show (match stepF x s with
      | none => none
      | some s1 => itS x (a + b) s1) = _
    have h' : (match stepF x s with
      | none => none
      | some s1 => itS x a s1) = some s' := h
    cases e : stepF x s with
    | none => rw [e] at h'; cases h'
    | some s1 =>
      rw [e] at h'
      exact itS_add x a b s1 s' h'

theorem itS_one (x : Nat -> Bool) (s s' : St) (h : stepF x s = some s') :
    itS x 1 s = some s' := by
  show (match stepF x s with
    | none => none
    | some s1 => itS x 0 s1) = _
  rw [h]; rfl

theorem run_enc (x : Nat -> Bool) (vs : List Bool) :
    forall (f : FmV (Sum Nat Nat)) (r : List Bool) (v : Bool) (K : List Fr),
      itS x (cst f) ⟨.rd, v, encFa f r, K, vs⟩ = some ⟨.rt, evV (rdV x vs) f, r, K, vs⟩
  | .var (.inl i), r, v, K => by
    apply itS_one
    show (match decU (unA i r) with
      | none => none
      | some (i, r') => some (St.mk .rt (x i) r' K vs)) = _
    rw [decU_unA]; rfl
  | .var (.inr w), r, v, K => by
    apply itS_one
    show (match decU (unA w r) with
      | none => none
      | some (w, r') => some (St.mk .rt (rdW vs w) r' K vs)) = _
    rw [decU_unA]; rfl
  | .cst b, r, v, K => by
    cases b with
    | false => exact itS_one x _ _ rfl
    | true => exact itS_one x _ _ rfl
  | .neg f, r, v, K => by
    have h1 : itS x 1 ⟨.rd, v, encFa (.neg f) r, K, vs⟩ = some ⟨.rd, v, encFa f r, .ng :: K, vs⟩ := itS_one x _ _ rfl
    have h2 := run_enc x vs f r v (.ng :: K)
    have h3 : itS x 1 ⟨.rt, evV (rdV x vs) f, r, .ng :: K, vs⟩ = some ⟨.rt, !(evV (rdV x vs) f), r, K, vs⟩ :=
      itS_one x _ _ rfl
    show itS x (cst f + 2) _ = _
    have e : cst f + 2 = 1 + (cst f + 1) := by
      rw [Nat.add_comm 1 (cst f + 1)]
    rw [e, itS_add x 1 (cst f + 1) _ _ h1, itS_add x (cst f) 1 _ _ h2, h3]
    rfl
  | .and f g, r, v, K => by
    have h1 : itS x 1 ⟨.rd, v, encFa (.and f g) r, K, vs⟩ = some ⟨.rd, v, encFa f (encFa g r), .a1 :: K, vs⟩ :=
      itS_one x _ _ rfl
    have h2 := run_enc x vs f (encFa g r) v (.a1 :: K)
    have h3 : itS x 1 ⟨.rt, evV (rdV x vs) f, encFa g r, .a1 :: K, vs⟩ =
        some ⟨.rd, evV (rdV x vs) f, encFa g r, .a2 (evV (rdV x vs) f) :: K, vs⟩ := itS_one x _ _ rfl
    have h4 := run_enc x vs g r (evV (rdV x vs) f) (.a2 (evV (rdV x vs) f) :: K)
    have h5 : itS x 1 ⟨.rt, evV (rdV x vs) g, r, .a2 (evV (rdV x vs) f) :: K, vs⟩ =
        some ⟨.rt, evV (rdV x vs) f && evV (rdV x vs) g, r, K, vs⟩ := itS_one x _ _ rfl
    show itS x (cst f + cst g + 3) _ = _
    have e : cst f + cst g + 3 = 1 + (cst f + (1 + (cst g + 1))) := by
      rw [Nat.add_comm 1 (cst f + (1 + (cst g + 1))), Nat.add_assoc (cst f) (1 + (cst g + 1)) 1,
        Nat.add_comm 1 (cst g + 1), Nat.add_assoc (cst g + 1) 1 1, Nat.add_assoc (cst g) 1 2,
        <- Nat.add_assoc (cst f) (cst g) 3]
    rw [e, itS_add x 1 _ _ _ h1, itS_add x (cst f) _ _ _ h2, itS_add x 1 _ _ _ h3,
      itS_add x (cst g) 1 _ _ h4, h5]
    rfl
  | .or f g, r, v, K => by
    have h1 : itS x 1 ⟨.rd, v, encFa (.or f g) r, K, vs⟩ = some ⟨.rd, v, encFa f (encFa g r), .o1 :: K, vs⟩ :=
      itS_one x _ _ rfl
    have h2 := run_enc x vs f (encFa g r) v (.o1 :: K)
    have h3 : itS x 1 ⟨.rt, evV (rdV x vs) f, encFa g r, .o1 :: K, vs⟩ =
        some ⟨.rd, evV (rdV x vs) f, encFa g r, .o2 (evV (rdV x vs) f) :: K, vs⟩ := itS_one x _ _ rfl
    have h4 := run_enc x vs g r (evV (rdV x vs) f) (.o2 (evV (rdV x vs) f) :: K)
    have h5 : itS x 1 ⟨.rt, evV (rdV x vs) g, r, .o2 (evV (rdV x vs) f) :: K, vs⟩ =
        some ⟨.rt, evV (rdV x vs) f || evV (rdV x vs) g, r, K, vs⟩ := itS_one x _ _ rfl
    show itS x (cst f + cst g + 3) _ = _
    have e : cst f + cst g + 3 = 1 + (cst f + (1 + (cst g + 1))) := by
      rw [Nat.add_comm 1 (cst f + (1 + (cst g + 1))), Nat.add_assoc (cst f) (1 + (cst g + 1)) 1,
        Nat.add_comm 1 (cst g + 1), Nat.add_assoc (cst g + 1) 1 1, Nat.add_assoc (cst g) 1 2,
        <- Nat.add_assoc (cst f) (cst g) 3]
    rw [e, itS_add x 1 _ _ _ h1, itS_add x (cst f) _ _ _ h2, itS_add x 1 _ _ _ h3,
      itS_add x (cst g) 1 _ _ h4, h5]
    rfl

theorem cst_le : forall f : FmV (Sum Nat Nat), cst f <= 3 * nodesF f
  | .var _ => Nat.le_of_ble_eq_true rfl
  | .cst _ => Nat.le_of_ble_eq_true rfl
  | .neg f => by
    show cst f + 2 <= 3 * (nodesF f + 1)
    rw [Nat.mul_succ]
    exact Nat.add_le_add (cst_le f) (Nat.le_of_ble_eq_true rfl)
  | .and f g => by
    show cst f + cst g + 3 <= 3 * (nodesF f + nodesF g + 1)
    rw [Nat.mul_succ, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (cst_le f) (cst_le g)) (Nat.le_refl 3)
  | .or f g => by
    show cst f + cst g + 3 <= 3 * (nodesF f + nodesF g + 1)
    rw [Nat.mul_succ, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (cst_le f) (cst_le g)) (Nat.le_refl 3)

end Found.Pnp926

#print axioms Found.Pnp926.succ_add'
#print axioms Found.Pnp926.itS_add
#print axioms Found.Pnp926.itS_one
#print axioms Found.Pnp926.run_enc
#print axioms Found.Pnp926.cst_le

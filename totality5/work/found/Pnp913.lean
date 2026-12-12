/-
  T330 piece 913. found/Pnp913 -- the replay blocks compute the pass step (route (a)-2, route R1:
  the outputs of the blocks of Pnp900 and Pnp901 are exactly the stack update effStep and the check
  stepE of Pnp828 for the effect of the record, so they serve as the body of Pnp906).

  For a push of b on register e: the stack after the block is effStep d0 s (push e b) and the check
  is true (push_match, push_chk). For a pop of e: on e = d0 the stack is tl s and the check is
  eqO out (hd? s); on e != d0 the stack is s and the check is true (pop_eq, pop_ne). For a read of
  string k at index e: the stack is unchanged; on e = d0 the check is eqO out (strAt xs k (binV s)),
  otherwise true (rd_eq, rd_ne). For a jump and for no instruction: stack unchanged, check true
  (none_match).
    * beq_comm', push_match, push_chk, pop_eq, pop_ne, rd_eq, rd_ne, none_match.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp828

namespace Found.Pnp913

open Found.Pnp20 (selR)
open Found.Pnp774 (binV strAt)
open Found.Pnp786 (Ev hd? tl)
open Found.Pnp789 (eqO)
open Found.Pnp825 (Eff effStep)
open Found.Pnp828 (stepE)

theorem beq_comm' : forall a b : Nat, Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_comm' a b

theorem push_match (e d0 : Nat) (b : Bool) (s : List Bool) :
    selR (Nat.beq e d0) (b :: s) s = effStep d0 s (.push e b) := by
  show selR (Nat.beq e d0) (b :: s) s = selR (Nat.beq d0 e) (b :: s) s
  rw [beq_comm']

theorem push_chk (xs : List (List Bool)) (lg : Nat -> Ev) (ef : Nat -> Eff) (r t e : Nat) (b : Bool) (s : List Bool)
    (h : ef t = .push e b) : stepE xs lg ef r t s = true := by
  unfold stepE; rw [h]; rfl

theorem pop_eq (xs : List (List Bool)) (lg : Nat -> Ev) (ef : Nat -> Eff) (r t : Nat) (s : List Bool)
    (h : ef t = .pop r) :
    effStep r s (ef t) = tl s /\ stepE xs lg ef r t s = eqO (lg t).out (hd? s) := by
  rw [h]
  refine ⟨?_, ?_⟩
  · show selR (Nat.beq r r) (tl s) s = tl s
    rw [Found.Pnp10.beq_refl]; rfl
  · unfold stepE; rw [h]
    show (match Nat.beq r r with
      | false => true
      | true => eqO (lg t).out (hd? s)) = _
    rw [Found.Pnp10.beq_refl]

theorem pop_ne (xs : List (List Bool)) (lg : Nat -> Ev) (ef : Nat -> Eff) (r t e : Nat) (s : List Bool)
    (h : ef t = .pop e) (ne : Nat.beq e r = false) :
    effStep r s (ef t) = s /\ stepE xs lg ef r t s = true := by
  rw [h]
  refine ⟨?_, ?_⟩
  · show selR (Nat.beq r e) (tl s) s = s
    rw [beq_comm', ne]; rfl
  · unfold stepE; rw [h]
    show (match Nat.beq e r with
      | false => true
      | true => eqO (lg t).out (hd? s)) = _
    rw [ne]

theorem rd_eq (xs : List (List Bool)) (lg : Nat -> Ev) (ef : Nat -> Eff) (r t k : Nat) (s : List Bool)
    (h : ef t = .rd k r) :
    effStep r s (ef t) = s /\ stepE xs lg ef r t s = eqO (lg t).out (strAt xs k (binV s)) := by
  rw [h]
  refine ⟨rfl, ?_⟩
  unfold stepE; rw [h]
  show (match Nat.beq r r with
    | false => true
    | true => eqO (lg t).out (strAt xs k (binV s))) = _
  rw [Found.Pnp10.beq_refl]

theorem rd_ne (xs : List (List Bool)) (lg : Nat -> Ev) (ef : Nat -> Eff) (r t k e : Nat) (s : List Bool)
    (h : ef t = .rd k e) (ne : Nat.beq e r = false) :
    effStep r s (ef t) = s /\ stepE xs lg ef r t s = true := by
  rw [h]
  refine ⟨rfl, ?_⟩
  unfold stepE; rw [h]
  show (match Nat.beq e r with
    | false => true
    | true => eqO (lg t).out (strAt xs k (binV s))) = _
  rw [ne]

theorem none_match (xs : List (List Bool)) (lg : Nat -> Ev) (ef : Nat -> Eff) (r t : Nat) (s : List Bool)
    (h : ef t = .none) : effStep r s (ef t) = s /\ stepE xs lg ef r t s = true := by
  rw [h]
  refine ⟨rfl, ?_⟩
  unfold stepE; rw [h]; rfl

end Found.Pnp913

#print axioms Found.Pnp913.beq_comm'
#print axioms Found.Pnp913.push_match
#print axioms Found.Pnp913.push_chk
#print axioms Found.Pnp913.pop_eq
#print axioms Found.Pnp913.pop_ne
#print axioms Found.Pnp913.rd_eq
#print axioms Found.Pnp913.rd_ne
#print axioms Found.Pnp913.none_match

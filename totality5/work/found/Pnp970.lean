/-
  T330 piece 970. found/Pnp970 -- composing checking stages (route (a)-2, route R1: the universal
  check is a chain of stages, format, range, pc, registers and acceptance; each stage either passes
  its condition on to the next place or reaches Bad; two such stages make one whose condition is
  the conjunction, so the chain is assembled by repeated composition).

  StageSpec q o o' Bad Pre Post C: from any x with Pre x the run reaches o' with Post when C holds,
  and reaches Bad when C fails. stage_seq composes two stages when the first condition is decided;
  stage_conj4 chains four. stage_acc and stage_rej read a stage whose exit o' is the accepting place.
    * StageSpec; stage_seq, stage_conj4, stage_acc, stage_rej.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp799

namespace Found.Pnp970

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)

def StageSpec (xs : List (List Bool)) (q : List IIns) (o o' Bad : Nat) (Pre Post : (Nat -> List Bool) -> Prop)
    (C : Prop) : Prop :=
  (forall x, Pre x -> C -> Exists fun N => Exists fun y => IRuns xs q N o x o' y /\ Post y) /\
    (forall x, Pre x -> (C -> False) -> Exists fun N => Exists fun y => IRuns xs q N o x Bad y)

theorem stage_seq (xs : List (List Bool)) (q : List IIns) (o o1 o2 Bad : Nat)
    (Pre Mid Post : (Nat -> List Bool) -> Prop) (C1 C2 : Prop)
    (h1 : StageSpec xs q o o1 Bad Pre Mid C1) (h2 : StageSpec xs q o1 o2 Bad Mid Post C2) (d1 : C1 \/ (C1 -> False)) :
    StageSpec xs q o o2 Bad Pre Post (C1 /\ C2) := by
  refine ⟨fun x hx hc => ?_, fun x hx hn => ?_⟩
  · obtain ⟨N1, y1, R1, m1⟩ := h1.1 x hx hc.1
    obtain ⟨N2, y2, R2, p2⟩ := h2.1 y1 m1 hc.2
    exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o o1 o2 x y1 y2 R1 R2, p2⟩
  · cases d1 with
    | inr n1 => exact h1.2 x hx n1
    | inl c1 =>
      obtain ⟨N1, y1, R1, m1⟩ := h1.1 x hx c1
      obtain ⟨N2, y2, R2⟩ := h2.2 y1 m1 (fun c2 => hn ⟨c1, c2⟩)
      exact ⟨N1 + N2, y2, iruns_seq xs q N1 N2 o o1 Bad x y1 y2 R1 R2⟩

theorem stage_conj4 (xs : List (List Bool)) (q : List IIns) (o o1 o2 o3 o4 Bad : Nat)
    (P0 P1 P2 P3 P4 : (Nat -> List Bool) -> Prop) (C1 C2 C3 C4 : Prop)
    (h1 : StageSpec xs q o o1 Bad P0 P1 C1) (h2 : StageSpec xs q o1 o2 Bad P1 P2 C2)
    (h3 : StageSpec xs q o2 o3 Bad P2 P3 C3) (h4 : StageSpec xs q o3 o4 Bad P3 P4 C4)
    (d1 : C1 \/ (C1 -> False)) (d2 : C2 \/ (C2 -> False)) (d3 : C3 \/ (C3 -> False)) :
    StageSpec xs q o o4 Bad P0 P4 (C1 /\ C2 /\ C3 /\ C4) := by
  have h34 := stage_seq xs q o2 o3 o4 Bad P2 P3 P4 C3 C4 h3 h4 d3
  have h234 := stage_seq xs q o1 o2 o4 Bad P1 P2 P4 C2 (C3 /\ C4) h2 h34 d2
  exact stage_seq xs q o o1 o4 Bad P0 P1 P4 C1 (C2 /\ C3 /\ C4) h1 h234 d1

theorem stage_acc (xs : List (List Bool)) (q : List IIns) (o Acc Bad : Nat) (Pre Post : (Nat -> List Bool) -> Prop)
    (C : Prop) (h : StageSpec xs q o Acc Bad Pre Post C) (x : Nat -> List Bool) (hx : Pre x) (hc : C) :
    Exists fun N => Exists fun y => IRuns xs q N o x Acc y :=
  match h.1 x hx hc with
  | ⟨N, y, R, _⟩ => ⟨N, y, R⟩

theorem stage_rej (xs : List (List Bool)) (q : List IIns) (o Acc Bad : Nat) (Pre Post : (Nat -> List Bool) -> Prop)
    (C : Prop) (h : StageSpec xs q o Acc Bad Pre Post C) (x : Nat -> List Bool) (hx : Pre x) (hn : C -> False) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y :=
  h.2 x hx hn

end Found.Pnp970

#print axioms Found.Pnp970.stage_seq
#print axioms Found.Pnp970.stage_conj4
#print axioms Found.Pnp970.stage_acc
#print axioms Found.Pnp970.stage_rej

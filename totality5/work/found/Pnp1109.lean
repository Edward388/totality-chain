/-
  T330 piece 1109. found/Pnp1109 -- the collapse of the second level for classes of languages of
  string lists (route (a)-2, step (ix-2) in the many-string indexed model: an input is a list of
  strings, a witness is one more string at the end, and the universal phase of the second level
  binds one string y and the existential phase two strings z1, z2 (the universal simulator needs
  the simulated last-phase string and the log as two separate strings). As in Pnp782, if a class D
  is closed under pointwise equality and complement and contains its own witness class N D, it
  contains this second level; the proof searches the witnesses with upTo, innermost first).

  tot: the total length. NL, Pi2L: the witness class and the second level. gpi2_collapseL.
    * tot, NL, Pi2L; gpi2_collapseL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp782

namespace Found.Pnp1109

open Found.Pnp76 (upTo)
open Found.Pnp761 (bool_eq_of_iff)
open Found.Pnp768 (srch_iff)

def tot : List (List Bool) -> Nat
  | [] => 0
  | s :: r => s.length + tot r

section
variable (D : (List (List Bool) -> Bool) -> Prop)

/-- One more string of linear length at the end of the input. -/
def NL (L : List (List Bool) -> Bool) : Prop :=
  Exists fun V : List (List Bool) -> Bool => Exists fun a : Nat => Exists fun c : Nat => D V /\
    forall xs, L xs = true <-> Exists fun w : List Bool => w.length <= a * tot xs + c /\ V (xs ++ [w]) = true

/-- For all y, there are z1 and z2 (each of linear length in what precedes it) with V. -/
def Pi2L (L : List (List Bool) -> Bool) : Prop :=
  Exists fun V : List (List Bool) -> Bool => Exists fun a : Nat => Exists fun c : Nat => Exists fun a' : Nat =>
    Exists fun c' : Nat => D V /\ forall xs, L xs = true <->
      forall y : List Bool, y.length <= a * tot xs + c ->
        Exists fun z1 : List Bool => z1.length <= a' * tot (xs ++ [y]) + c' /\
          Exists fun z2 : List Bool => z2.length <= a' * tot ((xs ++ [y]) ++ [z1]) + c' /\
            V (((xs ++ [y]) ++ [z1]) ++ [z2]) = true

end

theorem gpi2_collapseL (D : (List (List Bool) -> Bool) -> Prop)
    (congr : forall L L', D L -> (forall x, L x = L' x) -> D L')
    (compl : forall L, D L -> D (fun x => !(L x)))
    (h : forall L, NL D L -> D L) (L : List (List Bool) -> Bool) (hs : Pi2L D L) : D L := by
  obtain ⟨V, a, c, a', c', hV, hL⟩ := hs
  let Q2 : List (List Bool) -> Bool := fun us => upTo (fun z => V (us ++ [z])) (a' * tot us + c')
  have hQ2 : D Q2 := h Q2 ⟨V, a', c', hV, fun us => srch_iff _ _⟩
  let Q1 : List (List Bool) -> Bool := fun us => upTo (fun z => Q2 (us ++ [z])) (a' * tot us + c')
  have hQ1 : D Q1 := h Q1 ⟨Q2, a', c', hQ2, fun us => srch_iff _ _⟩
  let M : List (List Bool) -> Bool := fun xs => upTo (fun y => !(Q1 (xs ++ [y]))) (a * tot xs + c)
  have hM : D M := h M ⟨fun ws => !(Q1 ws), a, c, compl Q1 hQ1, fun xs => srch_iff _ _⟩
  have q1 : forall us, Q1 us = true <-> Exists fun z1 : List Bool => z1.length <= a' * tot us + c' /\
      Exists fun z2 : List Bool => z2.length <= a' * tot (us ++ [z1]) + c' /\ V ((us ++ [z1]) ++ [z2]) = true :=
    fun us => Iff.intro
      (fun e => match (srch_iff _ _).1 e with
        | ⟨z1, b1, e2⟩ => match (srch_iff _ _).1 e2 with
          | ⟨z2, b2, v⟩ => ⟨z1, b1, z2, b2, v⟩)
      (fun e => match e with
        | ⟨z1, b1, z2, b2, v⟩ => (srch_iff _ _).2 ⟨z1, b1, (srch_iff _ _).2 ⟨z2, b2, v⟩⟩)
  refine congr _ _ (compl M hM) (fun xs => bool_eq_of_iff _ _ (Iff.intro (fun hx => ?_) (fun hx => ?_)))
  · refine (hL xs).2 (fun y hy => (q1 (xs ++ [y])).1 ?_)
    cases e : Q1 (xs ++ [y]) with
    | true => rfl
    | false =>
      have hm : M xs = true := (srch_iff _ _).2 ⟨y, hy, by show (!(Q1 (xs ++ [y]))) = true; rw [e]; rfl⟩
      have hx' : (!(M xs)) = true := hx
      rw [hm] at hx'
      exact Bool.noConfusion hx'
  · show (!(M xs)) = true
    cases e : M xs with
    | false => rfl
    | true =>
      obtain ⟨y, hy, hq⟩ := (srch_iff _ _).1 e
      have hq' : Q1 (xs ++ [y]) = true := (q1 (xs ++ [y])).2 ((hL xs).1 hx y hy)
      have hq'' : (!(Q1 (xs ++ [y]))) = true := hq
      rw [hq'] at hq''
      exact Bool.noConfusion hq''

end Found.Pnp1109

#print axioms Found.Pnp1109.gpi2_collapseL

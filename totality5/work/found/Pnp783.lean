/-
  T330 piece 783. found/Pnp783 -- the logical core of Karp-Lipton (route (a)-3: if NP has small
  circuits then the second level collapses; with Kannan's language this gives fixed-polynomial
  circuit lower bounds for the second level, the known part of the NP-versus-P/poly picture).

  Let out C u be the witness a circuit C writes on input u. WitC s V says: for every length n some
  circuit of size at most s n writes, on every u of length n that has a witness z for V, a witness.
  Then a universal-existential statement over strings y of one length is equivalent to an
  existential over circuits followed by a universal over y with no inner search (kl_core): the
  inner existential is replaced by the circuit's answer. Search-to-decision (Pnp86) is what turns
  decision circuits for NP into witness circuits; the polynomial-time placement comes next.
    * WitC, kl_core.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp4

namespace Found.Pnp783

/-- Size-s witness circuits for the relation V. -/
def WitC {Circ : Type} (sizeC : Circ -> Nat) (out : Circ -> List Bool -> List Bool) (s : Nat -> Nat)
    (V : List Bool -> List Bool -> Bool) : Prop :=
  forall n, Exists fun C : Circ => sizeC C <= s n /\
    forall u : List Bool, u.length = n -> (Exists fun z => V u z = true) -> V u (out C u) = true

/-- forall y exists z V (f y) z  iff  exists a small circuit answering every f y. -/
theorem kl_core {Circ : Type} (sizeC : Circ -> Nat) (out : Circ -> List Bool -> List Bool) (s : Nat -> Nat)
    (V : List Bool -> List Bool -> Bool) (hW : WitC sizeC out s V)
    (Y : List Bool -> Prop) (f : List Bool -> List Bool) (n : Nat) (hf : forall y, Y y -> (f y).length = n) :
    (forall y, Y y -> Exists fun z => V (f y) z = true) <->
      Exists fun C : Circ => sizeC C <= s n /\ forall y, Y y -> V (f y) (out C (f y)) = true :=
  Iff.intro
    (fun h => match hW n with
      | ⟨C, hs, hc⟩ => ⟨C, hs, fun y hy => hc (f y) (hf y hy) (h y hy)⟩)
    (fun h => match h with
      | ⟨C, _, hc⟩ => fun y hy => ⟨out C (f y), hc y hy⟩)

end Found.Pnp783

#print axioms Found.Pnp783.kl_core

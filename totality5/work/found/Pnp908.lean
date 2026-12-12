/-
  T330 piece 908. found/Pnp908 -- deciders as circuits reading circuit descriptions (route (a)-3:
  the candidates of the Karp--Lipton swap, Pnp905, are pairs (D, o') of a circuit and an output
  wire; D reads the description bits encD C o of Pnp760, padded with false; the description is
  self-delimiting, so padding does not change what the first bits say).

  lstB d j is bit j of d and false past its end; it does not change when bits are appended
  (lstB_app). semD o (D, o') C is wire o' of D on the bits of encD C o. With a pair (D, o') correct
  on circuits of size at most s, the swap of Pnp905 holds with these candidates (kl_desc).
    * lstB, semD; lstB_app, kl_desc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp905
import found.Pnp760

namespace Found.Pnp908

open Found.Pnp679 (Circ rdW evalC sizeC)
open Found.Pnp760 (encD)
open Found.Pnp863 (hwC)
open Found.Pnp890 (gA)
open Found.Pnp896 (rsC evO)
open Found.Pnp899 (fixAbove glue)

def lstB : List Bool -> Nat -> Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: d, j + 1 => lstB d j

theorem lstB_app (r : List Bool) : forall (d : List Bool) (j : Nat), j < d.length -> lstB (d ++ r) j = lstB d j
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: d, j + 1, h => lstB_app r d j (Nat.lt_of_succ_lt_succ h)

def semD (o : Nat) (Dc : Prod Circ Nat) (C : Circ) : Bool := rdW (evalC (lstB (encD C o)) Dc.1) Dc.2

theorem kl_desc (o n s : Nat) (V : Circ) (hV : sizeC V <= s)
    (good : Exists fun Dc : Prod Circ Nat =>
      (forall C, sizeC C <= s -> semD o Dc C = true -> Exists fun a => evO o C a = true) /\
      (forall C a, sizeC C <= s -> evO o C a = true -> semD o Dc C = true)) :
    (forall y : Nat -> Bool, Exists fun a => rdW (evalC (glue n a y) V) o = true) <->
      Exists fun Dc : Prod Circ Nat => forall y : Nat -> Bool,
        evO o (hwC (fixAbove n y) V) (gA rsC (semD o Dc) (hwC (fixAbove n y) V)) = true :=
  Found.Pnp905.kl_size o n s V hV (semD o) good

end Found.Pnp908

#print axioms Found.Pnp908.lstB_app
#print axioms Found.Pnp908.kl_desc

/-
  T330 piece 905. found/Pnp905 -- the Karp--Lipton swap with a size-bounded decider (route (a)-3:
  NP inside P/poly gives, for each size s, a candidate deciding satisfiability of the circuits of
  size at most s; fixing inputs keeps the size, Pnp863.sizeC_hw, so the greedy search stays inside
  size s and correctness there is enough).

  rsC keeps sizeC (sizeC_rs). For V of size at most s and a candidate correct on all circuits of
  size at most s, "for every y there is a with V(glue a y)" is equivalent to "there is a candidate
  c with the greedy input of c satisfying V with y fixed for every y" (kl_size).
    * sizeC_rs, sizeC_fix, kl_size.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp899
import found.Pnp902

namespace Found.Pnp905

open Found.Pnp679 (Circ rdW evalC sizeC)
open Found.Pnp863 (hwC sizeC_hw)
open Found.Pnp890 (gA)
open Found.Pnp896 (rsC evO law_circ cg_circ)
open Found.Pnp899 (fixAbove glue ev_fix dep_fix)

theorem sizeC_rs (C : Circ) (k : Nat) (b : Bool) : sizeC (rsC C k b) = sizeC C := sizeC_hw _ C

theorem sizeC_fix (n : Nat) (y : Nat -> Bool) (V : Circ) : sizeC (hwC (fixAbove n y) V) = sizeC V := sizeC_hw _ V

theorem kl_size {Cand : Type} (o n s : Nat) (V : Circ) (hV : sizeC V <= s) (sem : Cand -> Circ -> Bool)
    (good : Exists fun c : Cand =>
      (forall C, sizeC C <= s -> sem c C = true -> Exists fun a => evO o C a = true) /\
      (forall C a, sizeC C <= s -> evO o C a = true -> sem c C = true)) :
    (forall y : Nat -> Bool, Exists fun a => rdW (evalC (glue n a y) V) o = true) <->
      Exists fun c : Cand => forall y : Nat -> Bool,
        evO o (hwC (fixAbove n y) V) (gA rsC (sem c) (hwC (fixAbove n y) V)) = true := by
  have K := Found.Pnp902.kl_swapQ rsC (evO o) (fun C k b a => law_circ o C k b a)
    (fun C a a' h => cg_circ o C a a' h) (fun C => sizeC C <= s)
    (fun C k b hq => by show sizeC (rsC C k b) <= s; rw [sizeC_rs]; exact hq) sem good
    (fun y => hwC (fixAbove n y) V) (fun y => by show sizeC (hwC (fixAbove n y) V) <= s; rw [sizeC_fix]; exact hV)
    n (fun y a a' h => dep_fix o n V y a a' h)
  constructor
  · intro h
    exact K.1 (fun y => match h y with
      | ⟨a, ha⟩ => ⟨a, (ev_fix o n V y a).trans ha⟩)
  · intro h y
    match K.2 h y with
    | ⟨a, ha⟩ => exact ⟨a, (ev_fix o n V y a).symm.trans ha⟩

end Found.Pnp905

#print axioms Found.Pnp905.sizeC_rs
#print axioms Found.Pnp905.sizeC_fix
#print axioms Found.Pnp905.kl_size

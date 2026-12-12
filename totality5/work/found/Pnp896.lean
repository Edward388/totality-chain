/-
  T330 piece 896. found/Pnp896 -- circuit satisfiability is self-reducible (route (a)-3: the laws
  of Pnp890 hold for circuits with input k fixed by Pnp863, so the greedy search and the
  Karp--Lipton swap, Pnp893, apply to circuits).

  fix1 k b fixes input k to b and leaves the others free. rsC C k b = hwC (fix1 k b) C, and
  evO o C a is wire o of C on input a. Then evO o (rsC C k b) a = evO o C (setB a k b) (law_circ)
  and evO o C depends on a pointwise (cg_circ). With these, a correct decision procedure for
  circuit satisfiability yields satisfying inputs (greedy_circ).
    * fix1, rsC, evO; mrg_fix1, law_circ, cg_circ, greedy_circ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp890
import found.Pnp863
import found.Pnp836

namespace Found.Pnp896

open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp863 (hwC mrg mrgI evalC_hw)
open Found.Pnp836 (accC_congr)
open Found.Pnp890 (setB gA greedy_sat)

def fix1 (k : Nat) (b : Bool) (j : Nat) : Option Bool :=
  match Nat.beq j k with
  | true => some b
  | false => none

def rsC (C : Circ) (k : Nat) (b : Bool) : Circ := hwC (fix1 k b) C

def evO (o : Nat) (C : Circ) (a : Nat -> Bool) : Bool := rdW (evalC a C) o

theorem mrg_fix1 (k : Nat) (b : Bool) (a : Nat -> Bool) (j : Nat) : mrg (fix1 k b) a j = setB a k b j := by
  show mrgI (fix1 k b j) (a j) = setB a k b j
  unfold fix1 setB
  cases Nat.beq j k with
  | true => rfl
  | false => rfl

theorem law_circ (o : Nat) (C : Circ) (k : Nat) (b : Bool) (a : Nat -> Bool) :
    evO o (rsC C k b) a = evO o C (setB a k b) := by
  show rdW (evalC a (hwC (fix1 k b) C)) o = rdW (evalC (setB a k b) C) o
  rw [evalC_hw]
  exact congrArg (fun v => rdW v o) (accC_congr _ _ (mrg_fix1 k b a) [] C)

theorem cg_circ (o : Nat) (C : Circ) (a a' : Nat -> Bool) (h : forall j, a j = a' j) : evO o C a = evO o C a' :=
  congrArg (fun v => rdW v o) (accC_congr a a' h [] C)

theorem greedy_circ (o : Nat) (D : Circ -> Bool)
    (hD1 : forall C, D C = true -> Exists fun a => evO o C a = true)
    (hD2 : forall C a, evO o C a = true -> D C = true) (C : Circ) (n : Nat)
    (dep : forall a a' : Nat -> Bool, (forall j, j < n -> a j = a' j) -> evO o C a = evO o C a')
    (hs : Exists fun a => evO o C a = true) : evO o C (gA rsC D C) = true :=
  greedy_sat rsC D (evO o) (fun C k b a => law_circ o C k b a) (fun C a a' h => cg_circ o C a a' h) hD1 hD2 C n dep hs

end Found.Pnp896

#print axioms Found.Pnp896.mrg_fix1
#print axioms Found.Pnp896.law_circ
#print axioms Found.Pnp896.cg_circ
#print axioms Found.Pnp896.greedy_circ

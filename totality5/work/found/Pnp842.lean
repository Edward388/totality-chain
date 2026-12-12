/-
  T330 piece 842. found/Pnp842 -- the violation circuit and its size (route (a)-3: a base circuit
  A, q copies of the table circuit Tb fed from A, and a check circuit K fed from the inputs and
  the copies; its size is |A| + q |Tb| + |K| in gates and wires).

  Renaming keeps gate counts (gates_renF), sizes add over concatenation (sizeC_app), compG keeps
  the size (sizeC_compG), and q copies cost q times the size (sizeC_copies). viol A Tb fs oj K is
  the circuit A ++ copies Tb |A| fs ++ compG (|A| + q |Tb|) oj K; sizeC_viol is its size, and
  viol_out reads output wire o of K: it is wire o of K run on the input j |-> value of oj j over
  the wires of A ++ copies (when oj reads only those wires), and a feed .inr (|A| + (j |Tb| + oT))
  with j < q and oT < |Tb| carries wire oT of Tb run on the j-th feed (viol_feed).
    * viol; gates_renF, sizeC_app, sizeC_map, sizeC_compG, sizeC_copies, sizeC_viol, viol_out, viol_feed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp839

namespace Found.Pnp842

open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ rdW rdV evalC sizeC)
open Found.Pnp830 (renF)
open Found.Pnp833 (compG compVG FeedOK rdW_compG len_evalC)
open Found.Pnp836 (copies len_copies)
open Found.Pnp839 (nthF rdW_copies)
open Found.Pnp763 (len_app')

theorem gates_renF {A B : Type} (h : A -> B) : forall f : FmV A, gatesV (renF h f) = gatesV f
  | .var _ => rfl
  | .cst _ => rfl
  | .neg f => gates_renF h f
  | .and f g => by
    show gatesV (renF h f) + gatesV (renF h g) + 1 = gatesV f + gatesV g + 1
    rw [gates_renF h f, gates_renF h g]
  | .or f g => by
    show gatesV (renF h f) + gatesV (renF h g) + 1 = gatesV f + gatesV g + 1
    rw [gates_renF h f, gates_renF h g]

theorem sizeC_app : forall C D : Circ, sizeC (C ++ D) = sizeC C + sizeC D
  | [], D => (Nat.zero_add _).symm
  | g :: C, D => by
    show gatesV g + 1 + sizeC (C ++ D) = gatesV g + 1 + sizeC C + sizeC D
    rw [sizeC_app C D, Nat.add_assoc (gatesV g + 1)]

theorem sizeC_map (h : Sum Nat Nat -> Sum Nat Nat) : forall C : Circ, sizeC (C.map (renF h)) = sizeC C
  | [] => rfl
  | g :: C => by
    show gatesV (renF h g) + 1 + sizeC (C.map (renF h)) = gatesV g + 1 + sizeC C
    rw [gates_renF, sizeC_map h C]

theorem sizeC_compG (B : Nat) (oj : Nat -> Sum Nat Nat) (C : Circ) : sizeC (compG B oj C) = sizeC C :=
  sizeC_map _ C

theorem sizeC_copies (C : Circ) : forall (B : Nat) (fs : List (Nat -> Sum Nat Nat)),
    sizeC (copies C B fs) = fs.length * sizeC C
  | _, [] => (Nat.zero_mul _).symm
  | B, oj :: fs => by
    show sizeC (compG B oj C ++ copies C (B + C.length) fs) = (fs.length + 1) * sizeC C
    rw [sizeC_app, sizeC_compG, sizeC_copies C _ fs, Nat.succ_mul, Nat.add_comm]

/-- The violation circuit. -/
def viol (A Tb : Circ) (fs : List (Nat -> Sum Nat Nat)) (oj : Nat -> Sum Nat Nat) (K : Circ) : Circ :=
  (A ++ copies Tb A.length fs) ++ compG (A ++ copies Tb A.length fs).length oj K

theorem sizeC_viol (A Tb : Circ) (fs : List (Nat -> Sum Nat Nat)) (oj : Nat -> Sum Nat Nat) (K : Circ) :
    sizeC (viol A Tb fs oj K) = sizeC A + fs.length * sizeC Tb + sizeC K := by
  show sizeC ((A ++ copies Tb A.length fs) ++ compG _ oj K) = _
  rw [sizeC_app, sizeC_app, sizeC_copies, sizeC_compG]

theorem viol_out (x : Nat -> Bool) (A Tb : Circ) (fs : List (Nat -> Sum Nat Nat)) (oj : Nat -> Sum Nat Nat) (K : Circ)
    (hoj : FeedOK (A ++ copies Tb A.length fs).length oj) (o : Nat) :
    rdW (evalC x (viol A Tb fs oj K)) ((A ++ copies Tb A.length fs).length + o) =
      rdW (evalC (fun j => rdV x (evalC x (A ++ copies Tb A.length fs)) (oj j)) K) o :=
  rdW_compG x _ K oj hoj o

theorem viol_feed (x : Nat -> Bool) (A Tb : Circ) (fs : List (Nat -> Sum Nat Nat))
    (hf : forall f, List.Mem f fs -> FeedOK A.length f) (j oT : Nat) (hj : j < fs.length) (ho : oT < Tb.length) :
    rdV x (evalC x (A ++ copies Tb A.length fs)) (.inr (A.length + (j * Tb.length + oT))) =
      rdW (evalC (fun i => rdV x (evalC x A) (nthF fs j i)) Tb) oT :=
  rdW_copies x A Tb fs hf j oT hj ho

end Found.Pnp842

#print axioms Found.Pnp842.gates_renF
#print axioms Found.Pnp842.sizeC_app
#print axioms Found.Pnp842.sizeC_map
#print axioms Found.Pnp842.sizeC_compG
#print axioms Found.Pnp842.sizeC_copies
#print axioms Found.Pnp842.sizeC_viol
#print axioms Found.Pnp842.viol_out
#print axioms Found.Pnp842.viol_feed

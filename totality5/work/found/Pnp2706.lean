/-
  T330 piece 2706. found/Pnp2706 -- H67 path (i), piece K6f-10: the size of the threshold circuit.
  The threshold circuit of Pnp2705 is the chain of query gadgets followed by the counter rows. The chain costs, on
  top of C1, the sum over the seeds of (question size + 1 + sizeC Ch) (chain_sizeS); a seed's question formulas cost
  at most |W| 3 2^k plus their length (size_qEf); the rows cost at most (|T| + 1) 3 (theta + 1) (Pnp2702). Together
  (thr_size): sizeC C1 + sum over T of (|W| 3 2^k + |qEf z| + 1 + sizeC Ch) + (|T| + 1) 3 (theta + 1).
    * sumN, chain_sizeS, size_qEf, sum_mono, thr_size.
  CIC dependence: none.
-/
import found.Pnp2705
namespace Found.Pnp2706
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp2696 (V RB QF)
open Found.Pnp2697 (qGad fW)
open Found.Pnp2699 (ptF prF)
open Found.Pnp2702 (rowsF)
open Found.Pnp2703 (chain)
open Found.Pnp2705 (ansF qEf)

/-- Sum of a cost over a list. -/
def sumN {A : Type} (c : A -> Nat) : List A -> Nat
  | [] => 0
  | z :: T => c z + sumN c T

theorem chain_sizeS (Ch : Circ) (o : Nat) (Ef : List Bool -> List V) : forall (T : List (List Bool)) (C : Circ),
    sizeC (chain Ch o Ef C T).1 ≤ sizeC C + sumN (fun z => sizeC (Ef z) + 1 + sizeC Ch) T
  | [], C => Nat.le_add_right _ _
  | z :: T, C => by
    show sizeC (chain Ch o Ef (qGad C (Ef z) Ch) T).1 ≤ sizeC C + (sizeC (Ef z) + 1 + sizeC Ch + sumN _ T)
    have h1 := chain_sizeS Ch o Ef T (qGad C (Ef z) Ch)
    have h2 : sizeC (qGad C (Ef z) Ch) = sizeC C + (sizeC (Ef z) + 1 + sizeC Ch) := by
      unfold qGad
      rw [Found.Pnp2693.size_plug, Found.Pnp2693.size_app, Found.Pnp2693.size_app]
      show sizeC C + (sizeC (Ef z) + (0 + 1 + 0)) + sizeC Ch = _
      generalize sizeC C = P
      generalize sizeC (Ef z) = Q
      generalize sizeC Ch = R
      lib_nat
    rw [h2] at h1
    rw [<- Nat.add_assoc]
    exact h1

theorem size_qEf (l L n m k base : Nat) (W : List (List Nat)) (hWk : forall ws, List.Mem ws W -> ws.length = k)
    (z : List Bool) : sizeC (qEf l L n m k base W z) ≤ W.length * (3 * 2 ^ k) + (qEf l L n m k base W z).length := by
  unfold qEf
  rw [Found.Pnp2699.size_gS, Found.Pnp2700.gS_hInF]
  exact Nat.add_le_add_right (Found.Pnp2699.gS_QW k base W hWk) _

theorem sum_mono {A : Type} (c d : A -> Nat) (h : forall z, c z ≤ d z) : forall T : List A, sumN c T ≤ sumN d T
  | [] => Nat.le_refl 0
  | z :: T => Nat.add_le_add (h z) (sum_mono c d h T)

/-- **The size of the threshold circuit.** -/
theorem thr_size (l L n m k base : Nat) (W : List (List Nat)) (hWk : forall ws, List.Mem ws W -> ws.length = k)
    (Ch : Circ) (o : Nat) (C1 : Circ) (T : List (List Bool)) (th : Nat) :
    sizeC ((chain Ch o (qEf l L n m k base W) C1 T).1 ++
        rowsF (chain Ch o (qEf l L n m k base W) C1 T).1.length (th + 1) (ansF (chain Ch o (qEf l L n m k base W) C1 T).2)
          T.length) ≤
      sizeC C1 + sumN (fun z => W.length * (3 * 2 ^ k) + (qEf l L n m k base W z).length + 1 + sizeC Ch) T +
        (T.length + 1) * (3 * (th + 1)) := by
  rw [Found.Pnp2693.size_app]
  apply Nat.add_le_add
  · exact Nat.le_trans (chain_sizeS Ch o _ T C1) (Nat.add_le_add_left (sum_mono _ _ (fun z =>
      Nat.add_le_add_right (Nat.add_le_add_right (size_qEf l L n m k base W hWk z) _) _) T) _)
  · exact Found.Pnp2702.size_rows _ _ _ (Found.Pnp2705.gates_ansF _) _

end Found.Pnp2706

#print axioms Found.Pnp2706.chain_sizeS
#print axioms Found.Pnp2706.size_qEf
#print axioms Found.Pnp2706.sum_mono
#print axioms Found.Pnp2706.thr_size

/-
  T330 piece 2725. found/Pnp2725 -- H67 path (i), piece K6f-17c: a concrete bound for one threshold gadget.
  By Pnp2706.thr_size and the fixed question length (Pnp2724.len_qEf), a threshold gadget with point wire lists W
  (each of length n + 1, at most Wb of them), seeds g m (at most Tb of them, each of length m (l L + 1) + m, m < M)
  and circuits Cf of size at most SC adds at most
  Gc = Tb (Wb 3 2^(n+1) + QB + 1 + SC) + (Tb + 1) 3 (hh + 1), where QB bounds the question length hInLen ... for
  |W| <= Wb (thr_G).
    * sumN_le, thr_G.
  CIC dependence: none.
-/
import found.Pnp2724
namespace Found.Pnp2725
set_option autoImplicit false
open Found.Pnp679 (Circ sizeC)
open Found.Pnp2706 (sumN)
open Found.Pnp2713 (thrC)

theorem sumN_le {A : Type} (c : A -> Nat) (B : Nat) : forall T : List A, (forall z, List.Mem z T -> c z ≤ B) -> sumN c T ≤ T.length * B
  | [], _ => Nat.zero_le _
  | z :: T, h => by
    show c z + sumN c T ≤ (T.length + 1) * B
    have e : (T.length + 1) * B = B + T.length * B := by lib_nat
    rw [e]
    exact Nat.add_le_add (h z (.head _)) (sumN_le c B T (fun z' hz => h z' (.tail _ hz)))

/-- **One gadget's size increase.** -/
theorem thr_G (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (base : Nat) (W : List (List Nat))
    (ps : List (List Bool)) (y : List Bool) (g : Nat -> List (List Bool)) (hh m : Nat) (C1 : Circ)
    (Wb Tb QB SC : Nat) (hW : forall ws, List.Mem ws W -> ws.length = n + 1) (hWb : W.length ≤ Wb)
    (hT : forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) (hTb : (g m).length ≤ Tb)
    (hQB : Found.Pnp2677.hInLen l L n m (Found.Pnp2684.qlen n W.length) (l * L + 1) (m * (l * L + 1)) m ≤ QB)
    (hSC : sizeC (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 ≤ SC) :
    sizeC (thrC n L l f Cf (n + 1) base W ps y g hh m C1) ≤
      sizeC C1 + (Tb * (Wb * (3 * 2 ^ (n + 1)) + QB + 1 + SC) + (Tb + 1) * (3 * (hh + 1))) := by
  unfold thrC Found.Pnp2713.chR
  have h1 := Found.Pnp2706.thr_size l L n m (n + 1) base W hW (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1
    (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 C1 (g m) hh
  refine Nat.le_trans h1 ?_
  have h2 : sumN (fun z => W.length * (3 * 2 ^ (n + 1)) + (Found.Pnp2705.qEf l L n m (n + 1) base W z).length + 1 +
      sizeC (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1) (g m) ≤ (g m).length * (Wb * (3 * 2 ^ (n + 1)) + QB + 1 + SC) := by
    apply sumN_le
    intro z hz
    rw [Found.Pnp2724.len_qEf l L n m base W hW z (hT z hz)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ hWb) hQB) 1) hSC
  have h3 := Nat.mul_le_mul_right (Wb * (3 * 2 ^ (n + 1)) + QB + 1 + SC) hTb
  have h4 := Nat.mul_le_mul_right (3 * (hh + 1)) (Nat.succ_le_succ hTb)
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.le_trans h2 h3) h4) _

end Found.Pnp2725

#print axioms Found.Pnp2725.sumN_le
#print axioms Found.Pnp2725.thr_G

/-
  T330 piece 2724. found/Pnp2724 -- H67 path (i), piece K6f-17b: the length of a gadget's question formulas.
  The size bound of a threshold gadget (Pnp2706.thr_size) contains the length of the question formulas qEf z. For
  point wire lists of length k = n + 1 the context formulas QF have length qlen n |W| (len_QF, as Pnp2684.qlen), and
  for a seed z of length m (l L + 1) + m the question formulas have the fixed length
  hInLen l L n m (qlen n |W|) (l L + 1) (m (l L + 1)) m (len_qEf, Pnp2677.hInLen), independent of z.
    * len_dblF, len_encF, len_trF, len_cstF, len_pchainF, len_QF, len_take', len_drop', len_hInF, len_qEf.
  CIC dependence: none.
-/
import found.Pnp2723
namespace Found.Pnp2724
set_option autoImplicit false
open Found.Pnp2696 (V dblF encF trF pchainF QF)
open Found.Pnp2699 (ptF prF)
open Found.Pnp2700 (cstF hInF)
open Found.Pnp2705 (qEf)

theorem len_dblF : forall l : List V, (dblF l).length = l.length + l.length
  | [] => rfl
  | _ :: l => by
    show (dblF l).length + 1 + 1 = l.length + 1 + (l.length + 1)
    rw [len_dblF l]
    lib_nat

theorem len_encF (u v : List V) : (encF u v).length = u.length + u.length + (v.length + 2) := by
  unfold encF
  rw [Found.Pnp2621.len_app', len_dblF]
  rfl

theorem len_trF : forall n, (trF n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_trF n)

theorem len_cstF : forall D : List Bool, (cstF D).length = D.length
  | [] => rfl
  | _ :: D => congrArg (· + 1) (len_cstF D)

theorem len_pchainF (k base : Nat) : forall W : List (List Nat), (forall ws, List.Mem ws W -> ws.length = k) ->
    (pchainF (W.map (prF k base))).length = W.length * (4 * k + 8)
  | [], _ => (Nat.zero_mul _).symm
  | ws :: W, h => by
    show (encF (encF (ptF ws) [Found.Pnp2694.mxI k base (ptF ws)]) (pchainF (W.map (prF k base)))).length = _
    rw [len_encF, len_encF, Found.Pnp2699.len_ptF, h ws (.head _), len_pchainF k base W (fun w hw => h w (.tail _ hw))]
    show k + k + (0 + 1 + 2) + (k + k + (0 + 1 + 2)) + (W.length * (4 * k + 8) + 2) = (W.length + 1) * (4 * k + 8)
    generalize W.length = A
    lib_nat

theorem len_QF (n base : Nat) (W : List (List Nat)) (h : forall ws, List.Mem ws W -> ws.length = n + 1) :
    (QF (W.map (prF (n + 1) base))).length = Found.Pnp2684.qlen n W.length := by
  unfold QF
  rw [len_encF, len_trF, Found.Pnp2694.len_map', len_pchainF (n + 1) base W h]
  unfold Found.Pnp2684.qlen
  generalize W.length = A
  lib_nat

theorem len_take' : forall (a : Nat) (z : List Bool), a ≤ z.length -> (List.take a z).length = a
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, _ :: z, h => congrArg (· + 1) (len_take' a z (Nat.le_of_succ_le_succ h))

theorem len_drop' : forall (a b : Nat) (z : List Bool), z.length = a + b -> (List.drop a z).length = b
  | 0, b, _, h => h.trans (Nat.zero_add b)
  | _ + 1, b, [], h => absurd h (fun e => Nat.noConfusion (e.trans (Nat.succ_add _ b)))
  | a + 1, b, _ :: z, h => len_drop' a b z (Nat.succ.inj (h.trans (Nat.succ_add a b)))

theorem len_hInF (l L n m : Nat) (E : List V) (D s t : List Bool) :
    (hInF l L n m E D s t).length = Found.Pnp2677.hInLen l L n m E.length D.length s.length t.length := by
  unfold hInF Found.Pnp2677.hInLen
  rw [len_encF, len_encF, len_encF, len_encF, len_encF, len_encF, len_encF, len_encF, len_encF,
    len_trF, len_trF, len_trF, len_trF, len_trF, len_cstF, len_cstF, len_cstF]
  have e0 : ([] : List V).length = 0 := rfl
  rw [e0]
  generalize E.length = e
  generalize D.length = d
  generalize s.length = a
  generalize t.length = b
  lib_nat

/-- **The question formulas have a fixed length.** -/
theorem len_qEf (l L n m base : Nat) (W : List (List Nat)) (h : forall ws, List.Mem ws W -> ws.length = n + 1)
    (z : List Bool) (hz : z.length = m * (l * L + 1) + m) :
    (qEf l L n m (n + 1) base W z).length =
      Found.Pnp2677.hInLen l L n m (Found.Pnp2684.qlen n W.length) (l * L + 1) (m * (l * L + 1)) m := by
  unfold qEf
  rw [len_hInF, len_QF n base W h, len_take' _ z (by rw [hz]; exact Nat.le_add_right _ _), len_drop' _ m z hz]
  show Found.Pnp2677.hInLen l L n m _ ((Found.Pnp2654.zs (l * L)).length + 1) _ _ = _
  rw [Found.Pnp2654.zs_len]

end Found.Pnp2724

#print axioms Found.Pnp2724.len_dblF
#print axioms Found.Pnp2724.len_encF
#print axioms Found.Pnp2724.len_trF
#print axioms Found.Pnp2724.len_cstF
#print axioms Found.Pnp2724.len_pchainF
#print axioms Found.Pnp2724.len_QF
#print axioms Found.Pnp2724.len_take'
#print axioms Found.Pnp2724.len_drop'
#print axioms Found.Pnp2724.len_hInF
#print axioms Found.Pnp2724.len_qEf

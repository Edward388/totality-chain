/-
  T330 piece 2736. found/Pnp2736 -- H67 path (i), piece K6f-20b: the threshold gadget with value-wire questions.
  qEV is the question of Pnp2705.qEf built from points with value wires (Pnp2735.prV) instead of multiplexers. If the
  value wires carry the table values (hv), the threshold gadget on it decides the hitZ threshold exactly as before
  (thr_gadV, the value-wire form of Pnp2727.thr_gadL). The question has the same fixed length as before
  (len_QV, len_qEV, as Pnp2724.len_qEf), and now no gates.
    * qEV, thr_gadV, len_pchainV, len_QV, len_qEV.
  CIC dependence: none.
-/
import found.Pnp2735
namespace Found.Pnp2736
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2694 (idx)
open Found.Pnp2696 (V RB QF)
open Found.Pnp2699 (ptF prF)
open Found.Pnp2700 (hInF rbL)
open Found.Pnp2702 (cntA rowsF)
open Found.Pnp2703 (chain)
open Found.Pnp2591 (wcnt)
open Found.Pnp2705 (ansF thr_core wcnt_congr)
open Found.Pnp2735 (prV)

/-- The question with value-wire points. -/
def qEV (l L n m : Nat) (W : List (Prod (List Nat) Nat)) (z : List Bool) : List V :=
  hInF l L n m (QF (W.map prV)) (false :: Found.Pnp2654.zs (l * L)) (List.take (m * (l * L + 1)) z)
    (List.drop (m * (l * L + 1)) z)

theorem thr_gadV (n L l m : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat)
    (x : Nat -> Bool) (C1 : Circ) (W : List (Prod (List Nat) Nat))
    (hWK : forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < C1.length) /\ p.2 < C1.length)
    (hv : forall p, List.Mem p W -> rdV x (evalC x C1) (.inr p.2) = f (mapL (evV (rdV x (evalC x C1))) (ptF p.1)))
    (ps : List (List Bool)) (y : List Bool) (hC : Found.Pnp2727.LSpec n L l f Cf m (ps, y))
    (hP : W.map (fun p => mapL (evV (rdV x (evalC x C1))) (ptF p.1)) = ps ++ [y])
    (ho : (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (T : List (List Bool)) (hT : forall z, List.Mem z T -> z.length = m * (l * L + 1) + m) (th : Nat) :
    rdW (evalC x ((chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2
          (qEV l L n m W) C1 T).1 ++
        rowsF (chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2
          (qEV l L n m W) C1 T).1.length (th + 1)
          (ansF (chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2
          (qEV l L n m W) C1 T).2) T.length))
      ((chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2
          (qEV l L n m W) C1 T).1.length + T.length * (th + 1) + th) =
    Nat.ble th (wcnt (Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) T) := by
  have hE : forall z, rbL C1.length (qEV l L n m W z) := fun z =>
    Found.Pnp2700.rb_hInF _ _ _ _ _ _ _ _ _ (Found.Pnp2735.rb_QV C1.length W hWK)
  rw [thr_core x _ _ (qEV l L n m W) C1 hE ho T th]
  apply congrArg (Nat.ble th)
  rw [<- Found.Pnp2727.wcnt_circL n L l m f Cf (ps, y) hC T hT]
  apply wcnt_congr
  intro z _
  show rdW (evalC (asg (mapL (evV (rdV x (evalC x C1))) (hInF l L n m (QF (W.map prV))
      (false :: Found.Pnp2654.zs (l * L)) (List.take (m * (l * L + 1)) z) (List.drop (m * (l * L + 1)) z))))
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1) (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 = _
  rw [Found.Pnp2700.ev_hInF, Found.Pnp2735.ev_QV (rdV x (evalC x C1)) f W hv, hP]
  rfl

theorem len_pchainV (k : Nat) : forall W : List (Prod (List Nat) Nat), (forall p, List.Mem p W -> p.1.length = k) ->
    (Found.Pnp2696.pchainF (W.map prV)).length = W.length * (4 * k + 8)
  | [], _ => (Nat.zero_mul _).symm
  | p :: W, h => by
    show (Found.Pnp2696.encF (Found.Pnp2696.encF (ptF p.1) [FmV.var (.inr p.2)]) (Found.Pnp2696.pchainF (W.map prV))).length = _
    rw [Found.Pnp2724.len_encF, Found.Pnp2724.len_encF, Found.Pnp2699.len_ptF, h p (.head _),
      len_pchainV k W (fun w hw => h w (.tail _ hw))]
    show k + k + (0 + 1 + 2) + (k + k + (0 + 1 + 2)) + (W.length * (4 * k + 8) + 2) = (W.length + 1) * (4 * k + 8)
    generalize W.length = A
    lib_nat

theorem len_QV (n : Nat) (W : List (Prod (List Nat) Nat)) (h : forall p, List.Mem p W -> p.1.length = n + 1) :
    (QF (W.map prV)).length = Found.Pnp2684.qlen n W.length := by
  unfold QF
  rw [Found.Pnp2724.len_encF, Found.Pnp2724.len_trF, Found.Pnp2694.len_map', len_pchainV (n + 1) W h]
  unfold Found.Pnp2684.qlen
  generalize W.length = A
  lib_nat

theorem len_qEV (l L n m : Nat) (W : List (Prod (List Nat) Nat)) (h : forall p, List.Mem p W -> p.1.length = n + 1)
    (z : List Bool) (hz : z.length = m * (l * L + 1) + m) :
    (qEV l L n m W z).length =
      Found.Pnp2677.hInLen l L n m (Found.Pnp2684.qlen n W.length) (l * L + 1) (m * (l * L + 1)) m := by
  unfold qEV
  rw [Found.Pnp2724.len_hInF, len_QV n W h, Found.Pnp2724.len_take' _ z (by rw [hz]; exact Nat.le_add_right _ _),
    Found.Pnp2724.len_drop' _ m z hz]
  show Found.Pnp2677.hInLen l L n m _ ((Found.Pnp2654.zs (l * L)).length + 1) _ _ = _
  rw [Found.Pnp2654.zs_len]

end Found.Pnp2736

#print axioms Found.Pnp2736.thr_gadV
#print axioms Found.Pnp2736.len_pchainV
#print axioms Found.Pnp2736.len_QV
#print axioms Found.Pnp2736.len_qEV

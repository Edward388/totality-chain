/-
  T330 piece 2727. found/Pnp2727 -- H67 path (i), piece K6f-18a: the counter spec at one hash length and question.
  The round circuit (Pnp2705 .. Pnp2722) was proved under Pnp2679.CSpec, correctness of the counter circuits at every
  hash length m and question q and for seed tails t of every length. The P/poly hypothesis gives circuits only for
  m < M and short questions (Pnp2682.CSpecB), and a gadget only asks at one m and one q = (ps, y) with |t| = m.
  LSpec is that local spec. From it the circuit counts equal the hitZ counts (wcnt_circL, the local form of
  Pnp2679.wcnt_circ), the threshold gadget decides the hitZ threshold (thr_gadL, the local form of Pnp2705.thr_gad),
  and CSpecB gives LSpec at every m < M and every question shorter than Qb (lspec_of_B).
    * LSpec, wcnt_circL, thr_gadL, lspec_of_B.
  CIC dependence: none.
-/
import found.Pnp2726
namespace Found.Pnp2727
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
open Found.Pnp2705 (ansF qEf thr_core wcnt_congr)

/-- The counter circuits are right at hash length m and question q, on seed tails of length m. -/
def LSpec (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (m : Nat)
    (q : Prod (List (List Bool)) (List Bool)) : Prop :=
  forall s t : List Bool, s.length = m * (l * L + 1) -> t.length = m ->
    (rdW (evalC (asg (Found.Pnp2676.hIn l L n m (Found.Pnp2679.Qof f q) (false :: Found.Pnp2654.zs (l * L)) s t))
        (Cf m (Found.Pnp2679.Qof f q).length).1) (Cf m (Found.Pnp2679.Qof f q).length).2 = true <->
      Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q) (s ++ t) = true)

theorem wcnt_circL (n L l m : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat)
    (q : Prod (List (List Bool)) (List Bool)) (hC : LSpec n L l f Cf m q) :
    forall T : List (List Bool), (forall z, List.Mem z T -> z.length = m * (l * L + 1) + m) ->
      Found.Pnp2679.wcntC n L l m Cf (Found.Pnp2679.Qof f q) T =
        wcnt (Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q)) T
  | [], _ => rfl
  | z :: T, hT => by
    show cond _ 1 0 + Found.Pnp2679.wcntC n L l m Cf (Found.Pnp2679.Qof f q) T = cond _ 1 0 + _
    rw [wcnt_circL n L l m f Cf q hC T (fun z' h => hT z' (.tail _ h))]
    have hs := Found.Pnp2679.len_take_add (m * (l * L + 1)) m z (hT z (.head _))
    have ht := Found.Pnp2679.len_drop_add (m * (l * L + 1)) m z (hT z (.head _))
    have e := Found.Pnp2679.bool_eq_of_iff _ _ (hC _ (List.drop (m * (l * L + 1)) z) hs ht)
    rw [Found.Pnp2671.take_drop'] at e
    exact congrArg (fun b : Bool => cond b 1 0 +
      wcnt (Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L q)) T) e

theorem thr_gadL (n L l m : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat)
    (x : Nat -> Bool) (C1 : Circ) (k base : Nat) (W : List (List Nat))
    (hWk : forall ws, List.Mem ws W -> ws.length = k)
    (hWK : forall ws, List.Mem ws W -> forall w, List.Mem w ws -> w < C1.length)
    (hx : forall y : List Bool, y.length = k -> x (base + idx y) = f y)
    (ps : List (List Bool)) (y : List Bool) (hC : LSpec n L l f Cf m (ps, y))
    (hP : W.map (fun ws => mapL (evV (rdV x (evalC x C1))) (ptF ws)) = ps ++ [y])
    (ho : (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (T : List (List Bool)) (hT : forall z, List.Mem z T -> z.length = m * (l * L + 1) + m) (th : Nat) :
    rdW (evalC x ((chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2
          (qEf l L n m k base W) C1 T).1 ++
        rowsF (chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2
          (qEf l L n m k base W) C1 T).1.length (th + 1)
          (ansF (chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2
          (qEf l L n m k base W) C1 T).2) T.length))
      ((chain (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1 (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2
          (qEf l L n m k base W) C1 T).1.length + T.length * (th + 1) + th) =
    Nat.ble th (wcnt (Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y))) T) := by
  have hE : forall z, rbL C1.length (qEf l L n m k base W z) := fun z =>
    Found.Pnp2700.rb_hInF _ _ _ _ _ _ _ _ _ (Found.Pnp2699.rb_QW C1.length k base W hWK)
  rw [thr_core x _ _ (qEf l L n m k base W) C1 hE ho T th]
  apply congrArg (Nat.ble th)
  rw [<- wcnt_circL n L l m f Cf (ps, y) hC T hT]
  apply wcnt_congr
  intro z _
  show rdW (evalC (asg (mapL (evV (rdV x (evalC x C1))) (hInF l L n m (QF (W.map (prF k base)))
      (false :: Found.Pnp2654.zs (l * L)) (List.take (m * (l * L + 1)) z) (List.drop (m * (l * L + 1)) z))))
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1) (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 = _
  rw [Found.Pnp2700.ev_hInF, Found.Pnp2699.ev_QW (rdV x (evalC x C1)) f k base hx W hWk, hP]
  rfl

/-- **The bounded circuit choice gives the local spec.** -/
theorem lspec_of_B (e : Found.Pnp3.PE) (n L l M Qb : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hC : Found.Pnp2682.CSpecB e n L l f M Qb Cf) (m : Nat) (hm : m < M) (q : Prod (List (List Bool)) (List Bool))
    (hq : (Found.Pnp2679.Qof f q).length < Qb) : LSpec n L l f Cf m q :=
  fun s t hs ht => (hC m (Found.Pnp2679.Qof f q).length hm hq).2 q s t rfl hs ht

end Found.Pnp2727

#print axioms Found.Pnp2727.wcnt_circL
#print axioms Found.Pnp2727.thr_gadL
#print axioms Found.Pnp2727.lspec_of_B

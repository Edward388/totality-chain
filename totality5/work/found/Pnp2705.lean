/-
  T330 piece 2705. found/Pnp2705 -- H67 path (i), piece K6f-9: the counter's decision as a wire.
  The chain of query gadgets (Pnp2703), one per seed z of T, asks the counter circuit Cf of Pnp2679.CSpec the
  input hIn with the question of the points on the wires and the seed split into s, t. ansF reads its answer wires;
  the counter rows of Pnp2702 over them count the answers that are on (cnt_list: the count of a Bool list).
  The answers are the wcntC summands (ans_eq), so by Pnp2679.wcnt_circ the wire K + |T| (theta + 1) + theta of
  the whole circuit says that at least theta seeds z of T make hitZ true at the points on the wires (thr_gad).
    * ansF, rb_ansF, gates_ansF, ev_ansF, wcntB, cnt_shift, cnt_list, wcntB_map, wcnt_congr, cntA_congr, qEf,
      thr_core, thr_gad.
  CIC dependence: none.
-/
import found.Pnp2703
namespace Found.Pnp2705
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

/-- Answer i: the wire at position i of the list (constant false past the end). -/
def ansF : List Nat -> Nat -> V
  | [], _ => FmV.cst false
  | p :: _, 0 => FmV.var (.inr p)
  | _ :: ps, i + 1 => ansF ps i

theorem rb_ansF (K : Nat) : forall ps : List Nat, (forall p, List.Mem p ps -> p < K) -> forall i, RB K (ansF ps i)
  | [], _, _ => True.intro
  | p :: _, h, 0 => h p (.head _)
  | _ :: ps, h, i + 1 => rb_ansF K ps (fun p' hp' => h p' (.tail _ hp')) i

theorem gates_ansF : forall (ps : List Nat) (i : Nat), gatesV (ansF ps i) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ps, i + 1 => gates_ansF ps i

theorem ev_ansF (x : Nat -> Bool) (vs : List Bool) : forall (ps : List Nat) (i : Nat),
    evV (rdV x vs) (ansF ps i) = rdW (mapL (rdW vs) ps) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ps, i + 1 => ev_ansF x vs ps i

/-- The number of true entries. -/
def wcntB : List Bool -> Nat
  | [] => 0
  | b :: l => cond b 1 0 + wcntB l

theorem cnt_shift (a : Nat -> Bool) : forall n, cntA a (n + 1) = cond (a 0) 1 0 + cntA (fun i => a (i + 1)) n
  | 0 => by
    show 0 + cond (a 0) 1 0 = cond (a 0) 1 0 + 0
    rw [Nat.zero_add, Nat.add_zero]
  | n + 1 => by
    show cntA a (n + 1) + cond (a (n + 1)) 1 0 = cond (a 0) 1 0 + (cntA (fun i => a (i + 1)) n + cond (a (n + 1)) 1 0)
    rw [cnt_shift a n, Nat.add_assoc]

theorem cnt_list : forall l : List Bool, cntA (rdW l) l.length = wcntB l
  | [] => rfl
  | b :: l => by
    rw [show (b :: l).length = l.length + 1 from rfl, cnt_shift]
    show cond b 1 0 + cntA (rdW l) l.length = cond b 1 0 + wcntB l
    rw [cnt_list l]

theorem wcntB_map {A : Type} (f : A -> Bool) : forall T : List A, wcntB (mapL f T) = wcnt f T
  | [] => rfl
  | z :: T => congrArg (cond (f z) 1 0 + ·) (wcntB_map f T)

theorem wcnt_congr {A : Type} (f g : A -> Bool) : forall T : List A, (forall z, List.Mem z T -> f z = g z) -> wcnt f T = wcnt g T
  | [], _ => rfl
  | z :: T, h => by
    show cond (f z) 1 0 + wcnt f T = cond (g z) 1 0 + wcnt g T
    rw [h z (.head _), wcnt_congr f g T (fun z' hz' => h z' (.tail _ hz'))]

theorem len_mapL' {A B : Type} (f : A -> B) : forall l : List A, (mapL f l).length = l.length := Found.Pnp2694.len_mapL f

/-- The question formulas of seed z. -/
def qEf (l L n m k base : Nat) (W : List (List Nat)) (z : List Bool) : List V :=
  hInF l L n m (QF (W.map (prF k base))) (false :: Found.Pnp2654.zs (l * L)) (List.take (m * (l * L + 1)) z)
    (List.drop (m * (l * L + 1)) z)

theorem cntA_congr (a b : Nat -> Bool) (h : forall i, a i = b i) : forall n, cntA a n = cntA b n
  | 0 => rfl
  | n + 1 => by
    show cntA a n + cond (a n) 1 0 = cntA b n + cond (b n) 1 0
    rw [cntA_congr a b h n, h n]

/-- **The counter over a chain counts the seeds whose answer is on.** -/
theorem thr_core (x : Nat -> Bool) (Ch : Circ) (o : Nat) (Ef : List Bool -> List V) (C1 : Circ)
    (hE : forall z, rbL C1.length (Ef z)) (ho : o < Ch.length) (T : List (List Bool)) (th : Nat) :
    rdW (evalC x ((chain Ch o Ef C1 T).1 ++ rowsF (chain Ch o Ef C1 T).1.length (th + 1) (ansF (chain Ch o Ef C1 T).2) T.length))
      ((chain Ch o Ef C1 T).1.length + T.length * (th + 1) + th) =
    Nat.ble th (wcnt (fun z => rdW (evalC (asg (mapL (evV (rdV x (evalC x C1))) (Ef z))) Ch) o) T) := by
  have hval := Found.Pnp2703.chain_val x Ch o Ef C1 hE ho T C1 ⟨[], (Found.Owf125.app_nil' _).symm⟩
  have hlt := Found.Pnp2703.chain_lt Ch o Ef ho T C1
  have hlen := Found.Pnp2703.len_chain Ch o Ef T C1
  generalize hR : chain Ch o Ef C1 T = R at hval hlt hlen
  rw [Found.Pnp679.evalC_app]
  rw [Found.Pnp2702.count_val x (evalC x R.1) R.1.length (th + 1) (ansF R.2) (Found.Pnp2697.len_evalC x R.1)
    (rb_ansF R.1.length R.2 hlt) T.length th (Nat.lt_succ_self th)]
  apply congrArg (Nat.ble th)
  rw [cntA_congr _ _ (ev_ansF x (evalC x R.1) R.2) T.length, hval]
  have hl : T.length = (mapL (fun z => rdW (evalC (asg (mapL (evV (rdV x (evalC x C1))) (Ef z))) Ch) o) T).length :=
    (len_mapL' _ T).symm
  rw [hl, cnt_list, wcntB_map]

/-- **The counter's decision as a wire.** -/
theorem thr_gad (n L l m : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hC : Found.Pnp2679.CSpec n L l f Cf) (x : Nat -> Bool) (C1 : Circ) (k base : Nat) (W : List (List Nat))
    (hWk : forall ws, List.Mem ws W -> ws.length = k)
    (hWK : forall ws, List.Mem ws W -> forall w, List.Mem w ws -> w < C1.length)
    (hx : forall y : List Bool, y.length = k -> x (base + idx y) = f y)
    (ps : List (List Bool)) (y : List Bool)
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
  rw [<- Found.Pnp2679.wcnt_circ n L l m f Cf hC (ps, y) T hT]
  apply wcnt_congr
  intro z _
  show rdW (evalC (asg (mapL (evV (rdV x (evalC x C1))) (hInF l L n m (QF (W.map (prF k base)))
      (false :: Found.Pnp2654.zs (l * L)) (List.take (m * (l * L + 1)) z) (List.drop (m * (l * L + 1)) z))))
      (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1) (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 = _
  rw [Found.Pnp2700.ev_hInF, Found.Pnp2699.ev_QW (rdV x (evalC x C1)) f k base hx W hWk, hP]
  rfl

end Found.Pnp2705

#print axioms Found.Pnp2705.rb_ansF
#print axioms Found.Pnp2705.gates_ansF
#print axioms Found.Pnp2705.ev_ansF
#print axioms Found.Pnp2705.cnt_shift
#print axioms Found.Pnp2705.cnt_list
#print axioms Found.Pnp2705.wcntB_map
#print axioms Found.Pnp2705.wcnt_congr
#print axioms Found.Pnp2705.len_mapL'
#print axioms Found.Pnp2705.cntA_congr
#print axioms Found.Pnp2705.thr_core
#print axioms Found.Pnp2705.thr_gad

/-
  T330 piece 2765. found/Pnp2765 -- H67 path (i), piece K6f-21d7: the whole search as a circuit.
  srC repeats the search step of Pnp2764 m times, collecting the bit wires. Starting from a circuit C1 whose wires ws
  hold a prefix u, with the context formulas EQ evaluating to Qv and |ws| + m = L, the bit wires of srC hold exactly
  the greedy search srch P m u of Pnp2759 for the oracle P u = PrefL (pIn n L Qv u (L - |u|)) (srC_val), provided
  the plugged circuit Ch is right on all inputs of length pLen n L |EQ|. With Qv = Qps f ps this oracle is Pq of
  Pnp2762, so srC from the empty prefix computes the fill witness of pref_V0.
    * ext_app, ext_step, le_qGad, mapL_cm, len_rdF, rb_rdF, sub_add_l, cond_not, rb_pInF, rdB, rdB_app, srC, srC_val.
  CIC dependence: none.
-/
import found.Pnp2764
namespace Found.Pnp2765
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB encF trF)
open Found.Pnp2697 (qGad fW)
open Found.Pnp2700 (rbL)
open Found.Pnp2761 (PrefL pIn)
open Found.Pnp2764 (rdF pInF stepC)

theorem ext_app (x : Nat -> Bool) (A B : Circ) : Exists fun t : List Bool => evalC x (A ++ B) = evalC x A ++ t := by
  rw [Found.Pnp679.evalC_app]
  exact Found.Pnp2764.acc_pre x (evalC x A) B

theorem ext_step (x : Nat -> Bool) (n L m : Nat) (EQ : List V) (ws : List Nat) (C1 Ch : Circ) (o : Nat) :
    Exists fun t : List Bool => evalC x (stepC n L m EQ ws C1 Ch o) = evalC x C1 ++ t := by
  unfold stepC qGad
  obtain ⟨t1, h1⟩ := ext_app x C1 (pInF n L EQ (rdF ws ++ [FmV.cst false]) m ++ [fW])
  obtain ⟨t2, h2⟩ := ext_app x (C1 ++ (pInF n L EQ (rdF ws ++ [FmV.cst false]) m ++ [fW]))
    (Ch.map (Found.Pnp2693.plugF (Found.Pnp2697.rhoQ C1.length (pInF n L EQ (rdF ws ++ [FmV.cst false]) m).length)
      (C1 ++ (pInF n L EQ (rdF ws ++ [FmV.cst false]) m ++ [fW])).length))
  obtain ⟨t3, h3⟩ := ext_app x ((C1 ++ (pInF n L EQ (rdF ws ++ [FmV.cst false]) m ++ [fW])) ++
    Ch.map (Found.Pnp2693.plugF (Found.Pnp2697.rhoQ C1.length (pInF n L EQ (rdF ws ++ [FmV.cst false]) m).length)
      (C1 ++ (pInF n L EQ (rdF ws ++ [FmV.cst false]) m ++ [fW])).length))
    [FmV.neg (FmV.var (.inr (C1.length + ((pInF n L EQ (rdF ws ++ [FmV.cst false]) m).length + 1) + o)))]
  refine ⟨t1 ++ (t2 ++ t3), ?_⟩
  rw [h3, h2, h1, Found.Owf140.app_assoc', Found.Owf140.app_assoc']

theorem le_qGad (C1 : Circ) (E : List V) (Ch : Circ) : C1.length ≤ (qGad C1 E Ch).length := by
  unfold qGad
  rw [Found.Pnp2621.len_app', Found.Pnp2621.len_app']
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem mapL_cm {A B : Type} (g h : A -> B) : forall l : List A, (forall a, List.Mem a l -> g a = h a) -> mapL g l = mapL h l
  | [], _ => rfl
  | a :: l, hl => by
    show g a :: mapL g l = h a :: mapL h l
    rw [hl a (.head _), mapL_cm g h l (fun b hb => hl b (.tail _ hb))]

theorem len_rdF : forall ws : List Nat, (rdF ws).length = ws.length
  | [] => rfl
  | _ :: ws => congrArg (· + 1) (len_rdF ws)

theorem rb_rdF (K : Nat) : forall ws : List Nat, (forall w, List.Mem w ws -> w < K) -> rbL K (rdF ws)
  | [], _ => fun _ h => nomatch h
  | w :: ws, hw => fun f hf => by
    cases hf with
    | head => exact hw w (.head _)
    | tail _ h => exact rb_rdF K ws (fun v hv => hw v (.tail _ hv)) f h

theorem sub_add_l : forall a m : Nat, (a + m) - a = m
  | 0, m => Nat.zero_add m
  | a + 1, m => by rw [Nat.succ_add, Found.Pnp2762.ss (a + m) a, sub_add_l a m]

theorem cond_not (b : Bool) : cond b false true = !b := by cases b <;> rfl

theorem rb_pInF (K n L m : Nat) (EQ : List V) (ws : List Nat) (hEQ : rbL K EQ) (hw : forall w, List.Mem w ws -> w < K) :
    rbL K (pInF n L EQ (rdF ws ++ [FmV.cst false]) m) := by
  unfold pInF
  apply Found.Pnp2700.rb_encF _ _ _ (Found.Pnp2700.rb_trF K m)
  apply Found.Pnp2700.rb_encF
  · exact Found.Pnp2700.rb_encF _ _ _ (Found.Pnp2700.rb_trF K (n + 1)) (Found.Pnp2700.rb_encF _ _ _ (Found.Pnp2700.rb_trF K L) hEQ)
  · apply Found.Pnp2700.rb_encF _ _ _ (Found.Pnp2700.rb_app2 K _ _ (rb_rdF K ws hw) (fun f hf => by
      cases hf with
      | head => exact True.intro
      | tail _ h => exact nomatch h))
    exact fun _ h => nomatch h

/-- The values of the wires ws. -/
def rdB (vals : List Bool) (ws : List Nat) : List Bool := mapL (fun w => rdW vals w) ws

theorem rdB_app (vals : List Bool) (ws ws' : List Nat) : rdB vals (ws ++ ws') = rdB vals ws ++ rdB vals ws' :=
  Found.Pnp2694.mapL_app _ ws ws'

/-- The search circuit: m steps from the prefix wires ws on top of C1. -/
def srC (n L : Nat) (EQ : List V) (Ch : Circ) (o : Nat) : Nat -> List Nat -> Circ -> Prod Circ (List Nat)
  | 0, ws, C1 => (C1, ws)
  | m + 1, ws, C1 => srC n L EQ Ch o m (ws ++ [(qGad C1 (pInF n L EQ (rdF ws ++ [FmV.cst false]) m) Ch).length])
      (stepC n L m EQ ws C1 Ch o)

/-- **The search circuit computes the greedy search.** -/
theorem srC_val (x : Nat -> Bool) (n L : Nat) (EQ : List V) (Ch : Circ) (o : Nat)
    (hCh0 : forall y : List Bool, y.length = Found.Pnp2763.pLen n L EQ.length -> rdW (evalC (asg y) Ch) o = PrefL y)
    (Qv : List Bool) : forall (m : Nat) (ws : List Nat) (C1 : Circ),
    (forall w, List.Mem w ws -> w < C1.length) -> rbL C1.length EQ -> mapL (evV (rdV x (evalC x C1))) EQ = Qv ->
    ws.length + m = L ->
    rdB (evalC x (srC n L EQ Ch o m ws C1).1) (srC n L EQ Ch o m ws C1).2 =
      Found.Pnp2759.srch (fun u => PrefL (pIn n L Qv u (L - u.length))) m (rdB (evalC x C1) ws)
  | 0, ws, C1, _, _, _, _ => rfl
  | m + 1, ws, C1, hw, hEQ, hQ, hL => by
    have hL' : ws.length + 1 + m = L := by rw [Nat.add_assoc, Nat.add_comm 1 m]; exact hL
    have hE := rb_pInF C1.length n L m EQ ws hEQ hw
    have hlenE : (pInF n L EQ (rdF ws ++ [FmV.cst false]) m).length = Found.Pnp2763.pLen n L EQ.length :=
      Found.Pnp2764.len_pInF n L EQ _ m (by rw [Found.Pnp2621.len_app', len_rdF]; exact hL')
    have hCh : forall y : List Bool, y.length = (pInF n L EQ (rdF ws ++ [FmV.cst false]) m).length ->
        rdW (evalC (asg y) Ch) o = PrefL y := fun y hy => hCh0 y (hy.trans hlenE)
    have hb := Found.Pnp2764.step_bit x n L m EQ ws C1 Ch o hCh hE
    have hlenG := Found.Pnp2764.len_stepC n L m EQ ws C1 Ch o
    have hC1 := le_qGad C1 (pInF n L EQ (rdF ws ++ [FmV.cst false]) m) Ch
    obtain ⟨t, ht⟩ := ext_step x n L m EQ ws C1 Ch o
    have hpres : rdB (evalC x (stepC n L m EQ ws C1 Ch o)) ws = rdB (evalC x C1) ws :=
      mapL_cm _ _ ws (fun w hw' => Found.Pnp2764.step_pres x n L m EQ ws C1 Ch o w (hw w hw'))
    have hm : L - (rdB (evalC x C1) ws ++ [false]).length = m := by
      rw [Found.Pnp2621.len_app', rdB, Found.Pnp2694.len_mapL, <- hL']
      exact sub_add_l (ws.length + 1) m
    have hread : rdB (evalC x (stepC n L m EQ ws C1 Ch o)) (ws ++ [(qGad C1 (pInF n L EQ (rdF ws ++ [FmV.cst false]) m) Ch).length]) =
        rdB (evalC x C1) ws ++ [cond (PrefL (pIn n L Qv (rdB (evalC x C1) ws ++ [false]) (L - (rdB (evalC x C1) ws ++ [false]).length))) false true] := by
      rw [rdB_app]
      show rdB (evalC x (stepC n L m EQ ws C1 Ch o)) ws ++ [rdW (evalC x (stepC n L m EQ ws C1 Ch o)) _] = _
      rw [hpres, hb, hQ, hm, cond_not]
      rfl
    show rdB (evalC x (srC n L EQ Ch o m _ (stepC n L m EQ ws C1 Ch o)).1) (srC n L EQ Ch o m _ (stepC n L m EQ ws C1 Ch o)).2 = _
    rw [srC_val x n L EQ Ch o hCh0 Qv m _ (stepC n L m EQ ws C1 Ch o)
      (fun w hw' => by
        cases Found.Pnp2691.mem_app_inv w ws _ hw' with
        | inl h => rw [hlenG]; exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (hw w h)) hC1)
        | inr h =>
          cases h with
          | head => rw [hlenG]; exact Nat.lt_succ_self _
          | tail _ h' => exact nomatch h')
      (fun f hf => Found.Pnp2696.rb_ext C1.length _ (by rw [hlenG]; exact Nat.le_trans hC1 (Nat.le_succ _)) f (hEQ f hf))
      (by
        rw [<- hQ, ht]
        exact mapL_cm _ _ EQ (fun f hf => Found.Pnp2696.ev_ext x (evalC x C1) t f
          (by rw [Found.Pnp2697.len_evalC]; exact hEQ f hf)))
      (by rw [Found.Pnp2621.len_app']; exact hL'),
      hread]
    rfl

end Found.Pnp2765

#print axioms Found.Pnp2765.ext_app
#print axioms Found.Pnp2765.ext_step
#print axioms Found.Pnp2765.le_qGad
#print axioms Found.Pnp2765.mapL_cm
#print axioms Found.Pnp2765.len_rdF
#print axioms Found.Pnp2765.rb_rdF
#print axioms Found.Pnp2765.sub_add_l
#print axioms Found.Pnp2765.cond_not
#print axioms Found.Pnp2765.rb_pInF
#print axioms Found.Pnp2765.rdB_app
#print axioms Found.Pnp2765.srC_val

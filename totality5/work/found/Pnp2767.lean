/-
  T330 piece 2767. found/Pnp2767 -- H67 path (i), piece K6f-21e1: testing one point of the fill step as a circuit.
  The fill point is the first point y of pts where the found circuit V0 = toV L w disagrees with f. Evaluating a coded
  circuit is the language evB of Pnp2629 (evB (enc y w) = votes y (toV |w| w)); it is in P_RM, hence in NP_RM
  (np_evB), so under NP_RM in P/poly it has polynomial-size circuits. ptGad asks such a circuit Ch on enc y w, with y
  constant and w on the wires ws, and adds one wire for the disagreement with the formula fy (which reads f y). That
  wire carries xor (votes y (toV L w)) (value of fy) (ptGad_val), and the wires of C1 keep their values.
    * np_evB, Z_cstF, rb_cstF', xorF, ev_xorF, ptE, ev_ptE, rb_ptE, ptGad, ptGad_val, ptGad_pres, len_ptGad.
  CIC dependence: none.
-/
import found.Pnp2766
namespace Found.Pnp2767
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB encF Z)
open Found.Pnp2697 (qGad)
open Found.Pnp2700 (rbL cstF)
open Found.Pnp2600 (votes)
open Found.Pnp2665 (toV)
open Found.Pnp2764 (rdF)
open Found.Pnp2765 (rdB)

/-- **Circuit evaluation is in NP_RM.** -/
theorem np_evB : Found.Owf4.InNPrm Found.Pnp2629.evB :=
  Found.Pnp262.p_sub_np _ (Found.Pnp1062.inP_bf _ Found.Pnp2629.cf_evB)

theorem Z_cstF : forall b : List Bool, Z (cstF b)
  | [] => fun _ h => nomatch h
  | _ :: b => fun f hf => by
    cases hf with
    | head => rfl
    | tail _ h => exact Z_cstF b f h

theorem rb_cstF' (K : Nat) (b : List Bool) : rbL K (cstF b) := Found.Pnp2700.rb_cstF K b

/-- Exclusive or. -/
def xorF (a b : V) : V := FmV.or (FmV.and a (FmV.neg b)) (FmV.and (FmV.neg a) b)

theorem ev_xorF (e : Sum Nat Nat -> Bool) (a b : V) : evV e (xorF a b) = xor (evV e a) (evV e b) := by
  show ((evV e a && !(evV e b)) || (!(evV e a) && evV e b)) = _
  cases evV e a <;> cases evV e b <;> rfl

/-- The evaluator's question enc y w with w on the wires ws. -/
def ptE (y : List Bool) (ws : List Nat) : List V := encF (cstF y) (rdF ws)

theorem ev_ptE (e : Sum Nat Nat -> Bool) (y : List Bool) (ws : List Nat) :
    mapL (evV e) (ptE y ws) = enc y (mapL (fun w => e (.inr w)) ws) := by
  unfold ptE
  rw [Found.Pnp2696.mapL_encF, Found.Pnp2700.mapL_cstF, Found.Pnp2764.mapL_rdF]

theorem rb_ptE (K : Nat) (y : List Bool) (ws : List Nat) (hw : forall w, List.Mem w ws -> w < K) : rbL K (ptE y ws) :=
  Found.Pnp2700.rb_encF K _ _ (rb_cstF' K y) (Found.Pnp2765.rb_rdF K ws hw)

/-- One point test: ask the evaluator, then compare with fy. -/
def ptGad (C1 : Circ) (y : List Bool) (ws : List Nat) (Ch : Circ) (o : Nat) (fy : V) : Circ :=
  qGad C1 (ptE y ws) Ch ++ [xorF (FmV.var (.inr (C1.length + ((ptE y ws).length + 1) + o))) fy]

theorem len_ptGad (C1 : Circ) (y : List Bool) (ws : List Nat) (Ch : Circ) (o : Nat) (fy : V) :
    (ptGad C1 y ws Ch o fy).length = (qGad C1 (ptE y ws) Ch).length + 1 :=
  Found.Pnp2621.len_app' _ _

/-- **The disagreement wire of a point test.** -/
theorem ptGad_val (x : Nat -> Bool) (C1 : Circ) (y : List Bool) (ws : List Nat) (Ch : Circ) (o : Nat) (fy : V)
    (hCh : forall z : List Bool, z.length = (ptE y ws).length -> rdW (evalC (asg z) Ch) o = Found.Pnp2629.evB z)
    (hw : forall w, List.Mem w ws -> w < C1.length) (hfy : RB C1.length fy) :
    rdW (evalC x (ptGad C1 y ws Ch o fy)) (qGad C1 (ptE y ws) Ch).length =
      xor (votes y (toV ws.length (rdB (evalC x C1) ws))) (evV (rdV x (evalC x C1)) fy) := by
  unfold ptGad
  rw [Found.Pnp679.evalC_app]
  show rdW (evalC x _ ++ [evV (rdV x (evalC x _)) _]) _ = _
  rw [<- Found.Pnp2697.len_evalC x (qGad C1 (ptE y ws) Ch), Found.Pnp2596.rdW_app_len, ev_xorF]
  show xor (rdW (evalC x (qGad C1 (ptE y ws) Ch)) _) _ = _
  rw [Found.Pnp2697.qGad_val Found.Pnp2629.evB Ch o x C1 _ hCh (rb_ptE C1.length y ws hw), ev_ptE]
  have hl : (mapL (fun w => rdV x (evalC x C1) (.inr w)) ws).length = ws.length := Found.Pnp2694.len_mapL _ ws
  have hv : Found.Pnp2629.evB (enc y (mapL (fun w => rdV x (evalC x C1) (.inr w)) ws)) =
      votes y (toV ws.length (rdB (evalC x C1) ws)) := by
    rw [<- hl]
    exact Found.Pnp2629.evB_val y _
  rw [hv]
  have hq : Exists fun t : List Bool => evalC x (qGad C1 (ptE y ws) Ch) = evalC x C1 ++ t := by
    unfold qGad
    obtain ⟨t1, h1⟩ := Found.Pnp2765.ext_app x C1 (ptE y ws ++ [Found.Pnp2697.fW])
    obtain ⟨t2, h2⟩ := Found.Pnp2765.ext_app x (C1 ++ (ptE y ws ++ [Found.Pnp2697.fW]))
      (Ch.map (Found.Pnp2693.plugF (Found.Pnp2697.rhoQ C1.length (ptE y ws).length) (C1 ++ (ptE y ws ++ [Found.Pnp2697.fW])).length))
    exact ⟨t1 ++ t2, by rw [h2, h1, Found.Owf140.app_assoc']⟩
  obtain ⟨t, ht⟩ := hq
  rw [ht, Found.Pnp2696.ev_ext x (evalC x C1) _ fy (by rw [Found.Pnp2697.len_evalC]; exact hfy)]

/-- **A point test keeps the earlier wires.** -/
theorem ptGad_pres (x : Nat -> Bool) (C1 : Circ) (y : List Bool) (ws : List Nat) (Ch : Circ) (o : Nat) (fy : V) (w : Nat)
    (hw : w < C1.length) : rdW (evalC x (ptGad C1 y ws Ch o fy)) w = rdW (evalC x C1) w := by
  unfold ptGad qGad
  have h1 : w < (C1 ++ (ptE y ws ++ [Found.Pnp2697.fW])).length := by
    rw [Found.Pnp2621.len_app']; exact Nat.lt_of_lt_of_le hw (Nat.le_add_right _ _)
  have h2 : w < ((C1 ++ (ptE y ws ++ [Found.Pnp2697.fW])) ++ Ch.map (Found.Pnp2693.plugF
      (Found.Pnp2697.rhoQ C1.length (ptE y ws).length) (C1 ++ (ptE y ws ++ [Found.Pnp2697.fW])).length)).length := by
    rw [Found.Pnp2621.len_app']; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  rw [Found.Pnp2764.pres_app x _ _ w h2, Found.Pnp2764.pres_app x _ _ w h1, Found.Pnp2764.pres_app x _ _ w hw]

end Found.Pnp2767

#print axioms Found.Pnp2767.np_evB
#print axioms Found.Pnp2767.Z_cstF
#print axioms Found.Pnp2767.rb_cstF'
#print axioms Found.Pnp2767.ev_xorF
#print axioms Found.Pnp2767.ev_ptE
#print axioms Found.Pnp2767.rb_ptE
#print axioms Found.Pnp2767.len_ptGad
#print axioms Found.Pnp2767.ptGad_val
#print axioms Found.Pnp2767.ptGad_pres

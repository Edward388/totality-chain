/-
  T330 piece 2764. found/Pnp2764 -- H67 path (i), piece K6f-21d6: one step of the search as a circuit.
  The search of Pnp2759 asks the oracle on u ++ [false] and appends the negated answer. As a circuit: the prefix bits
  sit on wires ws of an earlier circuit C1, the context Q is given by formulas EQ, and pInF builds the honest PrefL
  input pIn n L Q (u ++ [false]) m as formulas (ev_pInF). The query gadget of Pnp2697 plugs the PrefL circuit Ch,
  and one more gate negates its answer (stepC). The new bit wire carries !(PrefL (pIn n L Q (u ++ [false]) m))
  (step_bit), and every wire of C1 keeps its value (step_pres, from pres_app).
    * acc_pre, pres_app, rdF, mapL_rdF, pInF, ev_pInF, len_pInF, stepC, step_bit, step_pres, len_stepC.
  CIC dependence: none.
-/
import found.Pnp2763
import found.Pnp2700
namespace Found.Pnp2764
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB encF trF)
open Found.Pnp2697 (qGad fW)
open Found.Pnp2761 (PrefL pIn)

theorem acc_pre (x : Nat -> Bool) : forall (vs : List Bool) (B : Circ), Exists fun t : List Bool => accC x vs B = vs ++ t
  | vs, [] => ⟨[], (Found.Pnp2759.app_nil vs).symm⟩
  | vs, g :: B => by
    obtain ⟨t, ht⟩ := acc_pre x (vs ++ [evV (rdV x vs) g]) B
    refine ⟨[evV (rdV x vs) g] ++ t, ?_⟩
    show accC x (vs ++ [evV (rdV x vs) g]) B = _
    rw [ht, Found.Owf140.app_assoc']

/-- **Appending gates keeps the earlier wires.** -/
theorem pres_app (x : Nat -> Bool) (A B : Circ) (w : Nat) (hw : w < A.length) :
    rdW (evalC x (A ++ B)) w = rdW (evalC x A) w := by
  rw [Found.Pnp679.evalC_app]
  obtain ⟨t, ht⟩ := acc_pre x (evalC x A) B
  rw [ht]
  exact Found.Pnp679.nthW_app _ _ w (by rw [Found.Pnp2697.len_evalC]; exact hw)

/-- Read formulas for the wires ws. -/
def rdF : List Nat -> List V
  | [] => []
  | w :: ws => FmV.var (.inr w) :: rdF ws

theorem mapL_rdF (a : Sum Nat Nat -> Bool) : forall ws : List Nat, mapL (evV a) (rdF ws) = mapL (fun w => a (.inr w)) ws
  | [] => rfl
  | w :: ws => congrArg (a (.inr w) :: ·) (mapL_rdF a ws)

/-- The honest PrefL input as formulas. -/
def pInF (n L : Nat) (EQ U : List V) (k : Nat) : List V :=
  encF (trF k) (encF (encF (trF (n + 1)) (encF (trF L) EQ)) (encF U []))

theorem ev_pInF (a : Sum Nat Nat -> Bool) (n L : Nat) (EQ U : List V) (k : Nat) :
    mapL (evV a) (pInF n L EQ U k) = pIn n L (mapL (evV a) EQ) (mapL (evV a) U) k := by
  unfold pInF pIn
  rw [Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_encF,
    Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_trF, Found.Pnp2696.mapL_trF, Found.Pnp2696.mapL_trF]
  rfl

theorem len_pInF (n L : Nat) (EQ U : List V) (k : Nat) (hk : U.length + k = L) :
    (pInF n L EQ U k).length = Found.Pnp2763.pLen n L EQ.length := by
  have e := Found.Pnp2694.len_mapL (evV (fun _ => false)) (pInF n L EQ U k)
  rw [ev_pInF] at e
  rw [<- e, Found.Pnp2763.len_pIn_eq n L _ _ k (by rw [Found.Pnp2694.len_mapL]; exact hk), Found.Pnp2694.len_mapL]

/-- One search step: query PrefL on the prefix wires ws followed by false, then negate the answer. -/
def stepC (n L m : Nat) (EQ : List V) (ws : List Nat) (C1 Ch : Circ) (o : Nat) : Circ :=
  qGad C1 (pInF n L EQ (rdF ws ++ [FmV.cst false]) m) Ch ++
    [FmV.neg (FmV.var (.inr (C1.length + ((pInF n L EQ (rdF ws ++ [FmV.cst false]) m).length + 1) + o)))]

theorem len_stepC (n L m : Nat) (EQ : List V) (ws : List Nat) (C1 Ch : Circ) (o : Nat) :
    (stepC n L m EQ ws C1 Ch o).length = (qGad C1 (pInF n L EQ (rdF ws ++ [FmV.cst false]) m) Ch).length + 1 :=
  Found.Pnp2621.len_app' _ _

/-- **The new bit wire of a search step.** -/
theorem step_bit (x : Nat -> Bool) (n L m : Nat) (EQ : List V) (ws : List Nat) (C1 Ch : Circ) (o : Nat)
    (hCh : forall y : List Bool, y.length = (pInF n L EQ (rdF ws ++ [FmV.cst false]) m).length -> rdW (evalC (asg y) Ch) o = PrefL y)
    (hE : forall f, List.Mem f (pInF n L EQ (rdF ws ++ [FmV.cst false]) m) -> RB C1.length f) :
    rdW (evalC x (stepC n L m EQ ws C1 Ch o)) (qGad C1 (pInF n L EQ (rdF ws ++ [FmV.cst false]) m) Ch).length =
      !(PrefL (pIn n L (mapL (evV (rdV x (evalC x C1))) EQ)
          (mapL (fun w => rdV x (evalC x C1) (.inr w)) ws ++ [false]) m)) := by
  unfold stepC
  rw [Found.Pnp679.evalC_app]
  show rdW (evalC x _ ++ [evV (rdV x (evalC x _)) _]) _ = _
  rw [<- Found.Pnp2697.len_evalC x (qGad C1 (pInF n L EQ (rdF ws ++ [FmV.cst false]) m) Ch), Found.Pnp2596.rdW_app_len]
  show (!(rdW (evalC x _) _)) = _
  rw [Found.Pnp2697.qGad_val PrefL Ch o x C1 _ hCh hE, ev_pInF, Found.Pnp2694.mapL_app, mapL_rdF]
  rfl

/-- **A search step keeps the earlier wires.** -/
theorem step_pres (x : Nat -> Bool) (n L m : Nat) (EQ : List V) (ws : List Nat) (C1 Ch : Circ) (o w : Nat) (hw : w < C1.length) :
    rdW (evalC x (stepC n L m EQ ws C1 Ch o)) w = rdW (evalC x C1) w := by
  unfold stepC qGad
  have h1 : w < (C1 ++ (pInF n L EQ (rdF ws ++ [FmV.cst false]) m ++ [fW])).length := by
    rw [Found.Pnp2621.len_app']; exact Nat.lt_of_lt_of_le hw (Nat.le_add_right _ _)
  have h2 : w < ((C1 ++ (pInF n L EQ (rdF ws ++ [FmV.cst false]) m ++ [fW])) ++ Ch.map (Found.Pnp2693.plugF
      (Found.Pnp2697.rhoQ C1.length (pInF n L EQ (rdF ws ++ [FmV.cst false]) m).length)
      (C1 ++ (pInF n L EQ (rdF ws ++ [FmV.cst false]) m ++ [fW])).length)).length := by
    rw [Found.Pnp2621.len_app']; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  rw [pres_app x _ _ w h2, pres_app x _ _ w h1, pres_app x _ _ w hw]

end Found.Pnp2764

#print axioms Found.Pnp2764.acc_pre
#print axioms Found.Pnp2764.pres_app
#print axioms Found.Pnp2764.mapL_rdF
#print axioms Found.Pnp2764.ev_pInF
#print axioms Found.Pnp2764.len_pInF
#print axioms Found.Pnp2764.len_stepC
#print axioms Found.Pnp2764.step_bit
#print axioms Found.Pnp2764.step_pres

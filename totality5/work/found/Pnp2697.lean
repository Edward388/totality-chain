/-
  T330 piece 2697. found/Pnp2697 -- H67 path (i), piece K6f-4: the query gadget.
  A circuit C1 has the values it needs on its wires; a list E of formulas over those wires spells a question
  (Pnp2696: QF of point and value formulas). The gadget qGad C1 E Ch appends E, one constant-false wire, and a circuit
  Ch for a language L plugged so that its input i reads question bit i (and the false wire past the end). If Ch
  decides L on length-|E| inputs, the wire |C1| + |E| + 1 + o of the gadget carries L of the evaluated question
  (qGad_val), and the gadget costs sizeC C1 + sizeC E + 1 + sizeC Ch (qGad_size; sizeC E = |E| for gate-free E).
    * fW, rb_app, asg_rdW, asg_ge, rhoQ, rho_lt, len_evalC, eval_pre, rho_val, qGad, qGad_val, size_Z, qGad_size.
  CIC dependence: none.
-/
import found.Pnp2696
import found.Pnp2317
import found.Pnp754
import found.Pnp2596
namespace Found.Pnp2697
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2693 (plugF)
open Found.Pnp2696 (V RB Z)

/-- The constant-false wire. -/
def fW : V := FmV.cst false

theorem rb_app (k : Nat) : forall E : List V, (forall f, List.Mem f E -> RB k f) -> forall f, List.Mem f (E ++ [fW]) -> RB k f
  | [], _, f, h => by
    cases h with
    | head => exact True.intro
    | tail _ h' => exact nomatch h'
  | g :: E, hE, f, h => by
    cases h with
    | head => exact hE g (.head _)
    | tail _ h' => exact rb_app k E (fun f' hf' => hE f' (.tail _ hf')) f h'

theorem asg_rdW : forall (q : List Bool) (i : Nat), asg q i = rdW q i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: q, i + 1 => asg_rdW q i

theorem asg_ge : forall (q : List Bool) (i : Nat), q.length ≤ i -> asg q i = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: q, i + 1, h => asg_ge q i (Nat.le_of_succ_le_succ h)

/-- Input i of the plugged circuit reads question wire k + i, or the false wire k + m past the end. -/
def rhoQ (k m : Nat) (i : Nat) : Sum Nat Nat := cond (Nat.blt i m) (.inr (k + i)) (.inr (k + m))

theorem rho_lt (k m : Nat) : forall i w, rhoQ k m i = .inr w -> w < k + (m + 1) := by
  intro i w h
  cases eb : Nat.blt i m with
  | true =>
    have h' : (Sum.inr (k + i) : Sum Nat Nat) = .inr w := by
      have := h; unfold rhoQ at this; rw [eb] at this; exact this
    cases h'
    exact Nat.add_lt_add_left (Nat.lt_succ_of_lt (Nat.le_of_ble_eq_true eb)) k
  | false =>
    have h' : (Sum.inr (k + m) : Sum Nat Nat) = .inr w := by
      have := h; unfold rhoQ at this; rw [eb] at this; exact this
    cases h'
    exact Nat.add_lt_add_left (Nat.lt_succ_self m) k

theorem len_evalC (x : Nat -> Bool) (C : Circ) : (evalC x C).length = C.length :=
  (Found.Pnp679.len_accC x [] C).trans (Nat.zero_add _)

/-- The gadget: C1, then the question wires, then a false wire, then the plugged circuit. -/
def qGad (C1 : Circ) (E : List V) (Ch : Circ) : Circ :=
  (C1 ++ (E ++ [fW])) ++ Ch.map (plugF (rhoQ C1.length E.length) (C1 ++ (E ++ [fW])).length)

theorem eval_pre (x : Nat -> Bool) (C1 : Circ) (E : List V) (hE : forall f, List.Mem f E -> RB C1.length f) :
    evalC x (C1 ++ (E ++ [fW])) = evalC x C1 ++ (mapL (evV (rdV x (evalC x C1))) E ++ [false]) := by
  rw [Found.Pnp679.evalC_app]
  have hE' : forall f, List.Mem f (E ++ [fW]) -> RB (evalC x C1).length f := by
    rw [len_evalC]
    exact rb_app C1.length E hE
  rw [Found.Pnp2696.acc_flat x (evalC x C1) (E ++ [fW]) hE', Found.Pnp2694.mapL_app]
  rfl

theorem rho_val (x : Nat -> Bool) (C1 : Circ) (E : List V) (hE : forall f, List.Mem f E -> RB C1.length f) (i : Nat) :
    rdV x (evalC x (C1 ++ (E ++ [fW]))) (rhoQ C1.length E.length i) =
      asg (mapL (evV (rdV x (evalC x C1))) E) i := by
  rw [eval_pre x C1 E hE]
  have hl : (evalC x C1).length = C1.length := len_evalC x C1
  have hm : (mapL (evV (rdV x (evalC x C1))) E).length = E.length := Found.Pnp2694.len_mapL _ E
  cases eb : Nat.blt i E.length with
  | true =>
    show rdV x _ (cond (Nat.blt i E.length) _ _) = _
    rw [eb]
    show rdW _ (C1.length + i) = _
    rw [<- hl, Found.Pnp2317.rdW_app_len, asg_rdW]
    exact Found.Pnp679.nthW_app _ _ i (by rw [hm]; exact Nat.le_of_ble_eq_true eb)
  | false =>
    show rdV x _ (cond (Nat.blt i E.length) _ _) = _
    rw [eb]
    show rdW _ (C1.length + E.length) = _
    rw [<- hl, Found.Pnp2317.rdW_app_len, <- hm, Found.Pnp2596.rdW_app_len]
    exact (asg_ge _ i (by
      rw [hm]
      cases Nat.lt_or_ge i E.length with
      | inl hlt =>
        have h1 : Nat.blt i E.length = true := Nat.ble_eq_true_of_le hlt
        rw [eb] at h1
        exact Bool.noConfusion h1
      | inr hge => exact hge)).symm

/-- **The gadget's answer wire carries L of the evaluated question.** -/
theorem qGad_val (L : List Bool -> Bool) (Ch : Circ) (o : Nat) (x : Nat -> Bool) (C1 : Circ) (E : List V)
    (hCh : forall y : List Bool, y.length = E.length -> rdW (evalC (asg y) Ch) o = L y)
    (hE : forall f, List.Mem f E -> RB C1.length f) :
    rdW (evalC x (qGad C1 E Ch)) (C1.length + (E.length + 1) + o) = L (mapL (evV (rdV x (evalC x C1))) E) := by
  unfold qGad
  have hrho : forall i w, rhoQ C1.length E.length i = .inr w -> w < (C1 ++ (E ++ [fW])).length := by
    intro i w h
    rw [Found.Pnp2621.len_app', Found.Pnp2621.len_app']
    exact rho_lt C1.length E.length i w h
  rw [Found.Pnp2693.eval_plug x _ Ch _ hrho]
  have hlen : (evalC x (C1 ++ (E ++ [fW]))).length = C1.length + (E.length + 1) := by
    rw [len_evalC, Found.Pnp2621.len_app', Found.Pnp2621.len_app']
    rfl
  rw [<- hlen, Found.Pnp2317.rdW_app_len]
  have hc : evalC (fun i => rdV x (evalC x (C1 ++ (E ++ [fW]))) (rhoQ C1.length E.length i)) Ch =
      evalC (asg (mapL (evV (rdV x (evalC x C1))) E)) Ch :=
    Found.Pnp754.accC_congr _ _ (rho_val x C1 E hE) [] Ch
  rw [hc]
  exact hCh _ (Found.Pnp2694.len_mapL _ E)

theorem size_Z : forall E : List V, Z E -> sizeC E = E.length
  | [], _ => rfl
  | f :: E, h => by
    show gatesV f + 1 + sizeC E = E.length + 1
    rw [h f (.head _), size_Z E (fun g hg => h g (.tail _ hg)), Nat.zero_add, Nat.add_comm]

/-- **The gadget's size.** -/
theorem qGad_size (C1 : Circ) (E : List V) (Ch : Circ) (hZ : Z E) :
    sizeC (qGad C1 E Ch) = sizeC C1 + (E.length + 1) + sizeC Ch := by
  unfold qGad
  rw [Found.Pnp2693.size_plug, Found.Pnp2693.size_app, Found.Pnp2693.size_app, size_Z E hZ]
  rfl

end Found.Pnp2697

#print axioms Found.Pnp2697.rb_app
#print axioms Found.Pnp2697.asg_rdW
#print axioms Found.Pnp2697.asg_ge
#print axioms Found.Pnp2697.rho_lt
#print axioms Found.Pnp2697.len_evalC
#print axioms Found.Pnp2697.eval_pre
#print axioms Found.Pnp2697.rho_val
#print axioms Found.Pnp2697.qGad_val
#print axioms Found.Pnp2697.size_Z
#print axioms Found.Pnp2697.qGad_size

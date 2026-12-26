/-
  T330 piece 2700. found/Pnp2700 -- H67 path (i), piece K6f-6: one hit query as a circuit.
  The counter's circuit Cf (Pnp2679.CSpec) is asked hIn l L n m Q D s t, where Q is the question of the current
  points and D, s, t are fixed strings. hInF builds that input as formulas: the question formulas of Pnp2699 and
  constant wires for D, s, t (cstF); it evaluates to hIn of the evaluated question (ev_hInF), reads only the point
  wires and the input (rb_hInF), and has the gates of the question only (gS_hInF). Put into the query gadget of
  Pnp2697 (qGad_eval: the answer wire reads the plugged circuit at the evaluated input), the answer wire of the hit
  gadget is on exactly when hitZ holds at the points on the wires (hit_gad), and the gadget costs
  sizeC C1 + |hInF| + 1 + sizeC Ch plus at most |W| 3 2^k gates (hit_size).
    * cstF, mapL_cstF, gS_cstF, rbL, rb_app2, rb_dblF, rb_encF, rb_trF, rb_cstF, hInF, ev_hInF, gS_hInF, rb_hInF,
      qGad_eval, hit_gad, hit_size.
  CIC dependence: none.
-/
import found.Pnp2699
import found.Pnp2679
namespace Found.Pnp2700
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV evalC sizeC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2694 (idx)
open Found.Pnp2696 (V RB dblF encF trF QF)
open Found.Pnp2697 (qGad fW)
open Found.Pnp2699 (ptF prF gS)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)

/-- Constant wires for a fixed string. -/
def cstF (b : List Bool) : List V := mapL (fun c => (FmV.cst c : V)) b

theorem mapL_cstF (a : Sum Nat Nat -> Bool) : forall b : List Bool, mapL (evV a) (cstF b) = b
  | [] => rfl
  | c :: b => congrArg (c :: ·) (mapL_cstF a b)

theorem gS_cstF : forall b : List Bool, gS (cstF b) = 0
  | [] => rfl
  | _ :: b => by
    show 0 + gS (cstF b) = 0
    rw [gS_cstF b]

/-- All formulas read wires below K only. -/
def rbL (K : Nat) (l : List V) : Prop := forall f, List.Mem f l -> RB K f

theorem rb_app2 (K : Nat) : forall l m : List V, rbL K l -> rbL K m -> rbL K (l ++ m)
  | [], _, _, hm => hm
  | g :: l, m, hl, hm => fun f h => by
    cases h with
    | head => exact hl g (.head _)
    | tail _ h' => exact rb_app2 K l m (fun f' hf' => hl f' (.tail _ hf')) hm f h'

theorem rb_dblF (K : Nat) : forall l : List V, rbL K l -> rbL K (dblF l)
  | [], _ => fun _ h => nomatch h
  | g :: l, hl => fun f h => by
    cases h with
    | head => exact True.intro
    | tail _ h' =>
      cases h' with
      | head => exact hl g (.head _)
      | tail _ h'' => exact rb_dblF K l (fun f' hf' => hl f' (.tail _ hf')) f h''

theorem rb_encF (K : Nat) (u v : List V) (hu : rbL K u) (hv : rbL K v) : rbL K (encF u v) :=
  rb_app2 K _ _ (rb_dblF K u hu) (fun f h => by
    cases h with
    | head => exact True.intro
    | tail _ h' =>
      cases h' with
      | head => exact True.intro
      | tail _ h'' => exact hv f h'')

theorem rb_trF (K : Nat) : forall n, rbL K (trF n)
  | 0 => fun _ h => nomatch h
  | n + 1 => fun f h => by
    cases h with
    | head => exact True.intro
    | tail _ h' => exact rb_trF K n f h'

theorem rb_cstF (K : Nat) : forall b : List Bool, rbL K (cstF b)
  | [] => fun _ h => nomatch h
  | _ :: b => fun f h => by
    cases h with
    | head => exact True.intro
    | tail _ h' => exact rb_cstF K b f h'

/-- The counter's input as formulas. -/
def hInF (l L n m : Nat) (E : List V) (D s t : List Bool) : List V :=
  encF (trF (l * L)) (encF (trF l) (encF (encF (trF (n + 1)) (encF (trF L) E))
    (encF (cstF D) (encF (trF m) (encF (cstF s) (encF (cstF t) []))))))

theorem ev_hInF (a : Sum Nat Nat -> Bool) (l L n m : Nat) (E : List V) (D s t : List Bool) :
    mapL (evV a) (hInF l L n m E D s t) = Found.Pnp2676.hIn l L n m (mapL (evV a) E) D s t := by
  unfold hInF
  rw [Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_encF,
    Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_encF,
    Found.Pnp2696.mapL_encF, Found.Pnp2696.mapL_trF, Found.Pnp2696.mapL_trF, Found.Pnp2696.mapL_trF,
    Found.Pnp2696.mapL_trF, Found.Pnp2696.mapL_trF, mapL_cstF, mapL_cstF, mapL_cstF]
  rfl

theorem gS_hInF (l L n m : Nat) (E : List V) (D s t : List Bool) : gS (hInF l L n m E D s t) = gS E := by
  unfold hInF
  rw [Found.Pnp2699.gS_encF, Found.Pnp2699.gS_encF, Found.Pnp2699.gS_encF, Found.Pnp2699.gS_encF,
    Found.Pnp2699.gS_encF, Found.Pnp2699.gS_encF, Found.Pnp2699.gS_encF, Found.Pnp2699.gS_encF,
    Found.Pnp2699.gS_encF, Found.Pnp2699.gS_trF, Found.Pnp2699.gS_trF, Found.Pnp2699.gS_trF,
    Found.Pnp2699.gS_trF, Found.Pnp2699.gS_trF, gS_cstF, gS_cstF, gS_cstF]
  have h0 : gS ([] : List V) = 0 := rfl
  rw [h0]
  generalize gS E = A
  lib_nat

theorem rb_hInF (K l L n m : Nat) (E : List V) (D s t : List Bool) (hE : rbL K E) : rbL K (hInF l L n m E D s t) :=
  rb_encF K _ _ (rb_trF K _) (rb_encF K _ _ (rb_trF K _) (rb_encF K _ _
    (rb_encF K _ _ (rb_trF K _) (rb_encF K _ _ (rb_trF K _) hE))
    (rb_encF K _ _ (rb_cstF K D) (rb_encF K _ _ (rb_trF K m) (rb_encF K _ _ (rb_cstF K s)
      (rb_encF K _ _ (rb_cstF K t) (fun _ h => nomatch h)))))))

/-- **The answer wire of the query gadget reads the plugged circuit at the evaluated question.** -/
theorem qGad_eval (Ch : Circ) (o : Nat) (x : Nat -> Bool) (C1 : Circ) (E : List V) (hE : rbL C1.length E) :
    rdW (evalC x (qGad C1 E Ch)) (C1.length + (E.length + 1) + o) =
      rdW (evalC (asg (mapL (evV (rdV x (evalC x C1))) E)) Ch) o := by
  unfold qGad
  have hrho : forall i w, Found.Pnp2697.rhoQ C1.length E.length i = .inr w -> w < (C1 ++ (E ++ [fW])).length := by
    intro i w h
    rw [Found.Pnp2621.len_app', Found.Pnp2621.len_app']
    exact Found.Pnp2697.rho_lt C1.length E.length i w h
  rw [Found.Pnp2693.eval_plug x _ Ch _ hrho]
  have hlen : (evalC x (C1 ++ (E ++ [fW]))).length = C1.length + (E.length + 1) := by
    rw [Found.Pnp2697.len_evalC, Found.Pnp2621.len_app', Found.Pnp2621.len_app']
    rfl
  rw [<- hlen, Found.Pnp2317.rdW_app_len]
  exact congrArg (fun r => rdW r o) (Found.Pnp754.accC_congr _ _ (Found.Pnp2697.rho_val x C1 E hE) [] Ch)

/-- **One hit query as a circuit.** -/
theorem hit_gad (n L l m : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hC : Found.Pnp2679.CSpec n L l f Cf) (x : Nat -> Bool) (C1 : Circ) (k base : Nat) (W : List (List Nat))
    (hWk : forall ws, List.Mem ws W -> ws.length = k)
    (hWK : forall ws, List.Mem ws W -> forall w, List.Mem w ws -> w < C1.length)
    (hx : forall y : List Bool, y.length = k -> x (base + idx y) = f y)
    (ps : List (List Bool)) (y : List Bool)
    (hP : W.map (fun ws => mapL (evV (rdV x (evalC x C1))) (ptF ws)) = ps ++ [y])
    (s t : List Bool) (hs : s.length = m * (l * L + 1)) :
    rdW (evalC x (qGad C1 (hInF l L n m (QF (W.map (prF k base))) (false :: Found.Pnp2654.zs (l * L)) s t)
        (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1))
      (C1.length + ((hInF l L n m (QF (W.map (prF k base))) (false :: Found.Pnp2654.zs (l * L)) s t).length + 1) +
        (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2) = true <->
    Found.Pnp2644.hitZ m (l * L + 1) (Found.Pnp2663.SxG (Found.Pnp2665.CdW n L L f) l L (ps, y)) (s ++ t) = true := by
  have hE : rbL C1.length (hInF l L n m (QF (W.map (prF k base))) (false :: Found.Pnp2654.zs (l * L)) s t) :=
    rb_hInF _ _ _ _ _ _ _ _ _ (Found.Pnp2699.rb_QW C1.length k base W hWK)
  rw [qGad_eval _ _ x C1 _ hE, ev_hInF, Found.Pnp2699.ev_QW (rdV x (evalC x C1)) f k base hx W hWk, hP]
  exact hC m (ps, y) s t hs

/-- **Its size.** -/
theorem hit_size (l L n m k base : Nat) (C1 Ch : Circ) (W : List (List Nat)) (D s t : List Bool)
    (hWk : forall ws, List.Mem ws W -> ws.length = k) :
    sizeC (qGad C1 (hInF l L n m (QF (W.map (prF k base))) D s t) Ch) ≤
      sizeC C1 + (W.length * (3 * 2 ^ k) + (hInF l L n m (QF (W.map (prF k base))) D s t).length + 1) + sizeC Ch := by
  unfold qGad
  rw [Found.Pnp2693.size_plug, Found.Pnp2693.size_app, Found.Pnp2693.size_app,
    Found.Pnp2699.size_gS (hInF l L n m (QF (W.map (prF k base))) D s t), gS_hInF]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
    (Found.Pnp2699.gS_QW k base W hWk) _) _) _) _

end Found.Pnp2700

#print axioms Found.Pnp2700.mapL_cstF
#print axioms Found.Pnp2700.gS_cstF
#print axioms Found.Pnp2700.rb_app2
#print axioms Found.Pnp2700.rb_dblF
#print axioms Found.Pnp2700.rb_encF
#print axioms Found.Pnp2700.rb_trF
#print axioms Found.Pnp2700.rb_cstF
#print axioms Found.Pnp2700.ev_hInF
#print axioms Found.Pnp2700.gS_hInF
#print axioms Found.Pnp2700.rb_hInF
#print axioms Found.Pnp2700.qGad_eval
#print axioms Found.Pnp2700.hit_gad
#print axioms Found.Pnp2700.hit_size

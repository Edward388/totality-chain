/-
  T330 piece 2769. found/Pnp2769 -- H67 path (i), piece K6f-21e3: the scan for the fill point as a circuit.
  scanC chains one point test of Pnp2767 for each point of pts (the value f y of a constant point is a constant
  formula) and collects the disagreement wires. Every wire of the starting circuit keeps its value (scan_form,
  scan_pres), and the disagreement wires carry xor (votes y V) (f y) for V = toV |ws| w, w the bits on the wires ws
  (scan_val). The formulas firstF of Pnp2768 over those wires then evaluate to firstD f V d pts, the fill point of
  Pnp2758 (scan_fill), when all points and d have one length k.
    * appA, appN, form3, ptGad_form, scanC, scan_form, scan_pres, rdB_pres, scan_val, scan_fill.
  CIC dependence: none.
-/
import found.Pnp2768
namespace Found.Pnp2769
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V)
open Found.Pnp2697 (qGad fW)
open Found.Pnp2600 (votes)
open Found.Pnp2665 (toV)
open Found.Pnp2764 (rdF)
open Found.Pnp2765 (rdB)
open Found.Pnp2767 (ptE ptGad)

theorem appA {A : Type} : forall l m n : List A, (l ++ m) ++ n = l ++ (m ++ n)
  | [], _, _ => rfl
  | a :: l, m, n => congrArg (a :: ·) (appA l m n)

theorem appN {A : Type} : forall l : List A, l = l ++ []
  | [] => rfl
  | a :: l => congrArg (a :: ·) (appN l)

theorem form3 {A : Type} (C X M G : List A) : Exists fun R : List A => ((C ++ X) ++ M) ++ G = C ++ R :=
  ⟨X ++ (M ++ G), by rw [appA, appA]⟩

theorem ptGad_form (C1 : Circ) (y : List Bool) (ws : List Nat) (Ch : Circ) (o : Nat) (fy : V) :
    Exists fun R : Circ => ptGad C1 y ws Ch o fy = C1 ++ R := by
  unfold ptGad qGad
  exact form3 _ _ _ _

/-- The scan: one point test per point, collecting the disagreement wires. -/
def scanC (f : List Bool -> Bool) (ws : List Nat) (Ch : Circ) (o : Nat) : List (List Bool) -> Circ -> Prod Circ (List Nat)
  | [], C1 => (C1, [])
  | y :: ys, C1 =>
    let r := scanC f ws Ch o ys (ptGad C1 y ws Ch o (FmV.cst (f y)))
    (r.1, (qGad C1 (ptE y ws) Ch).length :: r.2)

theorem scan_form (f : List Bool -> Bool) (ws : List Nat) (Ch : Circ) (o : Nat) :
    forall (pts : List (List Bool)) (C1 : Circ), Exists fun R : Circ => (scanC f ws Ch o pts C1).1 = C1 ++ R
  | [], C1 => ⟨[], appN C1⟩
  | y :: ys, C1 => by
    obtain ⟨R1, h1⟩ := ptGad_form C1 y ws Ch o (FmV.cst (f y))
    obtain ⟨R2, h2⟩ := scan_form f ws Ch o ys (ptGad C1 y ws Ch o (FmV.cst (f y)))
    refine ⟨R1 ++ R2, ?_⟩
    show (scanC f ws Ch o ys (ptGad C1 y ws Ch o (FmV.cst (f y)))).1 = _
    rw [h2, h1, appA]

/-- **The scan keeps the earlier wires.** -/
theorem scan_pres (x : Nat -> Bool) (f : List Bool -> Bool) (ws : List Nat) (Ch : Circ) (o : Nat)
    (pts : List (List Bool)) (C1 : Circ) (w : Nat) (hw : w < C1.length) :
    rdW (evalC x (scanC f ws Ch o pts C1).1) w = rdW (evalC x C1) w := by
  obtain ⟨R, hR⟩ := scan_form f ws Ch o pts C1
  rw [hR]
  exact Found.Pnp2764.pres_app x C1 R w hw

theorem rdB_pres (x : Nat -> Bool) (A B : Circ) (ws : List Nat) (hw : forall w, List.Mem w ws -> w < A.length) :
    rdB (evalC x (A ++ B)) ws = rdB (evalC x A) ws :=
  Found.Pnp2765.mapL_cm _ _ ws (fun w h => Found.Pnp2764.pres_app x A B w (hw w h))

/-- **The disagreement wires of the scan.** -/
theorem scan_val (x : Nat -> Bool) (f : List Bool -> Bool) (ws : List Nat) (Ch : Circ) (o : Nat) :
    forall (pts : List (List Bool)) (C1 : Circ),
    (forall y, List.Mem y pts -> forall z : List Bool, z.length = (ptE y ws).length ->
      rdW (evalC (asg z) Ch) o = Found.Pnp2629.evB z) ->
    (forall w, List.Mem w ws -> w < C1.length) ->
    rdB (evalC x (scanC f ws Ch o pts C1).1) (scanC f ws Ch o pts C1).2 =
      mapL (fun y => xor (votes y (toV ws.length (rdB (evalC x C1) ws))) (f y)) pts
  | [], _, _, _ => rfl
  | y :: ys, C1, hCh, hw => by
    have hC2 := Found.Pnp2767.len_ptGad C1 y ws Ch o (FmV.cst (f y))
    have hle := Found.Pnp2765.le_qGad C1 (ptE y ws) Ch
    have hw2 : forall w, List.Mem w ws -> w < (ptGad C1 y ws Ch o (FmV.cst (f y))).length := fun w h => by
      rw [hC2]; exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (hw w h)) hle)
    have hD : (qGad C1 (ptE y ws) Ch).length < (ptGad C1 y ws Ch o (FmV.cst (f y))).length := by
      rw [hC2]; exact Nat.lt_succ_self _
    obtain ⟨R1, h1⟩ := ptGad_form C1 y ws Ch o (FmV.cst (f y))
    have hws : rdB (evalC x (ptGad C1 y ws Ch o (FmV.cst (f y)))) ws = rdB (evalC x C1) ws := by
      rw [h1]; exact rdB_pres x C1 R1 ws hw
    have ih := scan_val x f ws Ch o ys (ptGad C1 y ws Ch o (FmV.cst (f y))) (fun z hz => hCh z (.tail _ hz)) hw2
    rw [hws] at ih
    show rdW (evalC x (scanC f ws Ch o ys (ptGad C1 y ws Ch o (FmV.cst (f y)))).1) (qGad C1 (ptE y ws) Ch).length ::
        rdB (evalC x (scanC f ws Ch o ys (ptGad C1 y ws Ch o (FmV.cst (f y)))).1)
          (scanC f ws Ch o ys (ptGad C1 y ws Ch o (FmV.cst (f y)))).2 = _
    rw [ih, scan_pres x f ws Ch o ys _ _ hD,
      Found.Pnp2767.ptGad_val x C1 y ws Ch o (FmV.cst (f y)) (hCh y (.head _)) hw True.intro]
    rfl

/-- **The fill formulas over the scan wires give the fill point.** -/
theorem scan_fill (x : Nat -> Bool) (f : List Bool -> Bool) (ws : List Nat) (Ch : Circ) (o : Nat)
    (pts : List (List Bool)) (C1 : Circ) (k : Nat) (d : List Bool) (hd : d.length = k)
    (hk : forall y, List.Mem y pts -> y.length = k)
    (hCh : forall y, List.Mem y pts -> forall z : List Bool, z.length = (ptE y ws).length ->
      rdW (evalC (asg z) Ch) o = Found.Pnp2629.evB z)
    (hw : forall w, List.Mem w ws -> w < C1.length) :
    mapL (evV (rdV x (evalC x (scanC f ws Ch o pts C1).1))) (Found.Pnp2768.firstF d (rdF (scanC f ws Ch o pts C1).2) pts) =
      Found.Pnp2640.firstD f (toV ws.length (rdB (evalC x C1) ws)) d pts := by
  rw [Found.Pnp2768.ev_firstF _ k d hd _ pts hk, Found.Pnp2764.mapL_rdF]
  have hv : mapL (fun w => rdV x (evalC x (scanC f ws Ch o pts C1).1) (.inr w)) (scanC f ws Ch o pts C1).2 =
      mapL (fun y => xor (votes y (toV ws.length (rdB (evalC x C1) ws))) (f y)) pts := scan_val x f ws Ch o pts C1 hCh hw
  rw [hv, Found.Pnp2768.firstD_B]

end Found.Pnp2769

#print axioms Found.Pnp2769.appA
#print axioms Found.Pnp2769.appN
#print axioms Found.Pnp2769.form3
#print axioms Found.Pnp2769.ptGad_form
#print axioms Found.Pnp2769.scan_form
#print axioms Found.Pnp2769.scan_pres
#print axioms Found.Pnp2769.rdB_pres
#print axioms Found.Pnp2769.scan_val
#print axioms Found.Pnp2769.scan_fill

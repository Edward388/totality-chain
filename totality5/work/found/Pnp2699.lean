/-
  T330 piece 2699. found/Pnp2699 -- H67 path (i), piece K6f-5: the question from point wires and the table.
  A point of length k sits on k wires; its table value is read from the input (the truth table at offset base) by
  the multiplexer mxI over those wires (Pnp2694). prF k base ws is the pair formula (point wires, table value); for a
  list W of point-wire lists the question formulas QF (W.map (prF k base)) evaluate to the question
  enc (tr |P|) (pchain (pairsOf f P)) of Pnp2679's Qof, where P is the list of point values (ev_QW). They read only
  the point wires and the input (rb_QW), and their gates are at most |W| * 3 * 2^k (gS_QW), so they cost
  |QF| + |W| * 3 * 2^k wires and gates (size_QW).
    * ptF, prF, map_mapL, ev_ptF, rb_ptF, rb_mxI, rb_QW, pairs_eval, ev_QW, gS, gS_app, gS_dblF, gS_encF, gS_trF,
      gS_ptF, ar1, gS_pchainW, gS_QW, size_gS, size_QW.
  CIC dependence: none.
-/
import found.Pnp2697
import found.Pnp2673
namespace Found.Pnp2699
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV sizeC)
open Found.Pnp2512 (mapL)
open Found.Pnp2694 (mxI idx)
open Found.Pnp2696 (V RB dblF encF trF pchainF QF pv)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)

/-- A point given by its wires. -/
def ptF (ws : List Nat) : List V := mapL (fun w => (FmV.var (.inr w) : V)) ws

/-- The pair formula: point wires and the table value at offset base. -/
def prF (k base : Nat) (ws : List Nat) : Prod (List V) V := (ptF ws, mxI k base (ptF ws))

theorem map_mapL {A B : Type} (g : A -> B) : forall l : List A, l.map g = mapL g l
  | [] => rfl
  | a :: l => congrArg (g a :: ·) (map_mapL g l)

theorem len_ptF : forall ws : List Nat, (ptF ws).length = ws.length
  | [] => rfl
  | _ :: ws => congrArg (· + 1) (len_ptF ws)

theorem rb_ptF (K : Nat) : forall ws : List Nat, (forall w, List.Mem w ws -> w < K) -> forall f, List.Mem f (ptF ws) -> RB K f
  | [], _, _, h => nomatch h
  | w :: ws, hw, f, h => by
    cases h with
    | head => exact hw w (.head _)
    | tail _ h' => exact rb_ptF K ws (fun w' hw' => hw w' (.tail _ hw')) f h'

theorem rb_mxI (K : Nat) : forall (k base : Nat) (ys : List V), (forall y, List.Mem y ys -> RB K y) -> RB K (mxI k base ys)
  | 0, _, _, _ => True.intro
  | _ + 1, _, [], _ => True.intro
  | k + 1, base, yb :: ys, h =>
    have hy : forall y, List.Mem y ys -> RB K y := fun y hy => h y (.tail _ hy)
    ⟨⟨h yb (.head _), rb_mxI K k base ys hy⟩, ⟨h yb (.head _), rb_mxI K k (base + 2 ^ k) ys hy⟩⟩

section
variable (a : Sum Nat Nat -> Bool) (f : List Bool -> Bool) (k base : Nat)

theorem pairs_eval (hx : forall y : List Bool, y.length = k -> a (.inl (base + idx y)) = f y) :
    forall W : List (List Nat), (forall ws, List.Mem ws W -> ws.length = k) ->
      mapL (pv a) (W.map (prF k base)) = Found.Pnp2673.pairsOf f (W.map (fun ws => mapL (evV a) (ptF ws)))
  | [], _ => rfl
  | ws :: W, hW => by
    have hl : (ptF ws).length = k := (len_ptF ws).trans (hW ws (.head _))
    have hv : evV a (mxI k base (ptF ws)) = f (mapL (evV a) (ptF ws)) := by
      rw [Found.Pnp2694.ev_mxI a k base (ptF ws) hl, map_mapL]
      exact hx _ ((Found.Pnp2694.len_mapL _ _).trans hl)
    show (mapL (evV a) (ptF ws), evV a (mxI k base (ptF ws))) :: mapL (pv a) (W.map (prF k base)) =
      (mapL (evV a) (ptF ws), f (mapL (evV a) (ptF ws))) :: Found.Pnp2673.pairsOf f (W.map (fun ws => mapL (evV a) (ptF ws)))
    rw [hv, pairs_eval hx W (fun ws' h' => hW ws' (.tail _ h'))]

theorem len_pairsOf : forall ys : List (List Bool), (Found.Pnp2673.pairsOf f ys).length = ys.length
  | [] => rfl
  | _ :: ys => congrArg (· + 1) (len_pairsOf ys)

/-- **The question formulas evaluate to the question of the point values.** -/
theorem ev_QW (hx : forall y : List Bool, y.length = k -> a (.inl (base + idx y)) = f y)
    (W : List (List Nat)) (hW : forall ws, List.Mem ws W -> ws.length = k) :
    mapL (evV a) (QF (W.map (prF k base))) =
      enc (tr (Found.Pnp2673.pairsOf f (W.map (fun ws => mapL (evV a) (ptF ws)))).length)
        (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (W.map (fun ws => mapL (evV a) (ptF ws))))) := by
  rw [Found.Pnp2696.mapL_QF, pairs_eval a f k base hx W hW]
end

theorem rb_QW (K k base : Nat) : forall W : List (List Nat), (forall ws, List.Mem ws W -> forall w, List.Mem w ws -> w < K) ->
    forall f, List.Mem f (QF (W.map (prF k base))) -> RB K f := by
  intro W hW
  have hp : forall p, List.Mem p (W.map (prF k base)) -> (forall f, List.Mem f p.1 -> RB K f) /\ RB K p.2 := by
    intro p hp
    have key : forall W' : List (List Nat), (forall ws, List.Mem ws W' -> forall w, List.Mem w ws -> w < K) ->
        List.Mem p (W'.map (prF k base)) -> (forall f, List.Mem f p.1 -> RB K f) /\ RB K p.2 := by
      intro W'
      induction W' with
      | nil => intro _ h; exact nomatch h
      | cons ws W' ih =>
        intro hW' h
        cases h with
        | head => exact ⟨rb_ptF K ws (hW' ws (.head _)), rb_mxI K k base _ (rb_ptF K ws (hW' ws (.head _)))⟩
        | tail _ h' => exact ih (fun ws' h'' => hW' ws' (.tail _ h'')) h'
    exact key W hW hp
  have rb_dbl : forall l : List V, (forall f, List.Mem f l -> RB K f) -> forall f, List.Mem f (dblF l) -> RB K f := by
    intro l
    induction l with
    | nil => intro _ f h; exact nomatch h
    | cons g l ih =>
      intro hl f h
      cases h with
      | head => exact True.intro
      | tail _ h' =>
        cases h' with
        | head => exact hl g (.head _)
        | tail _ h'' => exact ih (fun f' hf' => hl f' (.tail _ hf')) f h''
  have rb_app : forall l m : List V, (forall f, List.Mem f l -> RB K f) -> (forall f, List.Mem f m -> RB K f) ->
      forall f, List.Mem f (l ++ m) -> RB K f := by
    intro l
    induction l with
    | nil => intro m _ hm; exact hm
    | cons g l ih =>
      intro m hl hm f h
      cases h with
      | head => exact hl g (.head _)
      | tail _ h' => exact ih m (fun f' hf' => hl f' (.tail _ hf')) hm f h'
  have rb_enc : forall u v : List V, (forall f, List.Mem f u -> RB K f) -> (forall f, List.Mem f v -> RB K f) ->
      forall f, List.Mem f (encF u v) -> RB K f := by
    intro u v hu hv
    exact rb_app _ _ (rb_dbl u hu) (fun f h => by
      cases h with
      | head => exact True.intro
      | tail _ h' =>
        cases h' with
        | head => exact True.intro
        | tail _ h'' => exact hv f h'')
  have rb_tr : forall n f, List.Mem f (trF n) -> RB K f := by
    intro n
    induction n with
    | zero => intro f h; exact nomatch h
    | succ n ih =>
      intro f h
      cases h with
      | head => exact True.intro
      | tail _ h' => exact ih f h'
  have rb_pc : forall ps : List (Prod (List V) V), (forall p, List.Mem p ps -> (forall f, List.Mem f p.1 -> RB K f) /\ RB K p.2) ->
      forall f, List.Mem f (pchainF ps) -> RB K f := by
    intro ps
    induction ps with
    | nil => intro _ f h; exact nomatch h
    | cons p ps ih =>
      intro hps
      exact rb_enc _ _ (rb_enc _ _ (hps p (.head _)).1 (fun f h => by
          cases h with
          | head => exact (hps p (.head _)).2
          | tail _ h' => exact nomatch h'))
        (ih (fun p' hp' => hps p' (.tail _ hp')))
  exact rb_enc _ _ (rb_tr _) (rb_pc _ hp)

/-- Total gates of a formula list. -/
def gS : List V -> Nat
  | [] => 0
  | f :: l => gatesV f + gS l

theorem gS_app : forall l m : List V, gS (l ++ m) = gS l + gS m
  | [], m => (Nat.zero_add _).symm
  | f :: l, m => by
    show gatesV f + gS (l ++ m) = gatesV f + gS l + gS m
    rw [gS_app l m, Nat.add_assoc]

theorem gS_dblF : forall l : List V, gS (dblF l) = gS l
  | [] => rfl
  | f :: l => by
    show 0 + (gatesV f + gS (dblF l)) = gatesV f + gS l
    rw [gS_dblF l, Nat.zero_add]

theorem gS_encF (u v : List V) : gS (encF u v) = gS u + gS v := by
  show gS (dblF u ++ _) = _
  rw [gS_app, gS_dblF]
  show gS u + (0 + (0 + gS v)) = gS u + gS v
  rw [Nat.zero_add, Nat.zero_add]

theorem gS_trF : forall n, gS (trF n) = 0
  | 0 => rfl
  | n + 1 => by
    show 0 + gS (trF n) = 0
    rw [gS_trF n]

theorem gS_ptF : forall ws : List Nat, gS (ptF ws) = 0
  | [] => rfl
  | _ :: ws => by
    show 0 + gS (ptF ws) = 0
    rw [gS_ptF ws]

theorem ar1 (g r c n : Nat) (hg : g ≤ c) (hr : r ≤ n * c) : 0 + (g + 0) + r ≤ (n + 1) * c := by
  have e : (n + 1) * c = c + n * c := by lib_nat
  rw [e, Nat.zero_add, Nat.add_zero]
  exact Nat.add_le_add hg hr

theorem gS_pchainW (k base : Nat) : forall W : List (List Nat), (forall ws, List.Mem ws W -> ws.length = k) ->
    gS (pchainF (W.map (prF k base))) ≤ W.length * (3 * 2 ^ k)
  | [], _ => Nat.zero_le _
  | ws :: W, hW => by
    show gS (encF (encF (ptF ws) [mxI k base (ptF ws)]) (pchainF (W.map (prF k base)))) ≤ (W.length + 1) * (3 * 2 ^ k)
    rw [gS_encF, gS_encF, gS_ptF]
    have hm := Found.Pnp2694.gates_mxI k base (ptF ws) ((len_ptF ws).trans (hW ws (.head _)))
      (fun y hy => by
        have key : forall ws' : List Nat, forall y, List.Mem y (ptF ws') -> gatesV y = 0 := by
          intro ws'
          induction ws' with
          | nil => intro y h; exact nomatch h
          | cons w ws' ih =>
            intro y h
            cases h with
            | head => rfl
            | tail _ h' => exact ih y h'
        exact key ws y hy)
    exact ar1 _ _ _ _ (Nat.le_trans (Nat.le_add_right _ 3) hm) (gS_pchainW k base W (fun ws' h' => hW ws' (.tail _ h')))

theorem gS_QW (k base : Nat) (W : List (List Nat)) (hW : forall ws, List.Mem ws W -> ws.length = k) :
    gS (QF (W.map (prF k base))) ≤ W.length * (3 * 2 ^ k) := by
  show gS (encF (trF _) (pchainF _)) ≤ _
  rw [gS_encF, gS_trF, Nat.zero_add]
  exact gS_pchainW k base W hW

theorem size_gS : forall l : List V, sizeC l = gS l + l.length
  | [] => rfl
  | f :: l => by
    show gatesV f + 1 + sizeC l = gatesV f + gS l + (l.length + 1)
    rw [size_gS l]
    generalize gatesV f = A
    generalize gS l = B
    generalize l.length = C
    lib_nat

/-- **The question formulas cost at most their length plus |W| 3 2^k.** -/
theorem size_QW (k base : Nat) (W : List (List Nat)) (hW : forall ws, List.Mem ws W -> ws.length = k) :
    sizeC (QF (W.map (prF k base))) ≤ W.length * (3 * 2 ^ k) + (QF (W.map (prF k base))).length := by
  rw [size_gS]
  exact Nat.add_le_add_right (gS_QW k base W hW) _

end Found.Pnp2699

#print axioms Found.Pnp2699.map_mapL
#print axioms Found.Pnp2699.len_ptF
#print axioms Found.Pnp2699.rb_ptF
#print axioms Found.Pnp2699.rb_mxI
#print axioms Found.Pnp2699.pairs_eval
#print axioms Found.Pnp2699.len_pairsOf
#print axioms Found.Pnp2699.ev_QW
#print axioms Found.Pnp2699.rb_QW
#print axioms Found.Pnp2699.gS_app
#print axioms Found.Pnp2699.gS_dblF
#print axioms Found.Pnp2699.gS_encF
#print axioms Found.Pnp2699.gS_trF
#print axioms Found.Pnp2699.gS_ptF
#print axioms Found.Pnp2699.ar1
#print axioms Found.Pnp2699.gS_pchainW
#print axioms Found.Pnp2699.gS_QW
#print axioms Found.Pnp2699.size_gS
#print axioms Found.Pnp2699.size_QW

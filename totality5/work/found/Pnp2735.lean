/-
  T330 piece 2735. found/Pnp2735 -- H67 path (i), piece K6f-20a: points with a value wire.
  Pnp2699 reads the table value of every point of a question with the multiplexer mxI (3 2^k gates), once per
  question; over all candidates and seeds this makes the round circuit about N^2 in size. Here a point is given by
  its wires and one more wire that already carries its table value: prV p = (point wires, that wire). If the value
  wires carry the table values (hv), the question formulas QF (W.map prV) evaluate to the same question as before
  (ev_QV); they read only the point and value wires (rb_QV), have no gates at all (Z_QV), so they cost only their
  length (size_QV).
    * prV, pairsV_eval, ev_QV, rb_QV, Z_QV, size_QV.
  CIC dependence: none.
-/
import found.Pnp2734
namespace Found.Pnp2735
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV sizeC)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB QF pv Z dblF encF trF pchainF)
open Found.Pnp2699 (ptF map_mapL len_ptF)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)

/-- A point with its value wire: the pair formula (point wires, value wire). -/
def prV (p : Prod (List Nat) Nat) : Prod (List V) V := (ptF p.1, FmV.var (.inr p.2))

section
variable (a : Sum Nat Nat -> Bool) (f : List Bool -> Bool)

theorem pairsV_eval : forall W : List (Prod (List Nat) Nat),
    (forall p, List.Mem p W -> a (.inr p.2) = f (mapL (evV a) (ptF p.1))) ->
      mapL (pv a) (W.map prV) = Found.Pnp2673.pairsOf f (W.map (fun p => mapL (evV a) (ptF p.1)))
  | [], _ => rfl
  | p :: W, hv => by
    show (mapL (evV a) (ptF p.1), a (.inr p.2)) :: mapL (pv a) (W.map prV) =
      (mapL (evV a) (ptF p.1), f (mapL (evV a) (ptF p.1))) :: Found.Pnp2673.pairsOf f (W.map (fun p => mapL (evV a) (ptF p.1)))
    rw [hv p (.head _), pairsV_eval W (fun p' h' => hv p' (.tail _ h'))]

/-- **The question from value wires is the question of the point values.** -/
theorem ev_QV (W : List (Prod (List Nat) Nat)) (hv : forall p, List.Mem p W -> a (.inr p.2) = f (mapL (evV a) (ptF p.1))) :
    mapL (evV a) (QF (W.map prV)) =
      enc (tr (Found.Pnp2673.pairsOf f (W.map (fun p => mapL (evV a) (ptF p.1)))).length)
        (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (W.map (fun p => mapL (evV a) (ptF p.1))))) := by
  rw [Found.Pnp2696.mapL_QF, pairsV_eval a f W hv]
end

theorem rb_QV (K : Nat) (W : List (Prod (List Nat) Nat))
    (hW : forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < K) /\ p.2 < K) :
    forall f, List.Mem f (QF (W.map prV)) -> RB K f := by
  have hp : forall p, List.Mem p (W.map prV) -> (forall f, List.Mem f p.1 -> RB K f) /\ RB K p.2 := by
    intro q hq
    obtain ⟨p, hpW, e⟩ := Found.Pnp2722.mem_map_inv _ W q hq
    rw [<- e]
    exact ⟨Found.Pnp2699.rb_ptF K p.1 (hW p hpW).1, (hW p hpW).2⟩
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

theorem Z_ptF : forall ws : List Nat, Z (ptF ws)
  | [], _, h => nomatch h
  | _ :: ws, g, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact Z_ptF ws g h'

theorem Z_QV (W : List (Prod (List Nat) Nat)) : Z (QF (W.map prV)) := by
  apply Found.Pnp2696.Z_QF
  intro q hq
  obtain ⟨p, _, e⟩ := Found.Pnp2722.mem_map_inv _ W q hq
  rw [<- e]
  exact ⟨Z_ptF p.1, rfl⟩

theorem gS_Z : forall l : List V, Z l -> Found.Pnp2699.gS l = 0
  | [], _ => rfl
  | g :: l, h => by
    show gatesV g + Found.Pnp2699.gS l = 0
    rw [h g (.head _), gS_Z l (fun g' h' => h g' (.tail _ h'))]

/-- **The value-wire question costs only its length.** -/
theorem size_QV (W : List (Prod (List Nat) Nat)) : sizeC (QF (W.map prV)) = (QF (W.map prV)).length := by
  rw [Found.Pnp2699.size_gS, gS_Z _ (Z_QV W), Nat.zero_add]

end Found.Pnp2735

#print axioms Found.Pnp2735.pairsV_eval
#print axioms Found.Pnp2735.ev_QV
#print axioms Found.Pnp2735.rb_QV
#print axioms Found.Pnp2735.Z_ptF
#print axioms Found.Pnp2735.Z_QV
#print axioms Found.Pnp2735.gS_Z
#print axioms Found.Pnp2735.size_QV

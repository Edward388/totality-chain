/-
  T330 piece 2696. found/Pnp2696 -- H67 path (i), piece K6f-3: encodings on wires.
  The question put to the HitL and PreL circuits is a bit string built by enc, dbl, tr and pchain from points and
  table values that the gap-MCSP circuit has on its wires. The formula versions dblF, encF, trF, pchainF, QF build
  the same strings out of formulas: evaluated bit by bit they give exactly the encoded string (mapL_dblF, mapL_encF,
  mapL_trF, mapL_pchainF, mapL_QF). Such a list of formulas, all reading only wires below the current length, can be
  appended to a circuit as wires: the new wires carry exactly the evaluated list (acc_flat), with no gate when the
  formulas are variables and constants (Z, Z_encF, ...).
    * RB, rb_ext, ev_ext, acc_flat, dblF, encF, trF, pchainF, QF, mapL_dblF, mapL_encF, mapL_trF, mapL_pchainF,
      mapL_QF, Z, Z_app, Z_dblF, Z_encF, Z_trF, Z_pchainF, Z_QF.
  CIC dependence: none.
-/
import found.Pnp2694
import found.Pnp2629
namespace Found.Pnp2696
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC)
open Found.Pnp2512 (mapL)
open Found.Pnp4 (enc dbl)
open Found.Pnp23 (tr)
open Found.Pnp2694 (mapL_app len_mapL)

abbrev V := FmV (Sum Nat Nat)

/-- Every wire read by f is below k. -/
def RB (k : Nat) : V -> Prop
  | .var (.inl _) => True
  | .var (.inr w) => w < k
  | .cst _ => True
  | .neg f => RB k f
  | .and f g => RB k f /\ RB k g
  | .or f g => RB k f /\ RB k g

theorem ev_ext (x : Nat -> Bool) (vs ws : List Bool) : forall f : V, RB vs.length f ->
    evV (rdV x (vs ++ ws)) f = evV (rdV x vs) f
  | .var (.inl _), _ => rfl
  | .var (.inr w), h => Found.Pnp679.nthW_app vs ws w h
  | .cst _, _ => rfl
  | .neg f, h => congrArg (fun b => !b) (ev_ext x vs ws f h)
  | .and f g, h => by
    show (evV _ f && evV _ g) = (evV _ f && evV _ g)
    rw [ev_ext x vs ws f h.1, ev_ext x vs ws g h.2]
  | .or f g, h => by
    show (evV _ f || evV _ g) = (evV _ f || evV _ g)
    rw [ev_ext x vs ws f h.1, ev_ext x vs ws g h.2]

theorem rb_ext (k k' : Nat) (hk : k ≤ k') : forall f : V, RB k f -> RB k' f
  | .var (.inl _), _ => True.intro
  | .var (.inr _), h => Nat.lt_of_lt_of_le h hk
  | .cst _, _ => True.intro
  | .neg f, h => rb_ext k k' hk f h
  | .and f g, h => ⟨rb_ext k k' hk f h.1, rb_ext k k' hk g h.2⟩
  | .or f g, h => ⟨rb_ext k k' hk f h.1, rb_ext k k' hk g h.2⟩

/-- **A flat list of formulas appended as wires carries its values.** -/
theorem acc_flat (x : Nat -> Bool) (vs : List Bool) : forall E : List V, (forall f, List.Mem f E -> RB vs.length f) ->
    accC x vs E = vs ++ mapL (evV (rdV x vs)) E
  | [], _ => (Found.Owf125.app_nil' vs).symm
  | f :: E, h => by
    show accC x (vs ++ [evV (rdV x vs) f]) E = vs ++ (evV (rdV x vs) f :: mapL (evV (rdV x vs)) E)
    have hE : forall g, List.Mem g E -> RB (vs ++ [evV (rdV x vs) f]).length g := fun g hg =>
      rb_ext vs.length _ (by rw [Found.Pnp2621.len_app']; exact Nat.le_add_right _ _) g (h g (.tail _ hg))
    rw [acc_flat x (vs ++ [evV (rdV x vs) f]) E hE, Found.Owf140.app_assoc']
    have e : mapL (evV (rdV x (vs ++ [evV (rdV x vs) f]))) E = mapL (evV (rdV x vs)) E := by
      have hm : forall l : List V, (forall g, List.Mem g l -> RB vs.length g) ->
          mapL (evV (rdV x (vs ++ [evV (rdV x vs) f]))) l = mapL (evV (rdV x vs)) l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons g l ih =>
          intro hl
          show evV _ g :: mapL _ l = evV _ g :: mapL _ l
          rw [ev_ext x vs _ g (hl g (.head _)), ih (fun g' hg' => hl g' (.tail _ hg'))]
      exact hm E (fun g hg => h g (.tail _ hg))
    rw [e]
    rfl

def dblF : List V -> List V
  | [] => []
  | f :: l => .cst false :: f :: dblF l

def encF (u v : List V) : List V := dblF u ++ (.cst true :: .cst true :: v)

def trF : Nat -> List V
  | 0 => []
  | n + 1 => .cst true :: trF n

def pchainF : List (Prod (List V) V) -> List V
  | [] => []
  | p :: ps => encF (encF p.1 [p.2]) (pchainF ps)

/-- The question context: number of pairs in unary, then the pairs. -/
def QF (prs : List (Prod (List V) V)) : List V := encF (trF prs.length) (pchainF prs)

section
variable (a : Sum Nat Nat -> Bool)

theorem mapL_dblF : forall l : List V, mapL (evV a) (dblF l) = dbl (mapL (evV a) l)
  | [] => rfl
  | f :: l => congrArg (fun r => false :: evV a f :: r) (mapL_dblF l)

theorem mapL_encF (u v : List V) : mapL (evV a) (encF u v) = enc (mapL (evV a) u) (mapL (evV a) v) := by
  show mapL (evV a) (dblF u ++ _) = dbl _ ++ _
  rw [mapL_app, mapL_dblF]
  rfl

theorem mapL_trF : forall n, mapL (evV a) (trF n) = tr n
  | 0 => rfl
  | n + 1 => congrArg (true :: ·) (mapL_trF n)

def pv (p : Prod (List V) V) : Prod (List Bool) Bool := (mapL (evV a) p.1, evV a p.2)

theorem mapL_pchainF : forall ps : List (Prod (List V) V),
    mapL (evV a) (pchainF ps) = Found.Pnp2629.pchain (mapL (pv a) ps)
  | [] => rfl
  | p :: ps => by
    show mapL (evV a) (encF (encF p.1 [p.2]) (pchainF ps)) = enc (enc (mapL (evV a) p.1) [evV a p.2]) _
    rw [mapL_encF, mapL_encF, mapL_pchainF ps]
    rfl

theorem mapL_QF (prs : List (Prod (List V) V)) :
    mapL (evV a) (QF prs) = enc (tr (mapL (pv a) prs).length) (Found.Pnp2629.pchain (mapL (pv a) prs)) := by
  show mapL (evV a) (encF (trF prs.length) (pchainF prs)) = _
  rw [mapL_encF, mapL_trF, mapL_pchainF, len_mapL]
end

/-- All formulas of the list have no gate. -/
def Z (l : List V) : Prop := forall f, List.Mem f l -> gatesV f = 0

theorem Z_app : forall (l m : List V), Z l -> Z m -> Z (l ++ m)
  | [], _, _, hm => hm
  | f :: l, m, hl, hm => fun g hg => by
    cases hg with
    | head => exact hl f (.head _)
    | tail _ h => exact Z_app l m (fun g' hg' => hl g' (.tail _ hg')) hm g h

theorem Z_dblF : forall l : List V, Z l -> Z (dblF l)
  | [], _ => fun _ h => nomatch h
  | f :: l, hl => fun g hg => by
    cases hg with
    | head => rfl
    | tail _ h =>
      cases h with
      | head => exact hl f (.head _)
      | tail _ h' => exact Z_dblF l (fun g' hg' => hl g' (.tail _ hg')) g h'

theorem Z_encF (u v : List V) (hu : Z u) (hv : Z v) : Z (encF u v) :=
  Z_app _ _ (Z_dblF u hu) (fun g hg => by
    cases hg with
    | head => rfl
    | tail _ h =>
      cases h with
      | head => rfl
      | tail _ h' => exact hv g h')

theorem Z_trF : forall n, Z (trF n)
  | 0 => fun _ h => nomatch h
  | n + 1 => fun g hg => by
    cases hg with
    | head => rfl
    | tail _ h => exact Z_trF n g h

theorem Z_pchainF : forall ps : List (Prod (List V) V), (forall p, List.Mem p ps -> Z p.1 /\ gatesV p.2 = 0) -> Z (pchainF ps)
  | [], _ => fun _ h => nomatch h
  | p :: ps, h => Z_encF _ _ (Z_encF _ _ (h p (.head _)).1 (fun g hg => by
      cases hg with
      | head => exact (h p (.head _)).2
      | tail _ h' => exact nomatch h'))
    (Z_pchainF ps (fun p' hp' => h p' (.tail _ hp')))

theorem Z_QF (prs : List (Prod (List V) V)) (h : forall p, List.Mem p prs -> Z p.1 /\ gatesV p.2 = 0) : Z (QF prs) :=
  Z_encF _ _ (Z_trF _) (Z_pchainF prs h)

end Found.Pnp2696

#print axioms Found.Pnp2696.ev_ext
#print axioms Found.Pnp2696.rb_ext
#print axioms Found.Pnp2696.acc_flat
#print axioms Found.Pnp2696.mapL_dblF
#print axioms Found.Pnp2696.mapL_encF
#print axioms Found.Pnp2696.mapL_trF
#print axioms Found.Pnp2696.mapL_pchainF
#print axioms Found.Pnp2696.mapL_QF
#print axioms Found.Pnp2696.Z_app
#print axioms Found.Pnp2696.Z_dblF
#print axioms Found.Pnp2696.Z_encF
#print axioms Found.Pnp2696.Z_trF
#print axioms Found.Pnp2696.Z_pchainF
#print axioms Found.Pnp2696.Z_QF

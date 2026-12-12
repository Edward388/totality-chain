/-
  T333 piece Mot97. found/Mot97 -- the top form: for f in k variables and a bound D, topForm f D is
  the polynomial c |-> (degree-D part of f)(c, 1); it computes the top coefficient after linear
  substitution (Etop_eval), and if it is 0 the bound drops (td_drop) or, for D = 0, f = 0
  (td_ztop).
    * topList, topForm; ev_gen, esum_eval, Etop_eval, mk_zero_ext, all_zero_ext, td_ztop, tdl_drop,
      td_drop.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot96

namespace Found.Mot97

open DetChain (CRing add_zero' mul_zero)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef Ext ext_symm ext_refl)
open Found.Mot60 (mk ext_mk)
open Found.Mot61 (ev_trim)
open Found.Mot63 (map_congr)
open Found.Mot69 (ev_ext)
open Found.Mot88 (fZ tow evT ev_succ)
open Found.Mot89 (zero_of_ext)
open Found.Mot94 (hd0 tl0)
open Found.Mot95 (TdL TdLe EsumL Etop)

def topList {T S : Type} (g : T -> Nat -> S) : List T -> Nat -> List S
  | [], _ => []
  | u :: _, 0 => [g u 0]
  | u :: us, D + 1 => g u (D + 1) :: topList g us D

section
variable {R : Type} (F : Fld R)

/-- (degree-D part of f)(c, 1) as a polynomial in c. -/
def topForm : (k : Nat) -> (tow F k).T -> Nat -> (tow F k).T
  | 0, a, 0 => a
  | 0, _, _ + 1 => F.zero
  | k + 1, p, D => mk (tow F k).K (tow F k).Z (topList (topForm k) p.1 D)

theorem ev_gen (k : Nat) (c : List R) (p : (tow F (k + 1)).T) :
    (evT F (k + 1) c).f p = evalU F.toCRing (hd0 F.toCRing c) (p.1.map (evT F k (tl0 c)).f) := by
  cases c with
  | nil =>
    show evalU F.toCRing F.zero (mk F.toCRing (fZ F) (p.1.map (evT F k []).f)).1 = _
    exact ev_trim F.toCRing (fZ F) F.zero _
  | cons b pt => exact ev_succ F k b pt p

theorem esum_eval {T : Type} (g : T -> Nat -> R) (h : T -> Nat -> R) (e : forall u D, g u D = h u D) (c0 : R) :
    forall (us : List T) (D : Nat), EsumL F g c0 us D = evalU F.toCRing c0 (topList h us D)
  | [], _ => rfl
  | u :: _, 0 => by
    show g u 0 = F.add (h u 0) (F.mul c0 F.zero)
    rw [e, mul_zero, add_zero']
  | u :: us, D + 1 => by
    show F.add (g u (D + 1)) (F.mul c0 (EsumL F g c0 us D)) = F.add (h u (D + 1)) (F.mul c0 (evalU F.toCRing c0 (topList h us D)))
    rw [e, esum_eval g h e c0 us D]

theorem map_top {T S U : Type} (g : T -> Nat -> S) (phi : S -> U) :
    forall (us : List T) (D : Nat), (topList g us D).map phi = topList (fun u e => phi (g u e)) us D
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | u :: us, D + 1 => congrArg (List.cons (phi (g u (D + 1)))) (map_top g phi us D)

/-- The top form computes the top coefficient after linear substitution. -/
theorem Etop_eval : forall (k : Nat) (c : List R) (p : (tow F k).T) (D : Nat),
    Etop F k c p D = (evT F k c).f (topForm F k p D)
  | 0, _, _, 0 => rfl
  | 0, _, _, _ + 1 => rfl
  | k + 1, c, p, D => by
    rw [ev_gen]
    show EsumL F (Etop F k (tl0 c)) (hd0 F.toCRing c) p.1 D =
      evalU F.toCRing (hd0 F.toCRing c) ((mk (tow F k).K (tow F k).Z (topList (topForm F k) p.1 D)).1.map (evT F k (tl0 c)).f)
    rw [ev_ext F.toCRing _ _ _ (map_congr (tow F k).K F.toCRing (evT F k (tl0 c)) _ _
      (ext_mk (tow F k).K (tow F k).Z (topList (topForm F k) p.1 D))), map_top]
    exact esum_eval F _ _ (fun u D' => Etop_eval k (tl0 c) u D') _ p.1 D

theorem mk_zero_ext (k : Nat) (l : List (tow F k).T)
    (h : mk (tow F k).K (tow F k).Z l = (tow F (k + 1)).K.zero) : Ext (tow F k).K l [] := by
  have t := ext_mk (tow F k).K (tow F k).Z l
  rw [h] at t
  exact ext_symm (tow F k).K _ _ t

theorem all_zero_ext (k : Nat) : forall us : List (tow F k).T, (forall v, v ∈ us -> v = (tow F k).K.zero) ->
    Ext (tow F k).K us []
  | [], _ => ext_refl (tow F k).K []
  | u :: us, h => fun i => by
    cases i with
    | zero => exact h u (List.Mem.head _)
    | succ j => exact all_zero_ext k us (fun v hv => h v (List.Mem.tail _ hv)) j

/-- Bound 0 and top form 0: the polynomial is 0. -/
theorem td_ztop : forall (k : Nat) (p : (tow F k).T), TdLe F k p 0 -> topForm F k p 0 = (tow F k).K.zero ->
    p = (tow F k).K.zero
  | 0, _, _, h => h
  | k + 1, p, hd, hz => by
    have E := mk_zero_ext F k _ hz
    have hd' : TdL (fun v => v = (tow F k).K.zero) (TdLe F k) p.1 0 := hd
    apply zero_of_ext F k p
    revert hd' E
    cases p.1 with
    | nil => exact fun _ _ => ext_refl (tow F k).K []
    | cons u us =>
      intro E hd'
      have hu : u = (tow F k).K.zero := td_ztop k u hd'.1 (E 0)
      exact fun i => by
        cases i with
        | zero => exact hu
        | succ j => exact all_zero_ext F k us hd'.2 j

theorem tdl_drop (k : Nat)
    (hdrop : forall u D, TdLe F k u (D + 1) -> topForm F k u (D + 1) = (tow F k).K.zero -> TdLe F k u D) :
    forall (us : List (tow F k).T) (D : Nat), TdL (fun v => v = (tow F k).K.zero) (TdLe F k) us (D + 1) ->
      Ext (tow F k).K (topList (topForm F k) us (D + 1)) [] -> TdL (fun v => v = (tow F k).K.zero) (TdLe F k) us D
  | [], _, _, _ => trivial
  | u :: us, 0, h, E => by
    refine ⟨hdrop u 0 h.1 (E 0), ?_⟩
    have E' : Ext (tow F k).K (topList (topForm F k) us 0) [] := fun i => E (i + 1)
    have h2 := h.2
    revert h2 E'
    cases us with
    | nil => exact fun _ _ v hv => nomatch hv
    | cons u' us' =>
      intro E' h2 v hv
      cases hv with
      | head => exact td_ztop F k u' h2.1 (E' 0)
      | tail _ h' => exact h2.2 v h'
  | u :: us, D + 1, h, E => ⟨hdrop u (D + 1) h.1 (E 0), tdl_drop k hdrop us D h.2 (fun i => E (i + 1))⟩

/-- Top form 0: the bound drops by one. -/
theorem td_drop : forall (k : Nat) (p : (tow F k).T) (D : Nat), TdLe F k p (D + 1) ->
    topForm F k p (D + 1) = (tow F k).K.zero -> TdLe F k p D
  | 0, _, _, _, _ => trivial
  | k + 1, p, D, hd, hz => tdl_drop F k (fun u D' h1 h2 => td_drop k u D' h1 h2) p.1 D hd (mk_zero_ext F k _ hz)

end

end Found.Mot97

#print axioms Found.Mot97.ev_gen
#print axioms Found.Mot97.esum_eval
#print axioms Found.Mot97.map_top
#print axioms Found.Mot97.Etop_eval
#print axioms Found.Mot97.mk_zero_ext
#print axioms Found.Mot97.all_zero_ext
#print axioms Found.Mot97.td_ztop
#print axioms Found.Mot97.tdl_drop
#print axioms Found.Mot97.td_drop

/-
  T333 piece Mot101. found/Mot101 -- the change of coordinates sigma_c on F[y_1, ..., y_k, x]:
  y_i -> y_i + c_i x, x -> x (sig), as a ring map. Its value at (x0, b) is the value of p at
  (x0, b + c x0) (ev_sig), and sigma_c and sigma_(-c) are inverse (sig_inv, by Mot92 poly_eqT).
    * addP, shiftL, sigPts, sig; evT_pad, len_pad, pad_len, shift_ev, ev_sig, add_neg_pt, sig_inv_pt, ev_nil0, sig_inv.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot100

namespace Found.Mot101

open DetChain (add_zero' mul_zero neg_mul_left)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot55 (RHom)
open Found.Mot57 (coef)
open Found.Mot62 (cH X)
open Found.Mot88 (tow evT)
open Found.Mot90 (evG cT map_comp map_pt)
open Found.Mot91 (vars)
open Found.Mot92 (poly_eqT)
open Found.Mot94 (hd0 tl0)
open Found.Mot97 (ev_gen)
open Found.Mot100 (padK evT_cT evT_cH evT_X evT_vars evT_comp)

section
variable {R : Type} (F : Fld R)

/-- Entrywise b_i + c_i x0 (missing c_i count as 0). -/
def addP (x0 : R) : List R -> List R -> List R
  | [], _ => []
  | a :: l, c => F.add a (F.mul (hd0 F.toCRing c) x0) :: addP x0 l (tl0 c)

def shiftL (k : Nat) : List R -> List (tow F k).T -> List (tow F (k + 1)).T
  | _, [] => []
  | c, v :: vs => (tow F (k + 1)).K.add ((cH (tow F k).K (tow F k).Z).f v)
      ((tow F (k + 1)).K.mul ((cT F (k + 1)).f (hd0 F.toCRing c)) (X (tow F k).K (tow F k).Z)) :: shiftL k (tl0 c) vs

def sigPts (k : Nat) (c : List R) : List (tow F (k + 1)).T := X (tow F k).K (tow F k).Z :: shiftL F k c (vars F k)

/-- y_i -> y_i + c_i x, x -> x. -/
def sig (k : Nat) (c : List R) : RHom (tow F (k + 1)).K (tow F (k + 1)).K :=
  evG F (k + 1) (tow F (k + 1)) (cT F (k + 1)) (sigPts F k c)

theorem evT_pad : forall (k : Nat) (b : List R) (p : (tow F k).T), (evT F k (padK F k b)).f p = (evT F k b).f p
  | 0, _, _ => rfl
  | k + 1, b, p =>
    (ev_gen F k (padK F (k + 1) b) p).trans ((congrArg (evalU F.toCRing (hd0 F.toCRing b))
      (map_pt _ _ (fun q => evT_pad k (tl0 b) q) p.1)).trans (ev_gen F k b p).symm)

theorem len_pad : forall (k : Nat) (b : List R), (padK F k b).length = k
  | 0, _ => rfl
  | k + 1, b => congrArg Nat.succ (len_pad k (tl0 b))

theorem pad_len : forall (k : Nat) (b : List R), b.length = k -> padK F k b = b
  | 0, [], _ => rfl
  | 0, _ :: _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | k + 1, a :: b, h => congrArg (List.cons a) (pad_len k b (Nat.succ.inj h))

theorem len_addP (x0 : R) : forall (l c : List R), (addP F x0 l c).length = l.length
  | [], _ => rfl
  | _ :: l, c => congrArg Nat.succ (len_addP x0 l (tl0 c))

theorem shift_ev (k : Nat) (x0 : R) (b : List R) : forall (c : List R) (vs : List (tow F k).T),
    (shiftL F k c vs).map (evT F (k + 1) (x0 :: b)).f = addP F x0 (vs.map (evT F k b).f) c
  | _, [] => rfl
  | c, v :: vs => by
    have e : (evT F (k + 1) (x0 :: b)).f ((tow F (k + 1)).K.add ((cH (tow F k).K (tow F k).Z).f v)
        ((tow F (k + 1)).K.mul ((cT F (k + 1)).f (hd0 F.toCRing c)) (X (tow F k).K (tow F k).Z))) =
        F.add ((evT F k b).f v) (F.mul (hd0 F.toCRing c) x0) := by
      exact ((evT F (k + 1) (x0 :: b)).add _ _).trans (congr (congrArg F.add (evT_cH F k (x0 :: b) v))
        (((evT F (k + 1) (x0 :: b)).mul _ _).trans
          (congr (congrArg F.mul (evT_cT F (k + 1) (x0 :: b) _)) (evT_X F k (x0 :: b)))))
    exact congr (congrArg List.cons e) (shift_ev k x0 b (tl0 c) vs)

/-- The value of sigma_c p at (x0, b) is the value of p at (x0, b + c x0). -/
theorem ev_sig (k : Nat) (c : List R) (x0 : R) (b : List R) (p : (tow F (k + 1)).T) :
    (evT F (k + 1) (x0 :: b)).f ((sig F k c).f p) = (evT F (k + 1) (x0 :: addP F x0 (padK F k b) c)).f p := by
  refine (evT_comp F (k + 1) (k + 1) (x0 :: b) (sigPts F k c) p).trans ?_
  have e : (sigPts F k c).map (evT F (k + 1) (x0 :: b)).f = x0 :: addP F x0 (padK F k b) c :=
    congr (congrArg List.cons (evT_X F k (x0 :: b)))
      ((shift_ev F k x0 b c (vars F k)).trans (congrArg (fun l => addP F x0 l c) (evT_vars F k b)))
  rw [e]

theorem add_neg_pt (x0 : R) : forall (l c : List R), addP F x0 (addP F x0 l c) (c.map F.neg) = l
  | [], _ => rfl
  | a :: l, c => by
    have hn : hd0 F.toCRing (c.map F.neg) = F.neg (hd0 F.toCRing c) := by
      cases c with
      | nil => exact (DetN.neg_zero' F.toCRing).symm
      | cons _ _ => rfl
    have ht : tl0 (c.map F.neg) = (tl0 c).map F.neg := by
      cases c with
      | nil => rfl
      | cons _ _ => rfl
    show F.add (F.add a (F.mul (hd0 F.toCRing c) x0)) (F.mul (hd0 F.toCRing (c.map F.neg)) x0) ::
      addP F x0 (addP F x0 l (tl0 c)) (tl0 (c.map F.neg)) = a :: l
    rw [hn, ht, add_neg_pt x0 l (tl0 c), neg_mul_left, F.add_assoc, F.add_neg, add_zero']

theorem sig_inv_pt (k : Nat) (c : List R) (x0 : R) (b : List R) (p : (tow F (k + 1)).T) :
    (evT F (k + 1) (x0 :: b)).f ((sig F k c).f ((sig F k (c.map F.neg)).f p)) = (evT F (k + 1) (x0 :: b)).f p := by
  have t := ev_sig F k c x0 b ((sig F k (c.map F.neg)).f p)
  have t2 := ev_sig F k (c.map F.neg) x0 (addP F x0 (padK F k b) c) p
  have l1 : (addP F x0 (padK F k b) c).length = k := (len_addP F _ _ _).trans (len_pad F k b)
  rw [pad_len F k _ l1, add_neg_pt] at t2
  refine t.trans (t2.trans ?_)
  exact (ev_gen F k (x0 :: padK F k b) p).trans ((congrArg (evalU F.toCRing x0)
    (map_pt _ _ (fun q => evT_pad F k b q) p.1)).trans (ev_gen F k (x0 :: b) p).symm)

theorem ev_nil0 (k : Nat) (p : (tow F (k + 1)).T) : (evT F (k + 1) []).f p = (evT F (k + 1) [F.zero]).f p :=
  (ev_gen F k [] p).trans (ev_gen F k [F.zero] p).symm

/-- sigma_c and sigma_(-c) are inverse. -/
theorem sig_inv (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (c : List R) (p : (tow F (k + 1)).T) : (sig F k c).f ((sig F k (c.map F.neg)).f p) = p := by
  apply poly_eqT F closed (k + 1)
  intro pt
  cases pt with
  | nil => exact (ev_nil0 F k _).trans ((sig_inv_pt F k c F.zero [] p).trans (ev_nil0 F k p).symm)
  | cons x0 b => exact sig_inv_pt F k c x0 b p

end

end Found.Mot101

#print axioms Found.Mot101.evT_pad
#print axioms Found.Mot101.len_pad
#print axioms Found.Mot101.pad_len
#print axioms Found.Mot101.len_addP
#print axioms Found.Mot101.shift_ev
#print axioms Found.Mot101.ev_sig
#print axioms Found.Mot101.add_neg_pt
#print axioms Found.Mot101.sig_inv_pt
#print axioms Found.Mot101.ev_nil0
#print axioms Found.Mot101.sig_inv

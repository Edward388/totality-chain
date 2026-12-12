/-
  T333 piece Mot90. found/Mot90 -- evaluating polynomials in r variables at points of any ring:
  for a level L of the tower (any ring with a zero test) and a ring map c : F -> L, evG r L c pt
  substitutes the entries of pt in L for the variables (polynomial composition when L is itself a
  polynomial ring). Ring maps commute with substitution (evG_nat). cT k embeds F as constants of
  F[x_1, ..., x_k].
    * evG, cT; evG_succ, ev_hom, map_comp, map_pt, evG_nat.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot89

namespace Found.Mot90

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot55 (RHom)
open Found.Mot60 (mk)
open Found.Mot61 (evH ev_trim)
open Found.Mot62 (cH)
open Found.Mot63 (polMap rcomp)
open Found.Mot88 (Lvl fZ idH tow)

section
variable {R : Type} (F : Fld R)

/-- Substitute pt (entries in L) for the variables, constants through c. -/
def evG : (r : Nat) -> (L : Lvl) -> RHom F.toCRing L.K -> List L.T -> RHom (tow F r).K L.K
  | 0, _, c, _ => c
  | r + 1, L, c, [] => rcomp (evH L.K L.Z L.K.zero) (polMap (tow F r).K (tow F r).Z L.K L.Z (evG r L c []))
  | r + 1, L, c, b :: pt => rcomp (evH L.K L.Z b) (polMap (tow F r).K (tow F r).Z L.K L.Z (evG r L c pt))

/-- Constants of F[x_1, ..., x_k]. -/
def cT : (k : Nat) -> RHom F.toCRing (tow F k).K
  | 0 => idH F.toCRing
  | k + 1 => rcomp (cH (tow F k).K (tow F k).Z) (cT k)

theorem evG_succ (r : Nat) (L : Lvl) (c : RHom F.toCRing L.K) (b : L.T) (pt : List L.T) (p : (tow F (r + 1)).T) :
    (evG F (r + 1) L c (b :: pt)).f p = evalU L.K b (p.1.map (evG F r L c pt).f) := by
  show evalU L.K b (mk L.K L.Z (p.1.map (evG F r L c pt).f)).1 = _
  exact ev_trim L.K L.Z b _

theorem evG_nil (r : Nat) (L : Lvl) (c : RHom F.toCRing L.K) (p : (tow F (r + 1)).T) :
    (evG F (r + 1) L c []).f p = evalU L.K L.K.zero (p.1.map (evG F r L c []).f) := by
  show evalU L.K L.K.zero (mk L.K L.Z (p.1.map (evG F r L c []).f)).1 = _
  exact ev_trim L.K L.Z L.K.zero _

end

section
variable {S T : Type} (K : CRing S) (M : CRing T) (psi : RHom K M)

/-- Ring maps commute with Horner evaluation. -/
theorem ev_hom (b : S) : forall l : List S, psi.f (evalU K b l) = evalU M (psi.f b) (l.map psi.f)
  | [] => psi.zero
  | a :: l => by
    show psi.f (K.add a (K.mul b (evalU K b l))) = M.add (psi.f a) (M.mul (psi.f b) (evalU M (psi.f b) (l.map psi.f)))
    rw [psi.add, psi.mul, ev_hom b l]

end

theorem map_comp {A B C : Type} (g : A -> B) (h : B -> C) : forall l : List A, (l.map g).map h = l.map (fun a => h (g a))
  | [] => rfl
  | a :: l => congrArg (List.cons (h (g a))) (map_comp g h l)

theorem map_pt {A B : Type} (g h : A -> B) (e : forall a, g a = h a) : forall l : List A, l.map g = l.map h
  | [] => rfl
  | a :: l => by
    show g a :: l.map g = h a :: l.map h
    rw [e a, map_pt g h e l]

section
variable {R : Type} (F : Fld R)

/-- Ring maps commute with substitution. -/
theorem evG_nat (L L' : Lvl) (psi : RHom L.K L'.K) :
    forall (r : Nat) (c : RHom F.toCRing L.K) (pt : List L.T) (p : (tow F r).T),
      psi.f ((evG F r L c pt).f p) = (evG F r L' (rcomp psi c) (pt.map psi.f)).f p
  | 0, _, _, _ => rfl
  | r + 1, c, [], p => by
    show psi.f ((evG F (r + 1) L c []).f p) = (evG F (r + 1) L' (rcomp psi c) []).f p
    rw [evG_nil, evG_nil, ev_hom L.K L'.K psi, psi.zero, map_comp]
    exact congrArg (evalU L'.K L'.K.zero) (map_pt _ _ (fun q => evG_nat L L' psi r c [] q) p.1)
  | r + 1, c, b :: pt, p => by
    show psi.f ((evG F (r + 1) L c (b :: pt)).f p) = (evG F (r + 1) L' (rcomp psi c) (psi.f b :: pt.map psi.f)).f p
    rw [evG_succ, evG_succ, ev_hom L.K L'.K psi, map_comp]
    exact congrArg (evalU L'.K (psi.f b)) (map_pt _ _ (fun q => evG_nat L L' psi r c pt q) p.1)

end

end Found.Mot90

#print axioms Found.Mot90.evG_succ
#print axioms Found.Mot90.evG_nil
#print axioms Found.Mot90.ev_hom
#print axioms Found.Mot90.map_comp
#print axioms Found.Mot90.map_pt
#print axioms Found.Mot90.evG_nat

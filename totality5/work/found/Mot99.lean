/-
  T333 piece Mot99. found/Mot99 -- normalization in the last variable: every nonzero f in k + 1
  variables has a bound D and c' with Etop (1 :: c') f D /= 0; i.e. after y_i -> y_i + c'_i x
  (x itself unchanged) the x^D coefficient is a nonzero constant.

  The top coefficient is homogeneous of degree D in the direction (Etop_scale: Etop (s c) = s^D
  Etop c). With c from Mot98, the polynomial q(s) = Etop (s :: tail c) is nonzero (it is nonzero at
  the head of c); s q(s) is nonzero too, so some s has s q(s) /= 0 (Mot74 dlist, Mot87 find_nz,
  Mot72 roots_zero), and scaling the direction (s :: tail c) = s (1 :: tail c / s) gives the claim.
    * scl; hd_scl, tl_scl, esum_scale, Etop_scale, scl_inv, norm_one.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot98

namespace Found.Mot99

open DetChain (add_zero' mul_zero zero_mul')
open Found.Mot1 (Fld)
open Found.Mot53 (evalU pw)
open Found.Mot57 (coef)
open Found.Mot72 (roots_zero)
open Found.Mot74 (dlist)
open Found.Mot87 (find_nz)
open Found.Mot88 (tow evT)
open Found.Mot90 (map_comp map_pt)
open Found.Mot94 (hd0 tl0)
open Found.Mot95 (TdLe EsumL Etop)
open Found.Mot97 (Etop_eval ev_gen)
open Found.Mot98 (norm_exists)

section
variable {R : Type} (F : Fld R)

def scl (s : R) (c : List R) : List R := c.map (F.mul s)

theorem hd_scl (s : R) : forall c : List R, hd0 F.toCRing (scl F s c) = F.mul s (hd0 F.toCRing c)
  | [] => (mul_zero F.toCRing s).symm
  | _ :: _ => rfl

theorem tl_scl (s : R) : forall c : List R, tl0 (scl F s c) = scl F s (tl0 c)
  | [] => rfl
  | _ :: _ => rfl

theorem esum_scale {T : Type} (g g' : T -> Nat -> R) (s c0 : R) (hg : forall u e, g' u e = F.mul (pw F.toCRing s e) (g u e)) :
    forall (us : List T) (D : Nat), EsumL F g' (F.mul s c0) us D = F.mul (pw F.toCRing s D) (EsumL F g c0 us D)
  | [], _ => (mul_zero F.toCRing _).symm
  | u :: _, 0 => hg u 0
  | u :: us, D + 1 => by
    show F.add (g' u (D + 1)) (F.mul (F.mul s c0) (EsumL F g' (F.mul s c0) us D)) =
      F.mul (F.mul s (pw F.toCRing s D)) (F.add (g u (D + 1)) (F.mul c0 (EsumL F g c0 us D)))
    rw [hg, esum_scale g g' s c0 hg us D, F.distrib]
    show F.add (F.mul (F.mul s (pw F.toCRing s D)) (g u (D + 1))) _ = _
    congr 1
    rw [F.mul_assoc, F.mul_assoc, <- F.mul_assoc c0, F.mul_comm c0 (pw F.toCRing s D), F.mul_assoc]

/-- The top coefficient is homogeneous of degree D in the direction. -/
theorem Etop_scale (s : R) : forall (k : Nat) (c : List R) (p : (tow F k).T) (D : Nat),
    Etop F k (scl F s c) p D = F.mul (pw F.toCRing s D) (Etop F k c p D)
  | 0, _, _, 0 => (F.one_mul _).symm
  | 0, _, _, _ + 1 => (mul_zero F.toCRing _).symm
  | k + 1, c, p, D => by
    show EsumL F (Etop F k (tl0 (scl F s c))) (hd0 F.toCRing (scl F s c)) p.1 D =
      F.mul (pw F.toCRing s D) (EsumL F (Etop F k (tl0 c)) (hd0 F.toCRing c) p.1 D)
    rw [hd_scl, tl_scl]
    exact esum_scale F _ _ s _ (fun u e => Etop_scale s k (tl0 c) u e) p.1 D

theorem scl_inv (s : R) (hs : s = F.zero -> False) (c : List R) : scl F s (scl F (F.inv s) c) = c := by
  show (c.map (F.mul (F.inv s))).map (F.mul s) = c
  rw [map_comp]
  have e : forall a, F.mul s (F.mul (F.inv s) a) = a := fun a => by
    rw [<- F.mul_assoc, F.mul_inv s hs, F.one_mul]
  rw [map_pt _ (fun a => a) e]
  exact map_id' c
where
  map_id' : forall l : List R, l.map (fun a => a) = l
    | [] => rfl
    | a :: l => congrArg (List.cons a) (map_id' l)

theorem pw_ne (s : R) (hs : s = F.zero -> False) : forall D, pw F.toCRing s D = F.zero -> False
  | 0 => F.one_ne_zero
  | D + 1 => fun h => pw_ne s hs D (Found.Mot65.mul_eq_zero F s _ hs h)

/-- Normalization keeping the last variable: direction 1 :: c'. -/
theorem norm_one (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (f : (tow F (k + 1)).T) (hf : f = (tow F (k + 1)).K.zero -> False) :
    Exists fun D => Exists fun c' : List R => TdLe F (k + 1) f D /\ (Etop F (k + 1) (F.one :: c') f D = F.zero -> False) := by
  have ⟨D, c, hd, hc⟩ := norm_exists F closed (k + 1) f hf
  let q : List R := (Found.Mot97.topForm F (k + 1) f D).1.map (evT F k (tl0 c)).f
  have hq : forall s, Etop F (k + 1) (s :: tl0 c) f D = evalU F.toCRing s q := fun s => by
    rw [Etop_eval, ev_gen]
    rfl
  have hq0 : evalU F.toCRing (hd0 F.toCRing c) q = F.zero -> False := fun h => hc (by
    have t := hq (hd0 F.toCRing c)
    exact t.trans h)
  have ⟨L, hdL, hl⟩ := dlist F closed (F.zero :: q).length
  cases find_nz F (F.zero :: q) L with
  | inl h1 =>
    have E := roots_zero F L _ hdL (Nat.le_of_eq hl.symm) h1
    exact False.elim (hq0 (Found.Mot69.ev_ext F.toCRing _ q [] (fun i => E (i + 1))))
  | inr h2 =>
    have ⟨s, hs⟩ := h2
    have hs' : F.mul s (evalU F.toCRing s q) = F.zero -> False := fun h => hs (by
      show F.add F.zero (F.mul s (evalU F.toCRing s q)) = F.zero
      rw [h, F.zero_add])
    have s0 : s = F.zero -> False := fun h => hs' (by rw [h]; exact zero_mul' F.toCRing _)
    have qs : evalU F.toCRing s q = F.zero -> False := fun h => hs' (by rw [h]; exact mul_zero F.toCRing _)
    refine ⟨D, scl F (F.inv s) (tl0 c), hd, fun h => qs ?_⟩
    have e1 : scl F s (F.one :: scl F (F.inv s) (tl0 c)) = s :: tl0 c := by
      show F.mul s F.one :: scl F s (scl F (F.inv s) (tl0 c)) = s :: tl0 c
      rw [F.mul_comm, F.one_mul, scl_inv F s s0]
    have t := Etop_scale F s (k + 1) (F.one :: scl F (F.inv s) (tl0 c)) f D
    rw [e1, h, mul_zero] at t
    rw [<- hq s]
    exact t

end

end Found.Mot99

#print axioms Found.Mot99.hd_scl
#print axioms Found.Mot99.tl_scl
#print axioms Found.Mot99.esum_scale
#print axioms Found.Mot99.Etop_scale
#print axioms Found.Mot99.scl_inv
#print axioms Found.Mot99.pw_ne
#print axioms Found.Mot99.norm_one

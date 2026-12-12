/-
  T333 piece Mot75. found/Mot75 -- over an algebraically closed field, the roots of a polynomial of
  degree m lie in a list of m points (factor out one root at a time).

  For f of length m + 1 with top coefficient /= 0: if m = 0, f is a nonzero constant and has no
  roots; otherwise closedness gives a root r, f = (x - r) q with q = quot r f of length m and the
  same top coefficient (Mot69), and at a root a of f either a = r (decided by beq) or a - r /= 0 and
  q(a) = 0, so a lies in r :: rs with rs from q (roots_in).
    * ev_fac, ne_of_beq', roots_in.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot74

namespace Found.Mot75

open DetChain (add_zero' mul_zero)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef)
open Found.Mot65 (mul_eq_zero)
open Found.Mot69 (quot root_factor len_quot2 top_quot ev_ext)
open Found.Mot70 (ev_lin len0 ne_of_beq)
open Found.Mot72 (sub_mul sub_ne)

section
variable {R : Type} (F : Fld R)

theorem ev_fac (r a : R) (f : List R) (hr : evalU F.toCRing r f = F.zero) :
    evalU F.toCRing a f = F.mul (F.add a (F.neg r)) (evalU F.toCRing a (quot F.toCRing r f)) := by
  rw [ev_ext F.toCRing a _ _ (root_factor F.toCRing r f hr), ev_lin, sub_mul]

theorem ne_of_beq' (a b : R) (e : F.beq a b = false) : a = b -> False := fun h => by
  have t := F.beq_iff_r _ _ h
  rw [e] at t
  nomatch t

/-- The roots of a polynomial of degree m lie in a list of m points. -/
theorem roots_in (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero) :
    forall (m : Nat) (f : List R), f.length = m + 1 -> (coef F.toCRing f m = F.zero -> False) ->
      Exists fun rs : List R => rs.length = m /\ forall a, evalU F.toCRing a f = F.zero -> a ∈ rs
  | 0, [], hl, _ => nomatch hl
  | 0, c :: t, hl, hc => by
    have ht : t = [] := len0 t (Nat.succ.inj hl)
    subst ht
    refine ⟨[], rfl, fun a ha => False.elim (hc ?_)⟩
    have e : F.add c (F.mul a F.zero) = F.zero := ha
    rw [mul_zero, add_zero'] at e
    exact e
  | m + 1, f, hl, hc => by
    have ⟨r, hr⟩ := closed f m hc
    have hq : (quot F.toCRing r f).length = m + 1 := len_quot2 F.toCRing r f (m + 1) hl
    have hqc : coef F.toCRing (quot F.toCRing r f) m = F.zero -> False := by
      rw [top_quot F.toCRing r f m hl]
      exact hc
    have ⟨rs, hrl, hrs⟩ := roots_in closed m (quot F.toCRing r f) hq hqc
    refine ⟨r :: rs, congrArg Nat.succ hrl, fun a ha => ?_⟩
    cases e : F.beq a r with
    | true =>
      have e' : a = r := F.beq_iff_l _ _ e
      rw [e']
      exact List.Mem.head _
    | false =>
      rw [ev_fac F r a f hr] at ha
      exact List.Mem.tail _ (hrs a (mul_eq_zero F _ _ (sub_ne F a r (ne_of_beq' F a r e)) ha))

end

end Found.Mot75

#print axioms Found.Mot75.ev_fac
#print axioms Found.Mot75.ne_of_beq'
#print axioms Found.Mot75.roots_in

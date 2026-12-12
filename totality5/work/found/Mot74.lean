/-
  T333 piece Mot74. found/Mot74 -- an algebraically closed field is infinite, and over it a
  polynomial is determined by its values (polynomial identities may be checked pointwise).

  prodL L = (x - r_1) ... (x - r_k) has top coefficient 1 at degree |L| (coef_top, coef_hi) and
  vanishes on L (prod_root). For L nonempty, prodL L + 1 has a nonzero coefficient of positive
  degree, so by closedness it has a root a; a is not in L, since there prodL L + 1 takes the value
  1 /= 0 (new_pt). Hence there are k distinct points for every k (dlist), and a polynomial vanishing
  everywhere is zero (Mot72 roots_zero; poly_zero); two polynomials with the same values have the
  same coefficients (poly_eq).
    * prodL; ev_prod, prod_root, coef_hi, coef_top, new_pt, dlist, poly_zero, poly_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot73

namespace Found.Mot74

open DetChain (add_zero' mul_zero zero_mul')
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR negR coef_add coef_neg)
open Found.Mot61 (ev_add ev_neg)
open Found.Mot69 (lin coef_lin)
open Found.Mot70 (ev_lin)
open Found.Mot72 (Dst sub_mul roots_zero)

section
variable {R : Type} (F : Fld R)

/-- (x - r_1) ... (x - r_k). -/
def prodL : List R -> List R
  | [] => [F.one]
  | r :: L => lin F.toCRing r (prodL L)

theorem ev_prod (a r : R) (L : List R) :
    evalU F.toCRing a (prodL F (r :: L)) = F.mul (F.add a (F.neg r)) (evalU F.toCRing a (prodL F L)) := by
  show evalU F.toCRing a (lin F.toCRing r (prodL F L)) = _
  rw [ev_lin, sub_mul]

theorem prod_root (a : R) : forall L : List R, a ∈ L -> evalU F.toCRing a (prodL F L) = F.zero
  | [], h => nomatch h
  | r :: L, h => by
    rw [ev_prod]
    cases h with
    | head => rw [F.add_neg, zero_mul']
    | tail _ h' => rw [prod_root a L h', mul_zero]

theorem coef_hi : forall (L : List R) (j : Nat), L.length < j -> coef F.toCRing (prodL F L) j = F.zero
  | [], 0, h => absurd h (Nat.not_lt_zero _)
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_lt_zero _)
  | r :: L, i + 1, h => by
    show coef F.toCRing (lin F.toCRing r (prodL F L)) (i + 1) = F.zero
    rw [coef_lin]
    show F.add (F.neg (F.mul r (coef F.toCRing (prodL F L) (i + 1)))) (coef F.toCRing (prodL F L) i) = F.zero
    have hi : L.length < i := Nat.lt_of_succ_lt_succ h
    rw [coef_hi L (i + 1) (Nat.lt_succ_of_lt hi), coef_hi L i hi, mul_zero, DetN.neg_zero', F.zero_add]

theorem coef_top : forall L : List R, coef F.toCRing (prodL F L) L.length = F.one
  | [] => rfl
  | r :: L => by
    show coef F.toCRing (lin F.toCRing r (prodL F L)) (L.length + 1) = F.one
    rw [coef_lin]
    show F.add (F.neg (F.mul r (coef F.toCRing (prodL F L) (L.length + 1)))) (coef F.toCRing (prodL F L) L.length) = F.one
    rw [coef_hi F L (L.length + 1) (Nat.lt_succ_self _), coef_top L, mul_zero, DetN.neg_zero', F.zero_add]

/-- An algebraically closed field has a point outside every finite list. -/
theorem new_pt (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero) :
    forall L : List R, Exists fun a => a ∈ L -> False
  | [] => ⟨F.zero, fun h => nomatch h⟩
  | r :: L => by
    have hc : coef F.toCRing (addR F.toCRing (prodL F (r :: L)) [F.one]) (L.length + 1) = F.zero -> False := by
      rw [coef_add]
      have t := coef_top F (r :: L)
      show F.add (coef F.toCRing (prodL F (r :: L)) (r :: L).length) F.zero = F.zero -> False
      rw [t]
      rw [add_zero']
      exact F.one_ne_zero
    have ⟨a, ha⟩ := closed _ L.length hc
    refine ⟨a, fun hm => ?_⟩
    rw [ev_add, prod_root F a (r :: L) hm, F.zero_add] at ha
    have t : F.add F.one (F.mul a F.zero) = F.zero := ha
    rw [mul_zero, add_zero'] at t
    exact F.one_ne_zero t

theorem dlist (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero) :
    forall n : Nat, Exists fun L : List R => Dst L /\ L.length = n
  | 0 => ⟨[], trivial, rfl⟩
  | n + 1 => by
    have ⟨L, hd, hl⟩ := dlist closed n
    have ⟨a, ha⟩ := new_pt F closed L
    refine ⟨a :: L, ⟨fun b hb e => ha (by rw [e]; exact hb), hd⟩, congrArg Nat.succ hl⟩

/-- Over an algebraically closed field a polynomial vanishing everywhere is zero. -/
theorem poly_zero (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f : List R) (hz : forall a, evalU F.toCRing a f = F.zero) : Ext F.toCRing f [] := by
  have ⟨L, hd, hl⟩ := dlist F closed f.length
  exact roots_zero F L f hd (Nat.le_of_eq hl.symm) (fun a _ => hz a)

/-- Two polynomials with the same values have the same coefficients. -/
theorem poly_eq (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f g : List R) (he : forall a, evalU F.toCRing a f = evalU F.toCRing a g) : Ext F.toCRing f g := by
  have z := poly_zero F closed (addR F.toCRing f (negR F.toCRing g)) (fun a => by
    rw [ev_add, ev_neg, he a]
    exact F.add_neg _)
  exact fun i => by
    have t := z i
    rw [coef_add, coef_neg] at t
    rw [DetChain.neg_unique F.toCRing _ _ t, DetChain.neg_neg']

end

end Found.Mot74

#print axioms Found.Mot74.ev_prod
#print axioms Found.Mot74.prod_root
#print axioms Found.Mot74.coef_hi
#print axioms Found.Mot74.coef_top
#print axioms Found.Mot74.new_pt
#print axioms Found.Mot74.dlist
#print axioms Found.Mot74.poly_zero
#print axioms Found.Mot74.poly_eq

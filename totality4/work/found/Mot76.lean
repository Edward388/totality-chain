/-
  T333 piece Mot76. found/Mot76 -- elimination for several polynomials in one variable: over an
  algebraically closed field, if for every t the polynomials f and g_0 + t g_1 + ... + t^k g_k have
  a common root, then f, g_0, ..., g_k have a common root.

  Value at a of comb t gs = g_0 + t g_1 + ... is P_a(t) = g_0(a) + t g_1(a) + ... (ev_comb). The
  roots of f lie in a list rs (Mot75). The product, over a in rs that are roots of f (decided by
  beq), of the polynomials P_a in t vanishes at every t (prod_zero_at), hence is zero (Mot74
  poly_zero); by the domain property (Mot73) one factor P_a is zero (extract), i.e. g_j(a) = 0 for
  all j (map_zero), and a is a root of f (multi_elim).
    * comb, fac, prodP; ev_comb, prod_zero_at, extract, map_zero, multi_elim.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot75

namespace Found.Mot76

open DetChain (mul_zero zero_mul')
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR)
open Found.Mot61 (ev_add ev_scal ev_mul)
open Found.Mot73 (domain)
open Found.Mot74 (poly_zero)
open Found.Mot75 (roots_in)

section
variable {R : Type} (F : Fld R)

/-- g_0 + t g_1 + ... + t^k g_k. -/
def comb (t : R) : List (List R) -> List R
  | [] => []
  | g :: gs => addR F.toCRing g (scal F.toCRing t (comb t gs))

/-- The factor for a point a: P_a if a is a root of f, else 1. -/
def fac (f : List R) (gs : List (List R)) (a : R) : List R :=
  cond (F.beq (evalU F.toCRing a f) F.zero) (gs.map (evalU F.toCRing a)) [F.one]

def prodP (f : List R) (gs : List (List R)) : List R -> List R
  | [] => [F.one]
  | a :: rs => mulR F.toCRing (fac F f gs a) (prodP f gs rs)

theorem ev_comb (a t : R) : forall gs : List (List R),
    evalU F.toCRing a (comb F t gs) = evalU F.toCRing t (gs.map (evalU F.toCRing a))
  | [] => rfl
  | g :: gs => by
    show evalU F.toCRing a (addR F.toCRing g (scal F.toCRing t (comb F t gs))) =
      F.add (evalU F.toCRing a g) (F.mul t (evalU F.toCRing t (gs.map (evalU F.toCRing a))))
    rw [ev_add, ev_scal, ev_comb a t gs]

theorem prod_zero_at (f : List R) (gs : List (List R)) (t a : R) (hf : evalU F.toCRing a f = F.zero)
    (hp : evalU F.toCRing t (gs.map (evalU F.toCRing a)) = F.zero) :
    forall rs : List R, a ∈ rs -> evalU F.toCRing t (prodP F f gs rs) = F.zero
  | [], h => nomatch h
  | b :: rs, h => by
    show evalU F.toCRing t (mulR F.toCRing (fac F f gs b) (prodP F f gs rs)) = F.zero
    rw [ev_mul]
    cases h with
    | head =>
      have e : fac F f gs a = gs.map (evalU F.toCRing a) := by
        show cond (F.beq (evalU F.toCRing a f) F.zero) _ _ = _
        rw [F.beq_iff_r _ _ hf]
        rfl
      rw [e, hp, zero_mul']
    | tail _ h' => rw [prod_zero_at f gs t a hf hp rs h', mul_zero]

theorem extract (f : List R) (gs : List (List R)) : forall rs : List R, Ext F.toCRing (prodP F f gs rs) [] ->
    Exists fun a => evalU F.toCRing a f = F.zero /\ Ext F.toCRing (gs.map (evalU F.toCRing a)) []
  | [], h => False.elim (F.one_ne_zero (h 0))
  | a :: rs, h => by
    cases domain F _ (fac F f gs a) (prodP F f gs rs) (Nat.le_refl _) h with
    | inl h1 =>
      cases e : F.beq (evalU F.toCRing a f) F.zero with
      | true =>
        have e2 : fac F f gs a = gs.map (evalU F.toCRing a) := by
          show cond (F.beq (evalU F.toCRing a f) F.zero) _ _ = _
          rw [e]
          rfl
        rw [e2] at h1
        exact ⟨a, F.beq_iff_l _ _ e, h1⟩
      | false =>
        have e2 : fac F f gs a = [F.one] := by
          show cond (F.beq (evalU F.toCRing a f) F.zero) _ _ = _
          rw [e]
          rfl
        rw [e2] at h1
        exact False.elim (F.one_ne_zero (h1 0))
    | inr h2 => exact extract f gs rs h2

theorem map_zero (a : R) : forall gs : List (List R), Ext F.toCRing (gs.map (evalU F.toCRing a)) [] ->
    forall g, g ∈ gs -> evalU F.toCRing a g = F.zero
  | [], _, _, hg => nomatch hg
  | g :: gs, h, g', hg => by
    cases hg with
    | head => exact h 0
    | tail _ h' => exact map_zero a gs (fun i => h (i + 1)) g' h'

/-- Several polynomials: common roots of f with every combination give a common root of all. -/
theorem multi_elim (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f : List R) (m : Nat) (hl : f.length = m + 1) (hc : coef F.toCRing f m = F.zero -> False)
    (gs : List (List R))
    (H : forall t, Exists fun a => evalU F.toCRing a f = F.zero /\ evalU F.toCRing a (comb F t gs) = F.zero) :
    Exists fun a => evalU F.toCRing a f = F.zero /\ forall g, g ∈ gs -> evalU F.toCRing a g = F.zero := by
  have ⟨rs, _, hrs⟩ := roots_in F closed m f hl hc
  have hz := poly_zero F closed (prodP F f gs rs) (fun t => by
    have ⟨a, ha1, ha2⟩ := H t
    rw [ev_comb] at ha2
    exact prod_zero_at F f gs t a ha1 ha2 rs (hrs a ha1))
  have ⟨a, ha, hm⟩ := extract F f gs rs hz
  exact ⟨a, ha, map_zero F a gs hm⟩

end

end Found.Mot76

#print axioms Found.Mot76.ev_comb
#print axioms Found.Mot76.prod_zero_at
#print axioms Found.Mot76.extract
#print axioms Found.Mot76.map_zero
#print axioms Found.Mot76.multi_elim

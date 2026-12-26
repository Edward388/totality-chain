/-
  lib/acc/AccFacetLin.lean — T46 shared library, P vs NP cell 5' (round 550). Linearity tools for the facet
  argument with several gates on the same support: the iterated difference is linear in the table (it_xor), the
  XOR of tables of the gates satisfying a predicate (xT), the XOR of their top coefficients is the top coefficient
  of xT (xs_it), and an XOR over gates splits along any predicate (xs_split).
    tx, dl_tx, it_xor, tz, it_tz, xT, xs_it, xs_split, nc_xT_ne
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod3GatesAll
namespace LibAccFacetLin
set_option autoImplicit false
open LibAccDelta3 (T3 dl it it_succ nc)
open LibAccSubXorTop (xsF)

/-- Componentwise xor of tables. -/
def tx (s t : T3) : T3 := ⟨xor s.a t.a, xor s.b t.b, xor s.c t.c⟩

theorem dl_tx (s t : T3) : dl (tx s t) = tx (dl s) (dl t) := by
  cases s with
  | mk a b c => cases t with
    | mk d e f => cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem it_xor : ∀ (d : Nat) (s t : T3), it d (tx s t) = tx (it d s) (it d t)
  | 0, _, _ => rfl
  | d + 1, s, t => by
    rw [it_succ, it_succ, it_succ, it_xor d s t, dl_tx]

/-- The zero table. -/
def tz : T3 := ⟨false, false, false⟩

theorem it_tz : ∀ d, it d tz = tz
  | 0 => rfl
  | d + 1 => by rw [it_succ, it_tz d]; rfl

/-- XOR of the tables of the gates g < r with p g. -/
def xT (p : Nat → Bool) (t : Nat → T3) : Nat → T3
  | 0 => tz
  | r + 1 => cond (p r) (tx (xT p t r) (t r)) (xT p t r)

/-- **XOR over the gates with p of their top coefficients = top coefficient of the XOR table.** -/
theorem xs_it (p : Nat → Bool) (t : Nat → T3) (d : Nat) (x : Nat → Bool) : ∀ r,
    xsF (fun g _ => cond (p g) (it d (t g)).a false) r x = (it d (xT p t r)).a
  | 0 => by show false = (it d tz).a; rw [it_tz]; rfl
  | r + 1 => by
    show xor (xsF (fun g _ => cond (p g) (it d (t g)).a false) r x) (cond (p r) (it d (t r)).a false)
      = (it d (cond (p r) (tx (xT p t r) (t r)) (xT p t r))).a
    rw [xs_it p t d x r]
    cases p r
    · show xor (it d (xT p t r)).a false = (it d (xT p t r)).a
      generalize (it d (xT p t r)).a = b
      cases b <;> rfl
    · show _ = (it d (tx (xT p t r) (t r))).a
      rw [it_xor]; rfl

/-- **An XOR over gates splits along a predicate q.** -/
theorem xs_split (A : Nat → Bool) (q : Nat → Bool) (x : Nat → Bool) : ∀ r,
    xsF (fun g _ => A g) r x
      = xor (xsF (fun g _ => cond (q g) (A g) false) r x) (xsF (fun g _ => cond (q g) false (A g)) r x)
  | 0 => rfl
  | r + 1 => by
    show xor (xsF (fun g _ => A g) r x) (A r) = xor (xor (xsF _ r x) (cond (q r) (A r) false)) (xor (xsF _ r x) (cond (q r) false (A r)))
    rw [xs_split A q x r]
    cases q r <;> cases A r <;> cases xsF (fun g _ => cond (q g) (A g) false) r x <;>
      cases xsF (fun g _ => cond (q g) false (A g)) r x <;> rfl

theorem xT_none (p : Nat → Bool) (t : Nat → T3) : ∀ r, (∀ g, g < r → p g = false) → xT p t r = tz
  | 0, _ => rfl
  | r + 1, h => by
    show cond (p r) _ (xT p t r) = tz
    rw [h r (Nat.lt_succ_self r), xT_none p t r (fun g hg => h g (Nat.lt_succ_of_lt hg))]; rfl

/-- **A non-constant XOR table needs some gate with p.** -/
theorem nc_xT_ne (p : Nat → Bool) (t : Nat → T3) (r : Nat) (h : nc (xT p t r) = true) :
    LibAccOneFacet.exB p r = true := by
  cases e : LibAccOneFacet.exB p r
  · rw [xT_none p t r (LibAccOneFacet.exB_f p r e)] at h; exact Bool.noConfusion h
  · rfl

end LibAccFacetLin

#print axioms LibAccFacetLin.dl_tx
#print axioms LibAccFacetLin.it_xor
#print axioms LibAccFacetLin.it_tz
#print axioms LibAccFacetLin.xs_it
#print axioms LibAccFacetLin.xs_split
#print axioms LibAccFacetLin.xT_none
#print axioms LibAccFacetLin.nc_xT_ne

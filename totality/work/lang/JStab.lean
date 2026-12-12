/-
  lang/JStab — T51 / G4 (b1) at all n, (sw2c) first half: **for M = O(g, h) + O(0, k) ⊆ O² closed under
  j·(x, y) = (−ȳ, x̄) (witnesses −h̄ = c g, ḡ − c h = k e, −k̄ = c′ g), the Hermitian coefficients are multiples of g k:
    N g + N h = (g k) e,   h̄ k = −c (g k),   N k = −c′ (g k)**,
  so if g k = m is a rational integer, then m divides a = N g + N h, b = h̄ k and c = N k.
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.HermRed

namespace JStab

open Euc11 (en)
open HermRed (ml cj)

def neg (z : Int × Int) : Int × Int := (-z.1, -z.2)
def sub (x y : Int × Int) : Int × Int := (x.1 - y.1, x.2 - y.2)

theorem h_of (h c g : Int × Int) (h1 : cj h = neg (ml c g)) : h = cj (neg (ml c g)) := by
  rw [← h1]
  exact (HermRed.cj_cj h).symm

/-- N g + N h = (g k) e. -/
theorem a_eq (g h k c e : Int × Int) (h1 : cj h = neg (ml c g)) (h2 : sub (cj g) (ml c h) = ml k e) :
    ((en g + en h : Int), (0 : Int)) = ml (ml g k) e := by
  have t : ml g (sub (cj g) (ml c h)) = ((en g + en h : Int), (0 : Int)) := by
    rw [h_of h c g h1]
    exact Prod.ext (show (g.1) * (((g.1) + (g.2)) - ((c.1) * ((-((c.1) * (g.1) - 3 * ((c.2) * (g.2)))) + (-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) - 3 * ((c.2) * (-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2))))))) - 3 * ((g.2) * ((-(g.2)) - ((c.1) * (-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) + (c.2) * ((-((c.1) * (g.1) - 3 * ((c.2) * (g.2)))) + (-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) + (c.2) * (-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2))))))) = ((g.1) * (g.1) + (g.1) * (g.2) + 3 * ((g.2) * (g.2))) + (((-((c.1) * (g.1) - 3 * ((c.2) * (g.2)))) + (-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) * ((-((c.1) * (g.1) - 3 * ((c.2) * (g.2)))) + (-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) + ((-((c.1) * (g.1) - 3 * ((c.2) * (g.2)))) + (-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) * (-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) + 3 * ((-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) * (-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))))) by lib_int) (show (g.1) * ((-(g.2)) - ((c.1) * (-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) + (c.2) * ((-((c.1) * (g.1) - 3 * ((c.2) * (g.2)))) + (-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) + (c.2) * (-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))))) + (g.2) * (((g.1) + (g.2)) - ((c.1) * ((-((c.1) * (g.1) - 3 * ((c.2) * (g.2)))) + (-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) - 3 * ((c.2) * (-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2))))))) + (g.2) * ((-(g.2)) - ((c.1) * (-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) + (c.2) * ((-((c.1) * (g.1) - 3 * ((c.2) * (g.2)))) + (-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))) + (c.2) * (-(-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2)))))) = 0 by lib_int)
  rw [← t, h2]
  exact Prod.ext (show (g.1) * ((k.1) * (e.1) - 3 * ((k.2) * (e.2))) - 3 * ((g.2) * ((k.1) * (e.2) + (k.2) * (e.1) + (k.2) * (e.2))) = ((g.1) * (k.1) - 3 * ((g.2) * (k.2))) * (e.1) - 3 * (((g.1) * (k.2) + (g.2) * (k.1) + (g.2) * (k.2)) * (e.2)) by lib_int) (show (g.1) * ((k.1) * (e.2) + (k.2) * (e.1) + (k.2) * (e.2)) + (g.2) * ((k.1) * (e.1) - 3 * ((k.2) * (e.2))) + (g.2) * ((k.1) * (e.2) + (k.2) * (e.1) + (k.2) * (e.2)) = ((g.1) * (k.1) - 3 * ((g.2) * (k.2))) * (e.2) + ((g.1) * (k.2) + (g.2) * (k.1) + (g.2) * (k.2)) * (e.1) + ((g.1) * (k.2) + (g.2) * (k.1) + (g.2) * (k.2)) * (e.2) by lib_int)

/-- h̄ k = −c (g k). -/
theorem b_eq (g h k c : Int × Int) (h1 : cj h = neg (ml c g)) : ml (cj h) k = neg (ml c (ml g k)) := by
  rw [h1]
  exact Prod.ext (show (-((c.1) * (g.1) - 3 * ((c.2) * (g.2)))) * (k.1) - 3 * ((-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2))) * (k.2)) = -((c.1) * ((g.1) * (k.1) - 3 * ((g.2) * (k.2))) - 3 * ((c.2) * ((g.1) * (k.2) + (g.2) * (k.1) + (g.2) * (k.2)))) by lib_int) (show (-((c.1) * (g.1) - 3 * ((c.2) * (g.2)))) * (k.2) + (-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2))) * (k.1) + (-((c.1) * (g.2) + (c.2) * (g.1) + (c.2) * (g.2))) * (k.2) = -((c.1) * ((g.1) * (k.2) + (g.2) * (k.1) + (g.2) * (k.2)) + (c.2) * ((g.1) * (k.1) - 3 * ((g.2) * (k.2))) + (c.2) * ((g.1) * (k.2) + (g.2) * (k.1) + (g.2) * (k.2))) by lib_int)

/-- N k = −c′ (g k). -/
theorem c_eq (g k c' : Int × Int) (h3 : cj k = neg (ml c' g)) : ((en k : Int), (0 : Int)) = neg (ml c' (ml g k)) := by
  have t : ml k (cj k) = ((en k : Int), (0 : Int)) := by
    exact Prod.ext (show (k.1) * ((k.1) + (k.2)) - 3 * ((k.2) * (-(k.2))) = (k.1) * (k.1) + (k.1) * (k.2) + 3 * ((k.2) * (k.2)) by lib_int) (show (k.1) * (-(k.2)) + (k.2) * ((k.1) + (k.2)) + (k.2) * (-(k.2)) = 0 by lib_int)
  rw [← t, h3]
  exact Prod.ext (show (k.1) * (-((c'.1) * (g.1) - 3 * ((c'.2) * (g.2)))) - 3 * ((k.2) * (-((c'.1) * (g.2) + (c'.2) * (g.1) + (c'.2) * (g.2)))) = -((c'.1) * ((g.1) * (k.1) - 3 * ((g.2) * (k.2))) - 3 * ((c'.2) * ((g.1) * (k.2) + (g.2) * (k.1) + (g.2) * (k.2)))) by lib_int) (show (k.1) * (-((c'.1) * (g.2) + (c'.2) * (g.1) + (c'.2) * (g.2))) + (k.2) * (-((c'.1) * (g.1) - 3 * ((c'.2) * (g.2)))) + (k.2) * (-((c'.1) * (g.2) + (c'.2) * (g.1) + (c'.2) * (g.2))) = -((c'.1) * ((g.1) * (k.2) + (g.2) * (k.1) + (g.2) * (k.2)) + (c'.2) * ((g.1) * (k.1) - 3 * ((g.2) * (k.2))) + (c'.2) * ((g.1) * (k.2) + (g.2) * (k.1) + (g.2) * (k.2))) by lib_int)

/-- **with g k = m ∈ ℤ: m | a, m | b (both coordinates), m | N k.** -/
theorem div_m (g h k c e c' : Int × Int) (m : Int) (h1 : cj h = neg (ml c g)) (h2 : sub (cj g) (ml c h) = ml k e)
    (h3 : cj k = neg (ml c' g)) (hm : ml g k = (m, 0)) :
    en g + en h = m * e.1 ∧ (ml (cj h) k).1 = m * (-c.1) ∧ (ml (cj h) k).2 = m * (-c.2) ∧ en k = m * (-c'.1) := by
  have ha := a_eq g h k c e h1 h2
  have hb := b_eq g h k c h1
  have hc := c_eq g k c' h3
  rw [hm] at ha hb hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t : en g + en h = m * e.1 - 3 * (0 * e.2) := congrArg Prod.fst ha
    exact t.trans (by lib_int)
  · have t : (ml (cj h) k).1 = -(c.1 * m - 3 * (c.2 * 0)) := congrArg Prod.fst hb
    exact t.trans (by lib_int)
  · have t : (ml (cj h) k).2 = -(c.1 * 0 + c.2 * m + c.2 * 0) := congrArg Prod.snd hb
    exact t.trans (by lib_int)
  · have t : en k = -(c'.1 * m - 3 * (c'.2 * 0)) := congrArg Prod.fst hc
    exact t.trans (by lib_int)

end JStab

#print axioms JStab.neg
#print axioms JStab.sub
#print axioms JStab.h_of
#print axioms JStab.a_eq
#print axioms JStab.b_eq
#print axioms JStab.c_eq
#print axioms JStab.div_m

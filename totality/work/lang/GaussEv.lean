/-
  lang/GaussEv — evaluation of integer polynomials at i (x ↦ i ∈ ℤ[i] = ℤ × ℤ), a ring map that kills x² + 1
  (tool P1b3: arithmetic in ℚ(i) = ℚ[x]/(x² + 1)).
    gadd, gmul, imul     addition, multiplication, multiplication by i on pairs (a, b) = a + b i
    ev p                 Horner: ev [] = 0, ev (c :: p) = c + i ev p
    ev_congr             equal coefficients ⇒ equal values (trailing zeros do not matter)
    ev_addZ, ev_scZ, ev_mulZ   ev is additive, ℤ-linear, multiplicative
    ev_fI                ev (x² + 1) = 0
    ev_dvd               p = q (x² + 1) coefficientwise ⇒ ev p = 0
    ev_two               p with no coefficients from 2 on: ev p = (cf p 0, cf p 1)
  Lean 4 core plus lang/ZPDeg3 (fI); proofs by hand, no axioms.
-/
import lang.ZPDeg3

namespace GaussEv

open NumField ZPDeg ZPDeg3

abbrev G := Int × Int

def gadd (u v : G) : G := (u.1 + v.1, u.2 + v.2)
def gmul (u v : G) : G := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
def imul (u : G) : G := (-u.2, u.1)

def ev : ZP → G
  | [] => (0, 0)
  | c :: p => gadd (c, 0) (imul (ev p))

theorem pair_eq {a b c d : Int} (h1 : a = c) (h2 : b = d) : ((a, b) : G) = (c, d) := by rw [h1, h2]

/-- ev of a polynomial with all coefficients 0 is 0. -/
theorem ev_zero : ∀ p : ZP, (∀ i, cf p i = 0) → ev p = (0, 0)
  | [], _ => rfl
  | c :: p, h => by
    have hc : c = 0 := h 0
    have ih := ev_zero p (fun i => h (i + 1))
    show ((c + -(ev p).2, 0 + (ev p).1) : G) = (0, 0)
    rw [ih, hc]
    show (((0 : Int) + -(0 : Int), (0 : Int) + 0) : G) = (0, 0)
    exact pair_eq (by lib_int) (by lib_int)

theorem ev_congr : ∀ p q : ZP, (∀ i, cf p i = cf q i) → ev p = ev q
  | [], q, h => (ev_zero q (fun i => ((h i).symm.trans (cf_nil i)))).symm
  | c :: p, [], h => ev_zero (c :: p) (fun i => (h i).trans (cf_nil i))
  | c :: p, d :: q, h => by
    have hc : c = d := h 0
    have ih := ev_congr p q (fun i => h (i + 1))
    show ((c + -(ev p).2, 0 + (ev p).1) : G) = (d + -(ev q).2, 0 + (ev q).1)
    rw [ih, hc]

theorem ev_addZ : ∀ p q : ZP, ev (addZ p q) = gadd (ev p) (ev q)
  | [], q => by
    show ev q = (((0 : Int) + (ev q).1, (0 : Int) + (ev q).2) : G)
    show ((ev q).1, (ev q).2) = (((0 : Int) + (ev q).1, (0 : Int) + (ev q).2) : G)
    exact pair_eq (by lib_int) (by lib_int)
  | c :: p, [] => by
    show ev (c :: p) = ((ev (c :: p)).1 + 0, (ev (c :: p)).2 + 0)
    show ((ev (c :: p)).1, (ev (c :: p)).2) = (((ev (c :: p)).1 + 0, (ev (c :: p)).2 + 0) : G)
    exact pair_eq (by lib_int) (by lib_int)
  | c :: p, d :: q => by
    show (((c + d) + -(ev (addZ p q)).2, 0 + (ev (addZ p q)).1) : G)
      = ((c + -(ev p).2) + (d + -(ev q).2), (0 + (ev p).1) + (0 + (ev q).1))
    rw [ev_addZ p q]
    show (((c + d) + -((ev p).2 + (ev q).2), 0 + ((ev p).1 + (ev q).1)) : G)
      = ((c + -(ev p).2) + (d + -(ev q).2), (0 + (ev p).1) + (0 + (ev q).1))
    exact pair_eq (by lib_int) (by lib_int)

theorem ev_scZ (k : Int) : ∀ p : ZP, ev (scZ k p) = (k * (ev p).1, k * (ev p).2)
  | [] => by
    show ((0 : Int), (0 : Int)) = (k * 0, k * 0)
    exact pair_eq (by lib_int) (by lib_int)
  | c :: p => by
    show ((k * c + -(ev (scZ k p)).2, 0 + (ev (scZ k p)).1) : G)
      = (k * (c + -(ev p).2), k * (0 + (ev p).1))
    rw [ev_scZ k p]
    show ((k * c + -(k * (ev p).2), 0 + k * (ev p).1) : G) = (k * (c + -(ev p).2), k * (0 + (ev p).1))
    exact pair_eq (by lib_int) (by lib_int)

theorem ev_mulZ (q : ZP) : ∀ p : ZP, ev (mulZ p q) = gmul (ev p) (ev q)
  | [] => by
    show ((0 : Int), (0 : Int)) = ((0 : Int) * (ev q).1 - 0 * (ev q).2, (0 : Int) * (ev q).2 + 0 * (ev q).1)
    exact pair_eq (by lib_int) (by lib_int)
  | c :: p => by
    show ev (addZ (scZ c q) (0 :: mulZ p q)) = _
    rw [ev_addZ, ev_scZ]
    show ((c * (ev q).1 + ((0 : Int) + -(ev (mulZ p q)).2), c * (ev q).2 + ((0 : Int) + (ev (mulZ p q)).1)) : G)
      = ((c + -(ev p).2) * (ev q).1 - (0 + (ev p).1) * (ev q).2, (c + -(ev p).2) * (ev q).2 + (0 + (ev p).1) * (ev q).1)
    rw [ev_mulZ q p]
    show ((c * (ev q).1 + ((0 : Int) + -((ev p).1 * (ev q).2 + (ev p).2 * (ev q).1)),
        c * (ev q).2 + ((0 : Int) + ((ev p).1 * (ev q).1 - (ev p).2 * (ev q).2))) : G)
      = ((c + -(ev p).2) * (ev q).1 - (0 + (ev p).1) * (ev q).2, (c + -(ev p).2) * (ev q).2 + (0 + (ev p).1) * (ev q).1)
    exact pair_eq (by lib_int) (by lib_int)

theorem ev_fI : ev fI = (0, 0) := rfl

/-- **multiples of x² + 1 evaluate to 0**. -/
theorem ev_dvd (p q : ZP) (h : ∀ i, cf p i = cf (mulZ q fI) i) : ev p = (0, 0) := by
  rw [ev_congr p (mulZ q fI) h, ev_mulZ, ev_fI]
  show (((ev q).1 * 0 - (ev q).2 * 0, (ev q).1 * 0 + (ev q).2 * 0) : G) = (0, 0)
  exact pair_eq (by lib_int) (by lib_int)

/-- a polynomial with no coefficients from 2 on: ev p = (cf p 0, cf p 1). -/
theorem ev_two (p : ZP) (h : ∀ i, cf p (i + 2) = 0) : ev p = (cf p 0, cf p 1) := by
  have e : ev p = ev [cf p 0, cf p 1] := ev_congr p [cf p 0, cf p 1] (fun i => by
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => exact (h i).trans (cf_nil i).symm)
  rw [e]
  show ((cf p 0 + -((0 : Int) + 0), (0 : Int) + (cf p 1 + -(0 : Int))) : G) = (cf p 0, cf p 1)
  exact pair_eq (by lib_int) (by lib_int)

end GaussEv

#print axioms GaussEv.gadd
#print axioms GaussEv.gmul
#print axioms GaussEv.imul
#print axioms GaussEv.ev
#print axioms GaussEv.pair_eq
#print axioms GaussEv.ev_zero
#print axioms GaussEv.ev_congr
#print axioms GaussEv.ev_addZ
#print axioms GaussEv.ev_scZ
#print axioms GaussEv.ev_mulZ
#print axioms GaussEv.ev_fI
#print axioms GaussEv.ev_dvd
#print axioms GaussEv.ev_two

/-
  lang/KronTrunc — a monic integer factor of degree d as a list of length d + 1, and the candidate g ++ [1] read off
  an interpolant (Kronecker's factorisation over ℤ, TowerExists step T4, number-field route, step K6c-2).
  For g vanishing above d with top coefficient 1 (lang/ZPDeg2.monic_top): g.take (d + 1) has length ≤ d + 1 and
  the same coefficients as g; and any c with the coefficients of g has c.take d of length d with
  c.take d ++ [1] coefficientwise equal to g.
    cf_app_lt, cf_app_eq, cf_app_hi     the coefficients of t ++ [a]
    trunc                               PEq (g.take (d + 1)) g and its length is ≤ d + 1
    take_app                            PEq c g ⇒ (c.take d).length = d ∧ PEq (c.take d ++ [1]) g
    monic_van                           Monic g, degZ g = d ⇒ VanAbove g d ∧ cf g d = 1
  Lean 4 core plus lang/ZPRed3 and lang/KronNodes2; proofs by hand, no axioms.
-/
import lang.ZPRed3
import lang.KronNodes2

namespace KronTrunc

open NumField (ZP cf PEq Monic degZ)
open ZPDeg (VanAbove cf_nil)
open ZPDeg2 (tri cf_len zero_ne_one' monic_top)
open ZPRed (cf_take_low cf_take_high)
open ZPRed2 (split)

theorem cf_app_lt : ∀ (t : ZP) (a : Int) (i : Nat), i < t.length → cf (t ++ [a]) i = cf t i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: t, a, i + 1, h => cf_app_lt t a i (Nat.lt_of_succ_lt_succ h)

theorem cf_app_eq : ∀ (t : ZP) (a : Int), cf (t ++ [a]) t.length = a
  | [], _ => rfl
  | _ :: t, a => cf_app_eq t a

theorem cf_app_hi : ∀ (t : ZP) (a : Int) (j : Nat), cf (t ++ [a]) (j + (t.length + 1)) = 0
  | [], _, j => cf_nil j
  | _ :: t, a, j => cf_app_hi t a j

/-- g truncated to d + 1 coefficients is g, when g vanishes above d. -/
theorem trunc (g : ZP) (d : Nat) (hv : VanAbove g d) : PEq (g.take (d + 1)) g ∧ (g.take (d + 1)).length ≤ d + 1 :=
  ⟨fun i => match split i (d + 1) with
    | Or.inl h => cf_take_low g (d + 1) i h
    | Or.inr ⟨j, hj⟩ => by
      rw [hj, cf_take_high g (d + 1) j, hv j],
   ZPRed3.len_take g (d + 1)⟩

/-- **the candidate**: c with the coefficients of g gives c.take d ++ [1] = g coefficientwise. -/
theorem take_app (g c : ZP) (d : Nat) (hv : VanAbove g d) (h1 : cf g d = 1) (hc : PEq c g) :
    (c.take d).length = d ∧ PEq (c.take d ++ [1]) g := by
  have hle : d + 1 ≤ c.length := match split d c.length with
    | Or.inl h => h
    | Or.inr ⟨j, hj⟩ => by
      have z : cf c d = 0 := by rw [hj]; exact cf_len c j
      rw [hc d, h1] at z
      exact absurd z.symm zero_ne_one'
  have hl : (c.take d).length = d := KronNodes2.len_take_of d c (Nat.le_of_succ_le hle)
  refine ⟨hl, fun i => ?_⟩
  match tri i d with
  | Or.inl e =>
    have t := cf_app_eq (c.take d) 1
    rw [hl] at t
    rw [e, t, h1]
  | Or.inr (Or.inl ⟨k, e⟩) =>
    have hi : i < d := by rw [e]; exact Nat.le_add_left (i + 1) k
    rw [cf_app_lt (c.take d) 1 i (by rw [hl]; exact hi), cf_take_low c d i hi, hc i]
  | Or.inr (Or.inr ⟨k, e⟩) =>
    have t := cf_app_hi (c.take d) 1 k
    rw [hl] at t
    rw [e, t, hv k]

/-- a monic g of degree d vanishes above d and has coefficient 1 at d. -/
theorem monic_van (g : ZP) (d : Nat) (hg : Monic g) (hd : degZ g = d) : VanAbove g d ∧ cf g d = 1 := by
  have t := monic_top g hg
  rw [hd] at t
  exact t

end KronTrunc

#print axioms KronTrunc.cf_app_lt
#print axioms KronTrunc.cf_app_eq
#print axioms KronTrunc.cf_app_hi
#print axioms KronTrunc.trunc
#print axioms KronTrunc.take_app
#print axioms KronTrunc.monic_van

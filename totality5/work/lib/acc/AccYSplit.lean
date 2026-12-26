/-
  lib/acc/AccYSplit.lean — T46 shared library, P vs NP cell 5' (round 225, route (ii): Smolensky over F_3): the
  parity split. With par x = Π y_i (the ±1 parity) and y^2 = 1, every monomial y_T equals par · y_{T^c}. Hence, when
  k + 1 ≤ a + b (degree bounds shifted by one: DegZ k 0 p means p = 0, DegZ k (d + 1) p means degree ≤ d), every
  function g on {0,1}^k is A + par · B modulo 3 with DegZ a A and DegZ b B (split). For a parity approximation P of
  degree d this gives every function on the agreement set as a polynomial of degree about k/2 + d — the dimension
  step of Smolensky's theorem.
    parL, DegZ, degZ_zr, degZ_pair, split
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYDeg

namespace LibAccYSplit
open LibAccModOrQ LibAccYBasis LibAccYDeg

/-- the ±1 parity of a bit list. -/
def parL : List Bool → Int
  | [] => 1
  | b :: x => yv b * parL x

/-- degree bound shifted by one: 0 means the zero polynomial. -/
def DegZ (k : Nat) : Nat → YP k → Prop
  | 0, p => Zr k p
  | d + 1, p => Deg k d p

theorem degZ_zr (k : Nat) (p : YP k) (h : Zr k p) : ∀ d, DegZ k d p
  | 0 => h
  | d + 1 => zr_deg k d p h

theorem degZ_pair (k : Nat) (p : YP (k + 1)) : ∀ d, DegZ k d p.1 → DegZ k (d - 1) p.2 → DegZ (k + 1) d p
  | 0, h1, h2 => ⟨h1, h2⟩
  | 1, h1, h2 => ⟨h1, h2⟩
  | _ + 2, h1, h2 => ⟨h1, h2⟩

/-- **Parity split modulo 3.** -/
theorem split : ∀ (k a b : Nat), k + 1 ≤ a + b → ∀ g : List Bool → Int, ∃ A B : YP k, DegZ k a A ∧ DegZ k b B ∧
    ∀ x : List Bool, x.length = k → Cong (evL k A x + parL x * evL k B x) (g x)
  | 0, 0, 0, h, _ => absurd h (Nat.not_succ_le_zero 0)
  | 0, a + 1, _, _, g => ⟨g [], (0 : Int), trivial, degZ_zr 0 (0 : Int) rfl _, fun x hx => by
      match x, hx with
      | [], _ => exact ⟨0, by show g [] + 1 * 0 - g [] = 3 * 0; lib_int⟩⟩
  | 0, 0, b + 1, _, g => ⟨(0 : Int), g [], rfl, trivial, fun x hx => by
      match x, hx with
      | [], _ => exact ⟨0, by show 0 + 1 * g [] - g [] = 3 * 0; lib_int⟩⟩
  | k + 1, a, b, h, g => by
    have hu : k + 1 ≤ a + (b - 1) := by
      match b, h with
      | 0, h => exact Nat.le_trans (Nat.le_succ _) h
      | b' + 1, h => exact Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.le_of_eq (Nat.add_succ a b')))
    have hv : k + 1 ≤ (a - 1) + b := by
      match a, h with
      | 0, h => exact Nat.le_trans (Nat.le_succ _) h
      | a' + 1, h => exact Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.le_of_eq (Nat.succ_add a' b)))
    obtain ⟨Au, Bu, hAu, hBu, cu⟩ := split k a (b - 1) hu (fun x => 2 * (g (false :: x) + g (true :: x)))
    obtain ⟨Av, Bv, hAv, hBv, cv⟩ := split k (a - 1) b hv (fun x => 2 * (g (false :: x) - g (true :: x)))
    refine ⟨(Au, Av), (Bv, Bu), degZ_pair k (Au, Av) a hAu hAv, degZ_pair k (Bv, Bu) b hBv hBu, ?_⟩
    intro x hx
    match x, hx with
    | c :: x', hx =>
      have hl : x'.length = k := Nat.succ.inj hx
      obtain ⟨t1, e1⟩ := cu x' hl
      obtain ⟨t2, e2⟩ := cv x' hl
      show Dv 3 ((evL k Au x' + yv c * evL k Av x') + (yv c * parL x') * (evL k Bv x' + yv c * evL k Bu x') - g (c :: x'))
      have hy := yy c
      generalize evL k Au x' = au at e1 ⊢
      generalize evL k Bu x' = bu at e1 ⊢
      generalize evL k Av x' = av at e2 ⊢
      generalize evL k Bv x' = bv at e2 ⊢
      generalize parL x' = q at e1 e2 ⊢
      have r : (au + yv c * av) + (yv c * q) * (bv + yv c * bu) =
          (au + q * bu) + yv c * (av + q * bv) + (yv c * yv c - 1) * (q * bu) := by
        generalize yv c = v; lib_int
      rw [r, hy]
      have e1' : au + q * bu = 2 * (g (false :: x') + g (true :: x')) + 3 * t1 := by
        rw [← e1]; generalize au + q * bu = s; lib_int
      have e2' : av + q * bv = 2 * (g (false :: x') - g (true :: x')) + 3 * t2 := by
        rw [← e2]; generalize av + q * bv = s; lib_int
      rw [e1', e2']
      match c with
      | false =>
        refine ⟨g (false :: x') + t1 + t2, ?_⟩
        show 2 * (g (false :: x') + g (true :: x')) + 3 * t1 + 1 * (2 * (g (false :: x') - g (true :: x')) + 3 * t2) +
          (1 - 1) * (q * bu) - g (false :: x') = 3 * (g (false :: x') + t1 + t2)
        generalize g (false :: x') = g0; generalize g (true :: x') = g1; lib_int
      | true =>
        refine ⟨g (true :: x') + t1 - t2, ?_⟩
        show 2 * (g (false :: x') + g (true :: x')) + 3 * t1 + -1 * (2 * (g (false :: x') - g (true :: x')) + 3 * t2) +
          (1 - 1) * (q * bu) - g (true :: x') = 3 * (g (true :: x') + t1 - t2)
        generalize g (false :: x') = g0; generalize g (true :: x') = g1; lib_int

end LibAccYSplit

#print axioms LibAccYSplit.degZ_zr
#print axioms LibAccYSplit.degZ_pair
#print axioms LibAccYSplit.split

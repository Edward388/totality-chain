/-
  lib/acc/AccSplitP.lean — T46 shared library, P vs NP cell 5' (round 258, route (ii) for a general prime p: Smolensky
  counting modulo p): the parity split modulo an odd p = 2h − 1, the p-analogue of AccYSplit.split. With the ±1 parity
  par and y² = 1, when k + 1 ≤ a + b every function g on {0,1}^k is A + par · B modulo p with DegZ a A and DegZ b B
  (splitP), using 2h ≡ 1 (mod p) in place of 2·2 ≡ 1 (mod 3).
    splitP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccResidP
import lib.acc.AccYSplit

namespace LibAccSplitP
open LibAccModOrQ LibAccYBasis LibAccYDeg LibAccYSplit LibAccFpDeg

/-- **Parity split modulo p = 2h − 1.** -/
theorem splitP (hO : Int) : ∀ (k a b : Nat), k + 1 ≤ a + b → ∀ g : List Bool → Int, ∃ A B : YP k, DegZ k a A ∧ DegZ k b B ∧
    ∀ x : List Bool, x.length = k → CongM (2 * hO - 1) (evL k A x + parL x * evL k B x) (g x)
  | 0, 0, 0, h, _ => absurd h (Nat.not_succ_le_zero 0)
  | 0, a + 1, _, _, g => ⟨g [], (0 : Int), trivial, degZ_zr 0 (0 : Int) rfl _, fun x hx => by
      match x, hx with
      | [], _ => exact ⟨0, by show g [] + 1 * 0 - g [] = (2 * hO - 1) * 0; lib_int⟩⟩
  | 0, 0, b + 1, _, g => ⟨(0 : Int), g [], rfl, trivial, fun x hx => by
      match x, hx with
      | [], _ => exact ⟨0, by show 0 + 1 * g [] - g [] = (2 * hO - 1) * 0; lib_int⟩⟩
  | k + 1, a, b, h, g => by
    have hu : k + 1 ≤ a + (b - 1) := by
      match b, h with
      | 0, h => exact Nat.le_trans (Nat.le_succ _) h
      | b' + 1, h => exact Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.le_of_eq (Nat.add_succ a b')))
    have hv : k + 1 ≤ (a - 1) + b := by
      match a, h with
      | 0, h => exact Nat.le_trans (Nat.le_succ _) h
      | a' + 1, h => exact Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.le_of_eq (Nat.succ_add a' b)))
    obtain ⟨Au, Bu, hAu, hBu, cu⟩ := splitP hO k a (b - 1) hu (fun x => hO * (g (false :: x) + g (true :: x)))
    obtain ⟨Av, Bv, hAv, hBv, cv⟩ := splitP hO k (a - 1) b hv (fun x => hO * (g (false :: x) - g (true :: x)))
    refine ⟨(Au, Av), (Bv, Bu), degZ_pair k (Au, Av) a hAu hAv, degZ_pair k (Bv, Bu) b hBv hBu, ?_⟩
    intro x hx
    match x, hx with
    | c :: x', hx =>
      have hl : x'.length = k := Nat.succ.inj hx
      obtain ⟨t1, e1⟩ := cu x' hl
      obtain ⟨t2, e2⟩ := cv x' hl
      show ∃ t, ((evL k Au x' + yv c * evL k Av x') + (yv c * parL x') * (evL k Bv x' + yv c * evL k Bu x') - g (c :: x')) = (2 * hO - 1) * t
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
      have e1' : au + q * bu = hO * (g (false :: x') + g (true :: x')) + (2 * hO - 1) * t1 := by
        rw [← e1]; generalize au + q * bu = s; lib_int
      have e2' : av + q * bv = hO * (g (false :: x') - g (true :: x')) + (2 * hO - 1) * t2 := by
        rw [← e2]; generalize av + q * bv = s; lib_int
      rw [e1', e2']
      match c with
      | false =>
        refine ⟨g (false :: x') + t1 + t2, ?_⟩
        show hO * (g (false :: x') + g (true :: x')) + (2 * hO - 1) * t1 + 1 * (hO * (g (false :: x') - g (true :: x')) + (2 * hO - 1) * t2) +
          (1 - 1) * (q * bu) - g (false :: x') = (2 * hO - 1) * (g (false :: x') + t1 + t2)
        generalize g (false :: x') = g0; generalize g (true :: x') = g1; generalize hO = H; lib_int
      | true =>
        refine ⟨g (true :: x') + t1 - t2, ?_⟩
        show hO * (g (false :: x') + g (true :: x')) + (2 * hO - 1) * t1 + -1 * (hO * (g (false :: x') - g (true :: x')) + (2 * hO - 1) * t2) +
          (1 - 1) * (q * bu) - g (true :: x') = (2 * hO - 1) * (g (true :: x') + t1 - t2)
        generalize g (false :: x') = g0; generalize g (true :: x') = g1; generalize hO = H; lib_int

end LibAccSplitP

#print axioms LibAccSplitP.splitP

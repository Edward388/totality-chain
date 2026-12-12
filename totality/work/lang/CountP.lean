/-
  lang/CountP — T51 / G4 (b1) at all n, (sw1b (iii)) C(p) = p − χ(−11): over 𝔽_p (p = 2m + 3, 11 ≠ 0 in 𝔽_p),
  **#{(x, y) : x² + x y + 3 y² = −1} = p − χ(−11)**.
    4 (x² + x y + 3 y²) = (2x + y)² + 11 y², so for fixed y the x-count is #{u : u² = −4 − 11 y²} = 1 + χ(−4 − 11 y²)
    (u = 2x + y: ConicSum.shift_sum, Jacobsthal.reindex_mul, RootCount.count), and
    −4 − 11 y² = (−11)(y² − e), e = −4 · 11⁻¹ ≠ 0, Σ_y χ(y² − e) = −1 (SW1Conic2.nonres / at_res).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.SW1Conic2
import lang.RootCount

namespace CountP

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum SW1Conic

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

def two : Zp (2 * m + 1 + 1) := (𝔽).add (𝔽).one (𝔽).one
def four : Zp (2 * m + 1 + 1) := (𝔽).mul (two m) (two m)
def eleven : Zp (2 * m + 1 + 1) := (𝔽).add ((𝔽).mul (four m) ((𝔽).add (𝔽).one (two m))) ((𝔽).neg (𝔽).one)

def e0 : Zp (2 * m + 1 + 1) := (𝔽).mul ((𝔽).mul (four m) ((𝔽).neg (𝔽).one)) (iv m (eleven m))

/-- The norm form x² + x y + 3 y² of O = ℤ[(1 + √−11)/2] over 𝔽_p. -/
def N2 (x y : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) :=
  (𝔽).add ((𝔽).add ((𝔽).mul x x) ((𝔽).mul x y)) ((𝔽).mul ((𝔽).add (𝔽).one (two m)) ((𝔽).mul y y))

theorem two_nz (_hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : two m ≠ (𝔽).zero := fun h11 => by
  apply ne_pm m
  calc (𝔽).neg (𝔽).one = (𝔽).add ((𝔽).neg (𝔽).one) (𝔽).zero := by lib_ring
    _ = (𝔽).add ((𝔽).neg (𝔽).one) ((𝔽).add (𝔽).one (𝔽).one) := by rw [← h11]; all_goals rfl
    _ = (𝔽).one := by lib_ring

theorem four_nz (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : four m ≠ (𝔽).zero := fun h => by
  cases nozd (2 * m + 1) hpr _ _ h with
  | inl h2 => exact two_nz m hpr h2
  | inr h2 => exact two_nz m hpr h2

theorem mul_inj (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c a b : Zp (2 * m + 1 + 1))
    (hc : c ≠ (𝔽).zero) (h : (𝔽).mul c a = (𝔽).mul c b) : a = b := by
  have h2 : (𝔽).mul c ((𝔽).add a ((𝔽).neg b)) = (𝔽).zero := by
    calc (𝔽).mul c ((𝔽).add a ((𝔽).neg b)) = (𝔽).add ((𝔽).mul c a) ((𝔽).neg ((𝔽).mul c b)) := by lib_ring
      _ = (𝔽).add ((𝔽).mul c b) ((𝔽).neg ((𝔽).mul c b)) := by rw [h]
      _ = (𝔽).zero := by lib_ring
  cases nozd (2 * m + 1) hpr _ _ h2 with
  | inl h1 => exact absurd h1 hc
  | inr h1 =>
    calc a = (𝔽).add ((𝔽).add a ((𝔽).neg b)) b := by lib_ring
      _ = (𝔽).add (𝔽).zero b := by rw [h1]
      _ = b := by lib_ring

theorem delta_scale (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c a b : Zp (2 * m + 1 + 1))
    (hc : c ≠ (𝔽).zero) : delta LibInt.intR ((𝔽).mul c a) ((𝔽).mul c b) = delta LibInt.intR a b := by
  show (if (𝔽).mul c a = (𝔽).mul c b then (1 : Int) else 0) = (if a = b then (1 : Int) else 0)
  by_cases h : a = b
  · rw [h, ite_pos' _ _ rfl, ite_pos' _ _ rfl]
  · rw [ite_neg' _ _ (fun e => h (mul_inj m hpr c a b hc e)), ite_neg' _ _ h]

theorem delta_sub (a b c : Zp (2 * m + 1 + 1)) :
    delta LibInt.intR ((𝔽).add a b) c = delta LibInt.intR a ((𝔽).add c ((𝔽).neg b)) := by
  show (if (𝔽).add a b = c then (1 : Int) else 0) = (if a = (𝔽).add c ((𝔽).neg b) then (1 : Int) else 0)
  by_cases h : (𝔽).add a b = c
  · have h' : a = (𝔽).add c ((𝔽).neg b) := by
      calc a = (𝔽).add ((𝔽).add a b) ((𝔽).neg b) := by lib_ring
        _ = (𝔽).add c ((𝔽).neg b) := by rw [h]
    rw [ite_pos' _ _ h, ite_pos' _ _ h']
  · have h' : a ≠ (𝔽).add c ((𝔽).neg b) := fun e => h (by rw [e]; lib_ring)
    rw [ite_neg' _ _ h, ite_neg' _ _ h']

/-- The y-slice: Σ_x δ(N2 x y, −1) = 1 + χ(−4 − 11 y²). -/
theorem slice (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (y : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun x => delta LibInt.intR (N2 m x y) ((𝔽).neg (𝔽).one)) (L m)
      = 1 + chi m ((𝔽).add ((𝔽).mul (four m) ((𝔽).neg (𝔽).one)) ((𝔽).neg ((𝔽).mul (eleven m) ((𝔽).mul y y)))) := by
  have pt : ∀ x : Zp (2 * m + 1 + 1), delta LibInt.intR (N2 m x y) ((𝔽).neg (𝔽).one)
      = delta LibInt.intR ((𝔽).mul ((𝔽).add ((𝔽).mul (two m) x) y) ((𝔽).add ((𝔽).mul (two m) x) y))
          ((𝔽).add ((𝔽).mul (four m) ((𝔽).neg (𝔽).one)) ((𝔽).neg ((𝔽).mul (eleven m) ((𝔽).mul y y)))) := fun x => by
    rw [← delta_sub, ← delta_scale m hpr (four m) _ _ (four_nz m hpr)]
    unfold N2 eleven four
    rw [show (𝔽).mul ((𝔽).mul (two m) (two m)) ((𝔽).add ((𝔽).add ((𝔽).mul x x) ((𝔽).mul x y)) ((𝔽).mul ((𝔽).add (𝔽).one (two m)) ((𝔽).mul y y)))
        = (𝔽).add ((𝔽).mul ((𝔽).add ((𝔽).mul (two m) x) y) ((𝔽).add ((𝔽).mul (two m) x) y))
            ((𝔽).mul ((𝔽).add ((𝔽).mul ((𝔽).mul (two m) (two m)) ((𝔽).add (𝔽).one (two m))) ((𝔽).neg (𝔽).one)) ((𝔽).mul y y)) by
        unfold two; lib_ring]
  rw [sumK_ext LibInt.intR _ _ pt]
  rw [Jacobsthal.reindex_mul m hpr (two m) (two_nz m hpr) (fun u => delta LibInt.intR ((𝔽).mul ((𝔽).add u y) ((𝔽).add u y))
      ((𝔽).add ((𝔽).mul (four m) ((𝔽).neg (𝔽).one)) ((𝔽).neg ((𝔽).mul (eleven m) ((𝔽).mul y y)))))]
  rw [shift_sum m (fun u => delta LibInt.intR ((𝔽).mul u u)
      ((𝔽).add ((𝔽).mul (four m) ((𝔽).neg (𝔽).one)) ((𝔽).neg ((𝔽).mul (eleven m) ((𝔽).mul y y))))) y]
  exact RootCount.count m hpr _

/-- **C(p) = p − χ(−11).** -/
theorem count (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h11 : eleven m ≠ (𝔽).zero) :
    sumK LibInt.intR (fun y => sumK LibInt.intR (fun x => delta LibInt.intR (N2 m x y) ((𝔽).neg (𝔽).one)) (L m)) (L m)
      = ((2 * m + 1 + 1 + 1 : Nat) : Int) - chi m ((𝔽).neg (eleven m)) := by
  have hiv := iv_mul_self m hpr (eleven m) h11
  have hfac : ∀ y : Zp (2 * m + 1 + 1),
      (𝔽).add ((𝔽).mul (four m) ((𝔽).neg (𝔽).one)) ((𝔽).neg ((𝔽).mul (eleven m) ((𝔽).mul y y)))
        = (𝔽).mul ((𝔽).neg (eleven m)) ((𝔽).add ((𝔽).mul y y) ((𝔽).neg (e0 m))) := fun y => by
    unfold e0
    generalize iv m (eleven m) = w at hiv ⊢
    generalize eleven m = E at hiv ⊢
    generalize four m = F
    calc (𝔽).add ((𝔽).mul F ((𝔽).neg (𝔽).one)) ((𝔽).neg ((𝔽).mul E ((𝔽).mul y y)))
        = (𝔽).add ((𝔽).mul ((𝔽).mul F ((𝔽).neg (𝔽).one)) (𝔽).one) ((𝔽).neg ((𝔽).mul E ((𝔽).mul y y))) := by lib_ring
      _ = (𝔽).add ((𝔽).mul ((𝔽).mul F ((𝔽).neg (𝔽).one)) ((𝔽).mul w E)) ((𝔽).neg ((𝔽).mul E ((𝔽).mul y y))) := by rw [hiv]
      _ = (𝔽).mul ((𝔽).neg E) ((𝔽).add ((𝔽).mul y y) ((𝔽).neg ((𝔽).mul ((𝔽).mul F ((𝔽).neg (𝔽).one)) w))) := by lib_ring
  have he0 : e0 m ≠ (𝔽).zero := fun h0 => by
    apply four_nz m hpr
    have h1 : (𝔽).mul (e0 m) (eleven m) = (𝔽).zero := by rw [h0, DetChain.zero_mul']
    have h2 : (𝔽).mul (e0 m) (eleven m) = (𝔽).neg (four m) := by
      unfold e0
      generalize iv m (eleven m) = w at hiv ⊢
      generalize eleven m = E at hiv ⊢
      generalize four m = F
      calc (𝔽).mul ((𝔽).mul ((𝔽).mul F ((𝔽).neg (𝔽).one)) w) E = (𝔽).mul ((𝔽).mul F ((𝔽).neg (𝔽).one)) ((𝔽).mul w E) := by lib_ring
        _ = (𝔽).mul ((𝔽).mul F ((𝔽).neg (𝔽).one)) (𝔽).one := by rw [hiv]
        _ = (𝔽).neg F := by lib_ring
    have h3 : (𝔽).neg (four m) = (𝔽).zero := h2.symm.trans h1
    calc four m = (𝔽).neg ((𝔽).neg (four m)) := by lib_ring
      _ = (𝔽).neg (𝔽).zero := by rw [h3]
      _ = (𝔽).zero := by lib_ring
  have hV : V m (e0 m) = -1 := by
    cases SW1Conic2.pm m (e0 m) he0 with
    | inl h => exact SW1Conic2.at_res m hpr (e0 m) h
    | inr h => exact SW1Conic2.nonres m hpr (e0 m) he0 h
  have pt : ∀ y : Zp (2 * m + 1 + 1),
      sumK LibInt.intR (fun x => delta LibInt.intR (N2 m x y) ((𝔽).neg (𝔽).one)) (L m)
        = LibInt.intR.add 1 (LibInt.intR.mul (chi m ((𝔽).neg (eleven m))) (chi m ((𝔽).add ((𝔽).mul y y) ((𝔽).neg (e0 m))))) := fun y => by
    rw [slice m hpr y, hfac y, chi_mul m hpr]
    all_goals rfl
  rw [sumK_ext LibInt.intR _ _ pt, sumK_add, ← mul_sumK]
  have ho : sumK LibInt.intR (fun _ => (1 : Int)) (L m) = ((2 * m + 1 + 1 + 1 : Nat) : Int) := ones m _
  have hV' : sumK LibInt.intR (fun y => chi m ((𝔽).add ((𝔽).mul y y) ((𝔽).neg (e0 m)))) (L m) = -1 := hV
  rw [ho, hV']
  show ((2 * m + 1 + 1 + 1 : Nat) : Int) + chi m ((𝔽).neg (eleven m)) * -1 = ((2 * m + 1 + 1 + 1 : Nat) : Int) - chi m ((𝔽).neg (eleven m))
  lib_int

end CountP

#print axioms CountP.two
#print axioms CountP.four
#print axioms CountP.eleven
#print axioms CountP.e0
#print axioms CountP.N2
#print axioms CountP.two_nz
#print axioms CountP.four_nz
#print axioms CountP.mul_inj
#print axioms CountP.delta_scale
#print axioms CountP.delta_sub
#print axioms CountP.slice
#print axioms CountP.count

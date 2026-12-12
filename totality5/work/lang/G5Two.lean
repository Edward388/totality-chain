/-
  lang/G5Two — T43, cycle 375: 2 | #E(𝔽_p) for every curve y² = x³ + ax² + bx with b ≠ 0, a² ≠ 4b (G5, order 2).

  Translation by the 2-torsion point T = (0, 0): (x, y) ↦ (b/x, −by/x²) (x ≠ 0), (0, 0) ↦ O ↦ (0, 0); identity off the curve.
    one_min2, orbit2g   orbit counting for an involution on any listed type with an injective code
    on2, inv2, tau2     the translation stays on E and is an involution on {O} ∪ 𝔽_p²
    fix2                a fixed point (x ≠ 0) forces y = 0, b = x², 2x + a = 0, hence a² = 4b
    g2                  1 + #{(x, y) : y² = x³ + ax² + bx} = 2k        (p odd, b ≠ 0, a² ≠ 4b)
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.G7Count

namespace G5Two

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Step G4Gen G4Map Pairs Orbit5
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

theorem one_min2 (u v : Nat) (h : u ≠ v) : eqI u (mn u v) + eqI v (mn u v) = 1 := by
  unfold eqI
  rcases mn_or u v with e | e <;> rw [e]
  · rw [ite_pos' _ _ rfl, ite_neg' _ _ (fun e' => h e'.symm)]; rfl
  · rw [ite_neg' _ _ h, ite_pos' _ _ rfl]; rfl

theorem mn_comm (u v : Nat) : mn v u = mn u v := by
  apply Nat.le_antisymm
  · rcases mn_or u v with e | e <;> rw [e]
    · exact mn_le_r _ _
    · exact mn_le_l _ _
  · rcases mn_or v u with e | e <;> rw [e]
    · exact mn_le_r _ _
    · exact mn_le_l _ _

section General
variable {G : Type} [DecidableEq G]

/-- **Orbits of an involution** on any completely listed type with an injective code. -/
theorem orbit2g (els : List G) (hc : Complete LibInt.intR els) (code : G → Nat) (hinj : ∀ u v, code u = code v → u = v)
    (sg : G → G) (h2 : ∀ x, sg (sg x) = x) (H : G → Int) (hH : ∀ x, H (sg x) = H x) (hfix : ∀ x, sg x = x → H x = 0) :
    sumK LibInt.intR H els = 2 * sumK LibInt.intR (fun x => H x * eqI (code x) (mn (code x) (code (sg x)))) els := by
  let Ls : G → Int := fun x => eqI (code x) (mn (code x) (code (sg x)))
  have hpt : ∀ x, H x = H x * Ls x + H x * Ls (sg x) := fun x => by
    by_cases hx : sg x = x
    · rw [hfix x hx]; lib_int
    · have hm := one_min2 (code x) (code (sg x)) (fun e => hx (hinj _ _ e).symm)
      have r1 : Ls (sg x) = eqI (code (sg x)) (mn (code x) (code (sg x))) := by
        show eqI _ (mn _ (code (sg (sg x)))) = _; rw [h2, mn_comm]
      rw [r1]
      show H x = H x * eqI (code x) _ + _
      generalize mn (code x) (code (sg x)) = μ at hm ⊢
      generalize eqI (code x) μ = u0 at hm ⊢; generalize eqI (code (sg x)) μ = u1 at hm ⊢
      calc H x = H x * (u0 + u1) := by rw [hm]; lib_int
        _ = _ := by lib_int
  have q1 : sumK LibInt.intR (fun x => H x * Ls (sg x)) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc sg sg (fun x => h2 x) (fun y => h2 y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (sg x) = H (sg x) * Ls (sg x); rw [hH]) _
  rw [sumK_ext LibInt.intR _ _ hpt, QuadDiagonal.sI_add, q1]
  generalize sumK LibInt.intR (fun x => H x * Ls x) els = T
  lib_int

end General

def c2 (a b x y : Zp (2 * m + 1 + 1)) : Prop := (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul b x)

def t2x (b x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).mul b (iv m x)
def t2y (b x y : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x))))

theorem on2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b x y : Zp (2 * m + 1 + 1)) (hc : c2 m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) :
    c2 m a b (t2x m b x) (t2y m b x y) := by
  have ei : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  unfold c2 at hc ⊢; unfold t2x t2y
  generalize iv m x = i at ei
  calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i i)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i i))))
      = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i)))) ((ring (2 * m + 1 + 1)).mul y y) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul b x)) := by rw [hc]
    _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b b) i) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x))))
          ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul b b)) ((ring (2 * m + 1 + 1)).mul i i)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x))))
          ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i))))) ((ring (2 * m + 1 + 1)).mul i x)) := by lib_ring
    _ = _ := by rw [ei]; lib_ring

theorem inv2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b x y : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) :
    t2x m b (t2x m b x) = x ∧ t2y m b (t2x m b x) (t2y m b x y) = y := by
  have ei : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  have el : (ring (2 * m + 1 + 1)).mul (iv m b) b = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr b hb
  have hX : iv m (t2x m b x) = (ring (2 * m + 1 + 1)).mul x (iv m b) := iv_eq m hpr _ _ (by
    unfold t2x
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b (iv m x)) ((ring (2 * m + 1 + 1)).mul x (iv m b)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m x) x) ((ring (2 * m + 1 + 1)).mul (iv m b) b) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [ei, el]; lib_ring)
  rw [show t2x m b (t2x m b x) = (ring (2 * m + 1 + 1)).mul b (iv m (t2x m b x)) from rfl,
    show t2y m b (t2x m b x) (t2y m b x y) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul (t2y m b x y) ((ring (2 * m + 1 + 1)).mul (iv m (t2x m b x)) (iv m (t2x m b x))))) from rfl, hX]
  unfold t2y
  generalize iv m x = i at ei
  generalize iv m b = l at el
  constructor
  · calc (ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul x l) = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul l b) := by lib_ring
      _ = x := by rw [el]; lib_ring
  · calc (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i i)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x l) ((ring (2 * m + 1 + 1)).mul x l))))
        = (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l b) ((ring (2 * m + 1 + 1)).mul l b)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x))) := by lib_ring
      _ = y := by rw [el, ei]; lib_ring

def tau (a b : Zp (2 * m + 1 + 1)) : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))
  | none => some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)
  | some p => if (ring (2 * m + 1 + 1)).mul p.2 p.2 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul p.1 ((ring (2 * m + 1 + 1)).mul p.1 p.1)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul p.1 p.1))) ((ring (2 * m + 1 + 1)).mul b p.1) then
      (if p.1 = (ring (2 * m + 1 + 1)).zero then none else some (t2x m b p.1, t2y m b p.1 p.2))
    else some p

theorem tau_some (a b x y : Zp (2 * m + 1 + 1)) : tau m a b (some (x, y)) =
    if (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul b x) then
      (if x = (ring (2 * m + 1 + 1)).zero then none else some (t2x m b x, t2y m b x y))
    else some (x, y) := rfl

theorem tau_gen (a b x y : Zp (2 * m + 1 + 1)) (hc : c2 m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : tau m a b (some (x, y)) = some (t2x m b x, t2y m b x y) := by
  unfold c2 at hc; rw [tau_some, ite_pos' _ _ hc, ite_neg' _ _ hx]

theorem tau_off (a b x y : Zp (2 * m + 1 + 1)) (hc : ¬ c2 m a b x y) : tau m a b (some (x, y)) = some (x, y) := by
  unfold c2 at hc; rw [tau_some, ite_neg' _ _ hc]

theorem y0 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (y : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).zero) : y = (ring (2 * m + 1 + 1)).zero := by
  rcases mul_eq_zero m hpr y y h with e | e <;> exact e

theorem tau_T (a b : Zp (2 * m + 1 + 1)) : tau m a b (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)) = none := by
  rw [tau_some, ite_pos' _ _ (show (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero))) ((ring (2 * m + 1 + 1)).mul b (ring (2 * m + 1 + 1)).zero) by lib_ring), ite_pos' _ _ rfl]

/-- **τ² = id.** -/
theorem tau2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) :
    tau m a b (tau m a b P) = P := by
  cases P with
  | none => exact tau_T m a b
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul b x)
    · by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [h0] at hc ⊢
        have hy := y0 m hpr y (by rw [hc]; lib_ring)
        rw [hy, tau_T]; rfl
      · rw [tau_gen m a b x y hc h0, tau_gen m a b _ _ (on2 m hpr a b x y hc h0) (fun e => hb (by
            have ei := iv_mul_self m hpr x h0
            unfold t2x at e
            calc b = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b (iv m x)) x := by rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b (iv m x)) x = (ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul (iv m x) x) by lib_ring, ei]; lib_ring
              _ = (ring (2 * m + 1 + 1)).zero := by rw [e]; lib_ring)), (inv2 m hpr b x y h0 hb).1, (inv2 m hpr b x y h0 hb).2]
    · rw [tau_off m a b x y hc, tau_off m a b x y hc]

def onE (a b : Zp (2 * m + 1 + 1)) : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Int
  | none => 1
  | some p => if (ring (2 * m + 1 + 1)).mul p.2 p.2 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul p.1 ((ring (2 * m + 1 + 1)).mul p.1 p.1)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul p.1 p.1))) ((ring (2 * m + 1 + 1)).mul b p.1) then 1 else 0

theorem onE_on (a b x y : Zp (2 * m + 1 + 1)) (hc : c2 m a b x y) : onE m a b (some (x, y)) = 1 := by
  unfold c2 at hc; show (if _ then _ else _) = _; rw [ite_pos' _ _ hc]

theorem onE_off (a b x y : Zp (2 * m + 1 + 1)) (hc : ¬ c2 m a b x y) : onE m a b (some (x, y)) = 0 := by
  unfold c2 at hc; show (if _ then _ else _) = _; rw [ite_neg' _ _ hc]

theorem onE_tau (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) :
    onE m a b (tau m a b P) = onE m a b P := by
  cases P with
  | none => exact onE_on m a b _ _ (by unfold c2; lib_ring)
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul b x)
    · rw [onE_on m a b x y hc]
      by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [tau_some, ite_pos' _ _ hc, ite_pos' _ _ h0]; rfl
      · rw [tau_gen m a b x y hc h0]; exact onE_on m a b _ _ (on2 m hpr a b x y hc h0)
    · rw [tau_off m a b x y hc]

/-- a fixed point with x ≠ 0 forces a² = 4b. -/
theorem fix2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b x y : Zp (2 * m + 1 + 1)) (hc : c2 m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero)
    (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (fx : t2x m b x = x) (fy : t2y m b x y = y) :
    (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a a) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)) = (ring (2 * m + 1 + 1)).zero := by
  have ei : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  unfold c2 at hc; unfold t2x at fx; unfold t2y at fy
  generalize iv m x = i at ei fx fy
  have hb : b = (ring (2 * m + 1 + 1)).mul x x := by
    calc b = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b i) x := by rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b i) x = (ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul i x) by lib_ring, ei]; lib_ring
      _ = (ring (2 * m + 1 + 1)).mul x x := by rw [fx]
  have e2 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) y = (ring (2 * m + 1 + 1)).zero := by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i i)))) y := by rw [fy]; lib_ring
      _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i i)))) y := by rw [hb]
      _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x)))) y := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [ei]; lib_ring
  have hy : y = (ring (2 * m + 1 + 1)).zero := by
    rcases mul_eq_zero m hpr _ _ e2 with e | e
    · exact absurd e h2
    · exact e
  rw [hy, hb] at hc
  have e3 : (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) x) a)) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [← hc]; lib_ring
  have e4 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) x) a = (ring (2 * m + 1 + 1)).zero := by
    rcases mul_eq_zero m hpr _ _ e3 with e | e
    · exact absurd e hx
    · rcases mul_eq_zero m hpr _ _ e with e' | e'
      · exact absurd e' hx
      · exact e'
  rw [hb]
  calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) x))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) x) a) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).zero := by rw [e4]; lib_ring

def cnt2 (a b : Zp (2 * m + 1 + 1)) (q : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Int :=
  if (ring (2 * m + 1 + 1)).mul q.2 q.2 = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul q.1 ((ring (2 * m + 1 + 1)).mul q.1 q.1)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul q.1 q.1))) ((ring (2 * m + 1 + 1)).mul b q.1) then 1 else 0

theorem onE_fix (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero)
    (hd : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a a) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)) ≠ (ring (2 * m + 1 + 1)).zero)
    (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) (h : tau m a b P = P) : onE m a b P = 0 := by
  cases P with
  | none => exact absurd h (fun e => by cases e)
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul b x)
    · exfalso
      by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [tau_some, ite_pos' _ _ hc, ite_pos' _ _ h0] at h
        cases h
      · rw [tau_gen m a b x y hc h0] at h
        have e' := Option.some.inj h
        exact hd (fix2 m hpr a b x y hc h0 h2 (congrArg Prod.fst e') (congrArg Prod.snd e'))
    · exact onE_off m a b x y hc

/-- **G5, order 2: 2 | #E(𝔽_p)** for y² = x³ + ax² + bx, b ≠ 0, a² ≠ 4b, p odd. -/
theorem g2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero)
    (hd : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a a) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, 1 + sumK LibInt.intR (cnt2 m a b) (pL m) = 2 * k := by
  have e : sumK LibInt.intR (onE m a b) (ptsL m) = 1 + sumK LibInt.intR (cnt2 m a b) (pL m) := by
    show LibInt.intR.add 1 (sumK LibInt.intR (onE m a b) ((pL m).map some)) = _
    rw [sum_map]; rfl
  rw [← e]
  exact ⟨_, orbit2g (ptsL m) (complete_pts m) (code m) (code_inj m) (tau m a b) (tau2 m hpr a b hb)
    (onE m a b) (onE_tau m hpr a b) (onE_fix m hpr a b h2 hd)⟩

end G5Two

#print axioms G5Two.one_min2
#print axioms G5Two.mn_comm
#print axioms G5Two.orbit2g
#print axioms G5Two.on2
#print axioms G5Two.inv2
#print axioms G5Two.tau_some
#print axioms G5Two.tau_gen
#print axioms G5Two.tau_off
#print axioms G5Two.y0
#print axioms G5Two.tau_T
#print axioms G5Two.tau2
#print axioms G5Two.onE_on
#print axioms G5Two.onE_off
#print axioms G5Two.onE_tau
#print axioms G5Two.fix2
#print axioms G5Two.onE_fix
#print axioms G5Two.g2

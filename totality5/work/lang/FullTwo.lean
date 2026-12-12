/-
  lang/FullTwo — T43, cycle 394: translations by the 2-torsion points of y² = x(x − a)(x − b) (4 | #E(𝔽_p) by the Klein four group of translations by 2-torsion points).

  For y² = x³ + Ax² + Bx and a shift d with x³ + Ax² + Bx = X³ + A'X² + B'X (X = x − d), the involution of lang/G5Two on the
  shifted curve, conjugated back, is translation by (d, 0):  TT d A' B' = (shift by +d) ∘ G5Two.tau A' B' ∘ (shift by −d).
    sh, ush, sh_ush, ush_sh     shifting points of {O} ∪ 𝔽_p²
    c2_shift, onE_shift         the curve and its indicator are compatible with the shift
    TT2, onE_TT, onE_TTfix      TT is an involution preserving E ∪ {O}, without fixed points on it when A'² ≠ 4B'
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.G5Two
import lang.OrbitV4

namespace FullTwo

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Step G4Gen G4Map Pairs G5Two
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

def sh (d : Zp (2 * m + 1 + 1)) : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))
  | none => none
  | some p => some ((ring (2 * m + 1 + 1)).add p.1 ((ring (2 * m + 1 + 1)).neg d), p.2)

def ush (d : Zp (2 * m + 1 + 1)) : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))
  | none => none
  | some p => some ((ring (2 * m + 1 + 1)).add p.1 d, p.2)

theorem sh_ush (d : Zp (2 * m + 1 + 1)) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) : sh m d (ush m d P) = P := by
  cases P with
  | none => rfl
  | some p => exact congrArg some (Prod.ext (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add p.1 d) ((ring (2 * m + 1 + 1)).neg d) = p.1 by lib_ring) rfl)

theorem ush_sh (d : Zp (2 * m + 1 + 1)) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) : ush m d (sh m d P) = P := by
  cases P with
  | none => rfl
  | some p => exact congrArg some (Prod.ext (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add p.1 ((ring (2 * m + 1 + 1)).neg d)) d = p.1 by lib_ring) rfl)

section Shift
variable (A B A' B' d : Zp (2 * m + 1 + 1))
  (hp : ∀ x : Zp (2 * m + 1 + 1), (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul A ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul B x) =
    (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d))))
      ((ring (2 * m + 1 + 1)).mul A' ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d))))) ((ring (2 * m + 1 + 1)).mul B' ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d))))

def TT (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) :=
  ush m d (tau m A' B' (sh m d P))

include hp in
theorem c2_shift (x y : Zp (2 * m + 1 + 1)) : c2 m A B x y ↔ c2 m A' B' ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d)) y := by
  unfold c2; rw [hp x]

include hp in
theorem onE_shift (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) : onE m A B P = onE m A' B' (sh m d P) := by
  cases P with
  | none => rfl
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul A ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul B x)
    · rw [onE_on m A B x y hc]
      exact (onE_on m A' B' _ _ ((c2_shift m A B A' B' d hp x y).mp hc)).symm
    · rw [onE_off m A B x y hc]
      exact (onE_off m A' B' _ _ (fun h' => hc ((c2_shift m A B A' B' d hp x y).mpr h'))).symm

theorem TT2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hb : B' ≠ (ring (2 * m + 1 + 1)).zero) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) :
    TT m A' B' d (TT m A' B' d P) = P := by
  unfold TT
  rw [sh_ush, tau2 m hpr A' B' hb, ush_sh]

include hp in
theorem onE_TT (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) :
    onE m A B (TT m A' B' d P) = onE m A B P := by
  unfold TT
  rw [onE_shift m A B A' B' d hp, sh_ush, onE_tau m hpr A' B', ← onE_shift m A B A' B' d hp]

include hp in
theorem onE_TTfix (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero)
    (hd : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul A' A') ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) B')) ≠ (ring (2 * m + 1 + 1)).zero)
    (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) (h : TT m A' B' d P = P) : onE m A B P = 0 := by
  rw [onE_shift m A B A' B' d hp]
  apply onE_fix m hpr A' B' h2 hd
  unfold TT at h
  calc tau m A' B' (sh m d P) = sh m d (ush m d (tau m A' B' (sh m d P))) := (sh_ush m d _).symm
    _ = sh m d P := by rw [h]

end Shift

section Legendre
variable (a b : Zp (2 * m + 1 + 1))

/-- σ: translation by (0, 0); τa: translation by (a, 0); τb: translation by (b, 0) on y² = x(x − a)(x − b). -/
def sig : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) := tau m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))
def ta : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) := TT m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).neg (b))) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))) a
def tb : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) := TT m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (b)) ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))) b

theorem hpa : ∀ x : Zp (2 * m + 1 + 1), (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) x) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).neg (b))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a))) := fun x => by lib_ring
theorem hpb : ∀ x : Zp (2 * m + 1 + 1), (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) x) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (b)) ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b))) := fun x => by lib_ring

theorem pt (p q p' q' : Zp (2 * m + 1 + 1)) (h1 : p = p') (h2 : q = q') :
    (some (p, q) : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) = some (p', q') := by rw [h1, h2]

theorem iv_neg' (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (z : Zp (2 * m + 1 + 1)) (hz : z ≠ (ring (2 * m + 1 + 1)).zero) : iv m ((ring (2 * m + 1 + 1)).neg z) = (ring (2 * m + 1 + 1)).neg (iv m z) := by
  have e := iv_mul_self m hpr z hz
  exact iv_eq m hpr _ _ (by rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg z) ((ring (2 * m + 1 + 1)).neg (iv m z)) = (ring (2 * m + 1 + 1)).mul (iv m z) z by lib_ring, e])

end Legendre

section Key
variable (a b : Zp (2 * m + 1 + 1))

theorem hba (hab : (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg b) ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg a) ≠ (ring (2 * m + 1 + 1)).zero := fun e => hab (by
  calc (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg b) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg a)) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).zero := by rw [e]; lib_ring)

/-- generic shifted translation: for x ≠ d on the curve, TT d (x, y) = (B'/(x − d) + d, …). -/
theorem TT_gen (A B A' B' d : Zp (2 * m + 1 + 1))
    (hp : ∀ x : Zp (2 * m + 1 + 1), (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul A ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul B x) =
      (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d))))
        ((ring (2 * m + 1 + 1)).mul A' ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d))))) ((ring (2 * m + 1 + 1)).mul B' ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d))))
    (x y : Zp (2 * m + 1 + 1)) (hc : c2 m A B x y) (hx : (ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d) ≠ (ring (2 * m + 1 + 1)).zero) :
    TT m A' B' d (some (x, y)) = some ((ring (2 * m + 1 + 1)).add (t2x m B' ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d))) d, t2y m B' ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d)) y) := by
  unfold TT
  show ush m d (tau m A' B' (some ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg d), y))) = _
  rw [tau_gen m A' B' _ _ ((c2_shift m A B A' B' d hp x y).mp hc) hx]; rfl

theorem TT_T (A' B' d : Zp (2 * m + 1 + 1)) : TT m A' B' d (some (d, (ring (2 * m + 1 + 1)).zero)) = none := by
  unfold TT
  rw [show sh m d (some (d, (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) from pt m ((ring (2 * m + 1 + 1)).add d ((ring (2 * m + 1 + 1)).neg d)) (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero (by lib_ring) rfl, G5Two.tau_T]; rfl

theorem TT_O (A' B' d : Zp (2 * m + 1 + 1)) : TT m A' B' d none = some (d, (ring (2 * m + 1 + 1)).zero) := by
  unfold TT
  show ush m d (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)) = _
  exact pt m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero d) (ring (2 * m + 1 + 1)).zero d (ring (2 * m + 1 + 1)).zero (by lib_ring) rfl

theorem sig_O : sig m a b none = some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) := rfl

theorem sig_T : sig m a b (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)) = none := G5Two.tau_T m _ _

theorem sig_pt (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c d' : Zp (2 * m + 1 + 1)) (hcd : (ring (2 * m + 1 + 1)).mul c d' = (ring (2 * m + 1 + 1)).mul a b) (hc0 : c ≠ (ring (2 * m + 1 + 1)).zero)
    (hcurve : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) ((ring (2 * m + 1 + 1)).mul (c) (c))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (c) (c)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) (c))) : sig m a b (some (c, (ring (2 * m + 1 + 1)).zero)) = some (d', (ring (2 * m + 1 + 1)).zero) := by
  unfold sig
  rw [tau_gen m _ _ _ _ hcurve hc0]
  unfold t2x t2y
  have e := iv_mul_self m hpr c hc0
  exact pt m _ _ _ _ (by
    calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) (iv m c) = (ring (2 * m + 1 + 1)).mul d' ((ring (2 * m + 1 + 1)).mul (iv m c) c) := by rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) (iv m c) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul c d') (iv m c) by rw [hcd]]; lib_ring
      _ = d' := by rw [e]; lib_ring) (by lib_ring)

theorem TT_pt (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (A B A' B' dd : Zp (2 * m + 1 + 1))
    (hp : ∀ x : Zp (2 * m + 1 + 1), (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul A ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).mul B x) =
      (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg dd)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg dd)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg dd))))
        ((ring (2 * m + 1 + 1)).mul A' ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg dd)) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg dd))))) ((ring (2 * m + 1 + 1)).mul B' ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg dd))))
    (c d' : Zp (2 * m + 1 + 1)) (hc : c2 m A B c (ring (2 * m + 1 + 1)).zero) (hx : (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg dd) ≠ (ring (2 * m + 1 + 1)).zero)
    (hv : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add d' ((ring (2 * m + 1 + 1)).neg dd)) ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg dd)) = B') :
    TT m A' B' dd (some (c, (ring (2 * m + 1 + 1)).zero)) = some (d', (ring (2 * m + 1 + 1)).zero) := by
  rw [TT_gen m A B A' B' dd hp c _ hc hx]
  unfold t2x t2y
  have e := iv_mul_self m hpr _ hx
  exact pt m _ _ _ _ (by
    calc (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul B' (iv m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg dd)))) dd
        = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add d' ((ring (2 * m + 1 + 1)).neg dd)) ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg dd))) (iv m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg dd)))) dd := by rw [hv]
      _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add d' ((ring (2 * m + 1 + 1)).neg dd)) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg dd))) ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg dd)))) dd := by lib_ring
      _ = d' := by rw [e]; lib_ring) (by lib_ring)

end Key

section Key2
variable (a b : Zp (2 * m + 1 + 1))

theorem key_gen (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (x y : Zp (2 * m + 1 + 1)) (hc : c2 m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b)) x y)
    (hxa : (ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a) ≠ (ring (2 * m + 1 + 1)).zero) (hxb : (ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b) ≠ (ring (2 * m + 1 + 1)).zero) :
    sig m a b (ta m a b (some (x, y))) = tb m a b (some (x, y)) := by
  unfold ta tb
  rw [TT_gen m _ _ _ _ a (hpa m a b) x y hc hxa, TT_gen m _ _ _ _ b (hpb m a b) x y hc hxb]
  have hcs : c2 m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).neg (b))) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) y := (c2_shift m _ _ _ _ a (hpa m a b) x y).mp hc
  have hon := on2 m hpr _ _ _ _ hcs hxa
  have hcX : c2 m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).add (t2x m ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a))) a) (t2y m ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) y) := by
    apply (c2_shift m _ _ _ _ a (hpa m a b) _ _).mpr
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (t2x m ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a))) a) ((ring (2 * m + 1 + 1)).neg a) = t2x m ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) by lib_ring]; exact hon
  have e1 := iv_mul_self m hpr _ hxa
  have e2 := iv_mul_self m hpr _ hxb
  have ea := iv_mul_self m hpr _ ha
  have hXv : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (t2x m ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a))) a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) ((ring (2 * m + 1 + 1)).mul (iv m a) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b))))) = (ring (2 * m + 1 + 1)).one := by
    unfold t2x
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).mul (iv m a) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b))))) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (iv m a) (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b))))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m a) a) ((ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b))) := by rw [e1]; lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [ea, e2]; lib_ring
  have hX0 : (ring (2 * m + 1 + 1)).add (t2x m ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a))) a ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
    rw [e] at hXv
    exact PowerSum.one_ne_zero' (2 * m + 1) (by rw [← hXv]; lib_ring)
  have hiX := iv_eq m hpr _ _ hXv
  unfold sig
  rw [tau_gen m _ _ _ _ hcX hX0]
  unfold t2x t2y
  unfold t2x at hiX
  rw [hiX]
  generalize iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) = i1 at e1 ⊢
  generalize iv m ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b)) = i2 at e2 ⊢
  generalize iv m a = ia at ea ⊢
  exact pt m _ _ _ _
    (by calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) ((ring (2 * m + 1 + 1)).mul ia i2)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) i2)) ((ring (2 * m + 1 + 1)).mul ia a) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))) i2) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul i2 ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b)))) := by rw [ea]; lib_ring
          _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))) i2) b := by rw [e2]; lib_ring)
    (by calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg b)) ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i2 i2)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ia a) ((ring (2 * m + 1 + 1)).mul ia a)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i1 ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a))) ((ring (2 * m + 1 + 1)).mul i1 ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a))))) := by lib_ring
          _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))) ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i2 i2))) := by rw [ea, e1]; lib_ring)

end Key2

section Key3
variable (a b : Zp (2 * m + 1 + 1))

theorem key (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hab : (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg b) ≠ (ring (2 * m + 1 + 1)).zero)
    (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) : sig m a b (ta m a b P) = tb m a b P := by
  have hca : c2 m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b)) a (ring (2 * m + 1 + 1)).zero := by unfold c2; lib_ring
  have hcb : c2 m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b)) b (ring (2 * m + 1 + 1)).zero := by unfold c2; lib_ring
  have hc0 : c2 m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b)) (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero := by unfold c2; lib_ring
  have na : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg a) ≠ (ring (2 * m + 1 + 1)).zero := fun e => ha (by
    calc a = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg a)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [e]; lib_ring)
  have nb : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg b) ≠ (ring (2 * m + 1 + 1)).zero := fun e => hb (by
    calc b = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg b)) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [e]; lib_ring)
  have hba' := hba m a b hab
  -- the three points of order 2 and O
  have taO : ta m a b none = some (a, (ring (2 * m + 1 + 1)).zero) := TT_O m _ _ a
  have tbO : tb m a b none = some (b, (ring (2 * m + 1 + 1)).zero) := TT_O m _ _ b
  have ta0 : ta m a b (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)) = some (b, (ring (2 * m + 1 + 1)).zero) :=
    TT_pt m hpr _ _ _ _ a (hpa m a b) (ring (2 * m + 1 + 1)).zero b hc0 na (by lib_ring)
  have tb0 : tb m a b (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)) = some (a, (ring (2 * m + 1 + 1)).zero) :=
    TT_pt m hpr _ _ _ _ b (hpb m a b) (ring (2 * m + 1 + 1)).zero a hc0 nb (by lib_ring)
  have taa : ta m a b (some (a, (ring (2 * m + 1 + 1)).zero)) = none := TT_T m _ _ a
  have tbb : tb m a b (some (b, (ring (2 * m + 1 + 1)).zero)) = none := TT_T m _ _ b
  have tab : ta m a b (some (b, (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) :=
    TT_pt m hpr _ _ _ _ a (hpa m a b) b (ring (2 * m + 1 + 1)).zero hcb hba' (by lib_ring)
  have tba : tb m a b (some (a, (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero) :=
    TT_pt m hpr _ _ _ _ b (hpb m a b) a (ring (2 * m + 1 + 1)).zero hca hab (by lib_ring)
  have sa : sig m a b (some (a, (ring (2 * m + 1 + 1)).zero)) = some (b, (ring (2 * m + 1 + 1)).zero) := sig_pt m a b hpr a b (by lib_ring) ha hca
  have sb : sig m a b (some (b, (ring (2 * m + 1 + 1)).zero)) = some (a, (ring (2 * m + 1 + 1)).zero) := sig_pt m a b hpr b a (by lib_ring) hb hcb
  cases P with
  | none => rw [taO, sa, tbO]
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).mul y y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (x) (x)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (a) (b)) (x))
    · by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [h0] at hc ⊢
        have hy := y0 m hpr y (by rw [hc]; lib_ring)
        rw [hy, ta0, sb, tb0]
      · by_cases hxa : x = a
        · rw [hxa] at hc ⊢
          have hy := y0 m hpr y (by rw [hc]; lib_ring)
          rw [hy, taa, sig_O, tba]
        · by_cases hxb : x = b
          · rw [hxb] at hc ⊢
            have hy := y0 m hpr y (by rw [hc]; lib_ring)
            rw [hy, tab, sig_T, tbb]
          · exact key_gen m a b hpr ha x y hc (G7LF.sub_ne m x a hxa) (G7LF.sub_ne m x b hxb)
    · have hoff : ¬ c2 m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b)) x y := hc
      have ta_off : ta m a b (some (x, y)) = some (x, y) := by
        unfold ta TT
        show ush m a (tau m _ _ (some ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a), y))) = _
        rw [tau_off m _ _ _ _ (fun h' => hoff ((c2_shift m _ _ _ _ a (hpa m a b) x y).mpr h'))]
        exact pt m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg a)) a) y x y (by lib_ring) rfl
      have tb_off : tb m a b (some (x, y)) = some (x, y) := by
        unfold tb TT
        show ush m b (tau m _ _ (some ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b), y))) = _
        rw [tau_off m _ _ _ _ (fun h' => hoff ((c2_shift m _ _ _ _ b (hpb m a b) x y).mpr h'))]
        exact pt m ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg b)) b) y x y (by lib_ring) rfl
      rw [ta_off, tb_off]
      unfold sig
      exact tau_off m _ _ x y hoff

end Key3

section Count
variable (a b : Zp (2 * m + 1 + 1))

theorem comm (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hab : (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg b) ≠ (ring (2 * m + 1 + 1)).zero)
    (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) : sig m a b (ta m a b P) = ta m a b (sig m a b P) := by
  have hB : (ring (2 * m + 1 + 1)).mul (a) (b) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ ha hb
  have hBa : (ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ ha hab
  have hBb : (ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a))) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ hb (hba m a b hab)
  have k1 := key m a b hpr ha hb hab (ta m a b (sig m a b P))
  unfold ta at k1
  rw [TT2 m _ _ a hpr hBa] at k1
  have s2 : sig m a b (sig m a b P) = P := tau2 m hpr _ _ hB P
  rw [s2] at k1
  -- k1 : P = tb (ta (sig P))
  rw [key m a b hpr ha hb hab P]
  calc tb m a b P = tb m a b (tb m a b (ta m a b (sig m a b P))) := by
        show tb m a b P = tb m a b (tb m a b (TT m _ _ a (sig m a b P))); rw [← k1]
    _ = ta m a b (sig m a b P) := TT2 m _ _ b hpr hBb _

/-- **4 | #E(𝔽_p)** for y² = x(x − a)(x − b), a, b ≠ 0, a ≠ b, p odd. -/
theorem g4full (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hab : (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg b) ≠ (ring (2 * m + 1 + 1)).zero)
    (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, 1 + sumK LibInt.intR (cnt2 m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) (pL m) = 4 * k := by
  have hB : (ring (2 * m + 1 + 1)).mul (a) (b) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ ha hb
  have hBa : (ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b))) ≠ (ring (2 * m + 1 + 1)).zero := mul_ne m hpr _ _ ha hab
  have hd0 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (a) (b)))) ≠ (ring (2 * m + 1 + 1)).zero := by
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (a) (b)))) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg b)) ((ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg b)) by lib_ring]
    exact mul_ne m hpr _ _ hab hab
  have hda : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).neg (b))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))))) ≠ (ring (2 * m + 1 + 1)).zero := by
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).neg (b))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (a)) ((ring (2 * m + 1 + 1)).neg (b)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).add (a) ((ring (2 * m + 1 + 1)).neg (b)))))) = (ring (2 * m + 1 + 1)).mul b b by lib_ring]; exact mul_ne m hpr _ _ hb hb
  have hdb : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (b)) ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (b)) ((ring (2 * m + 1 + 1)).neg (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))))) ≠ (ring (2 * m + 1 + 1)).zero := by
    rw [show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (b)) ((ring (2 * m + 1 + 1)).neg (a))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).one)) (b)) ((ring (2 * m + 1 + 1)).neg (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).add (b) ((ring (2 * m + 1 + 1)).neg (a)))))) = (ring (2 * m + 1 + 1)).mul a a by lib_ring]; exact mul_ne m hpr _ _ ha ha
  have e : sumK LibInt.intR (onE m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) (ptsL m) = 1 + sumK LibInt.intR (cnt2 m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) (pL m) := by
    show LibInt.intR.add 1 (sumK LibInt.intR (onE m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) ((pL m).map some)) = _
    rw [sum_map]; rfl
  rw [← e]
  exact ⟨_, OrbitV4.orbitV4 (ptsL m) (complete_pts m) (code m) (code_inj m) (sig m a b) (ta m a b)
    (fun P => tau2 m hpr _ _ hB P) (fun P => TT2 m _ _ a hpr hBa P) (fun P => comm m a b hpr ha hb hab P)
    (onE m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) (fun P => onE_tau m hpr _ _ P) (fun P => onE_TT m _ _ _ _ a (hpa m a b) hpr P)
    (fun P h => by
      rcases h with h | h | h
      · exact onE_fix m hpr _ _ h2 hd0 P h
      · exact onE_TTfix m _ _ _ _ a (hpa m a b) hpr h2 hda P h
      · rw [key m a b hpr ha hb hab P] at h
        exact onE_TTfix m _ _ _ _ b (hpb m a b) hpr h2 hdb P h)⟩

end Count

end FullTwo

#print axioms FullTwo.sh_ush
#print axioms FullTwo.ush_sh
#print axioms FullTwo.c2_shift
#print axioms FullTwo.onE_shift
#print axioms FullTwo.TT2
#print axioms FullTwo.onE_TT
#print axioms FullTwo.onE_TTfix
#print axioms FullTwo.hpa
#print axioms FullTwo.hpb
#print axioms FullTwo.pt
#print axioms FullTwo.iv_neg'
#print axioms FullTwo.hba
#print axioms FullTwo.TT_gen
#print axioms FullTwo.TT_T
#print axioms FullTwo.TT_O
#print axioms FullTwo.sig_O
#print axioms FullTwo.sig_T
#print axioms FullTwo.sig_pt
#print axioms FullTwo.TT_pt
#print axioms FullTwo.key_gen
#print axioms FullTwo.key
#print axioms FullTwo.comm
#print axioms FullTwo.g4full

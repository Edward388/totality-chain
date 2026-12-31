/-
  ym/GradRest — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l5): the identity of ym/LinkGrad with the weight of the whole action.
  For one link u with the staple A the action is y = β Re (u A) + r, where r does not contain u.  The weight is a partial sum of a power series in y with (n + 1) c(n+1) = c(n), such as exp.
    dP_mul     the product rule for the derivative of a product of polynomials
    dv_y       the derivative of y^(n+1)
    pow        Σ (Re u A) y^(n+1) = (n + 1) β Σ X_e² y^n
    rest       **3 Σ (Re u A) E_(N+1)(y) = β Σ |Im u A|² E_N(y)**
  The sums are over the one link u, with the other links fixed.  The sum over all links of the box is not done here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkGrad

namespace GradRest

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono TwistGap SheetSum GroupMv SliceGp PolyInv LinkInv LinkPart LinkGrad
open CubLink (DegLe)
open LinkIntegral (pwR)
open SU2Char (cN)

/-! ## the product rule -/

section
variable (ρ δ : Nat → Q)

theorem dM_app (n : List Nat) : ∀ m : List Nat, dM ρ δ (m ++ n) = ratR.add (ratR.mul (evMono ρ m) (dM ρ δ n)) (ratR.mul (dM ρ δ m) (evMono ρ n))
  | [] => by
    show dM ρ δ n = ratR.add (ratR.mul ratR.one (dM ρ δ n)) (ratR.mul ratR.zero (evMono ρ n))
    generalize dM ρ δ n = x
    generalize evMono ρ n = y
    lib_ring
  | v :: m => by
    show ratR.add (ratR.mul (ρ v) (dM ρ δ (m ++ n))) (ratR.mul (δ v) (evMono ρ (m ++ n))) =
      ratR.add (ratR.mul (ratR.mul (ρ v) (evMono ρ m)) (dM ρ δ n)) (ratR.mul (ratR.add (ratR.mul (ρ v) (dM ρ δ m)) (ratR.mul (δ v) (evMono ρ m))) (evMono ρ n))
    rw [dM_app n m, evMono_append]
    show ratR.add _ (ratR.mul (δ v) (ratR.mul (evMono ρ m) (evMono ρ n))) = _
    generalize dM ρ δ n = x
    generalize evMono ρ n = y
    generalize dM ρ δ m = x'
    generalize evMono ρ m = y'
    lib_ring

theorem dP_app (q : MP) : ∀ p : MP, dP ρ δ (p ++ q) = ratR.add (dP ρ δ p) (dP ρ δ q)
  | [] => (ratR.zero_add _).symm
  | (c, m) :: r => by
    show ratR.add (ratR.mul c (dM ρ δ m)) (dP ρ δ (r ++ q)) = ratR.add (ratR.add (ratR.mul c (dM ρ δ m)) (dP ρ δ r)) (dP ρ δ q)
    rw [dP_app q r]
    generalize ratR.mul c (dM ρ δ m) = x
    generalize dP ρ δ r = y
    generalize dP ρ δ q = z
    lib_ring

theorem dP_sc (c : Q) (m : List Nat) : ∀ p : MP, dP ρ δ (mpScale c m p) =
    ratR.mul c (ratR.add (ratR.mul (evMono ρ m) (dP ρ δ p)) (ratR.mul (dM ρ δ m) (evP ρ p)))
  | [] => by
    show ratR.zero = ratR.mul c (ratR.add (ratR.mul (evMono ρ m) ratR.zero) (ratR.mul (dM ρ δ m) ratR.zero))
    generalize evMono ρ m = x
    generalize dM ρ δ m = y
    lib_ring
  | (d, n) :: r => by
    show ratR.add (ratR.mul (ratR.mul c d) (dM ρ δ (m ++ n))) (dP ρ δ (mpScale c m r)) =
      ratR.mul c (ratR.add (ratR.mul (evMono ρ m) (ratR.add (ratR.mul d (dM ρ δ n)) (dP ρ δ r))) (ratR.mul (dM ρ δ m) (ratR.add (ratR.mul d (evMono ρ n)) (evP ρ r))))
    rw [dP_sc c m r, dM_app]
    generalize dM ρ δ n = x
    generalize evMono ρ n = y
    generalize dM ρ δ m = x'
    generalize evMono ρ m = y'
    generalize dP ρ δ r = z
    generalize evP ρ r = z'
    lib_ring

/-- **the product rule** -/
theorem dP_mul (q : MP) : ∀ p : MP, dP ρ δ (mpMul p q) = ratR.add (ratR.mul (evP ρ p) (dP ρ δ q)) (ratR.mul (dP ρ δ p) (evP ρ q))
  | [] => by
    show ratR.zero = ratR.add (ratR.mul ratR.zero (dP ρ δ q)) (ratR.mul ratR.zero (evP ρ q))
    generalize dP ρ δ q = x
    generalize evP ρ q = y
    lib_ring
  | (c, m) :: r => by
    show dP ρ δ (mpScale c m q ++ mpMul r q) =
      ratR.add (ratR.mul (ratR.add (ratR.mul c (evMono ρ m)) (evP ρ r)) (dP ρ δ q)) (ratR.mul (ratR.add (ratR.mul c (dM ρ δ m)) (dP ρ δ r)) (evP ρ q))
    rw [dP_app, dP_sc, dP_mul q r]
    generalize dP ρ δ q = x
    generalize evP ρ q = y
    generalize dM ρ δ m = x'
    generalize evMono ρ m = y'
    generalize dP ρ δ r = z
    generalize evP ρ r = z'
    lib_ring
end

/-! ## the powers of the action -/

/-- β w + r -/
def Ly (β r : Q) : MP := [(β, [0]), (r, [])]
/-- its powers -/
def Yn (β r : Q) : Nat → MP
  | 0 => mpC ratR.one
  | n + 1 => mpMul (Yn β r n) (Ly β r)

/-- the value -/
def yv (β r : Q) (q : H4 Q) : Q := ratR.add (ratR.mul β q.w) r

section
variable (β r : Q)

theorem ev_L (q : H4 Q) : evP (co q) (Ly β r) = yv β r q := by
  show ratR.add (ratR.mul β (ratR.mul q.w ratR.one)) (ratR.add (ratR.mul r ratR.one) ratR.zero) = ratR.add (ratR.mul β q.w) r
  generalize q.w = x
  lib_ring

theorem v_L : MPIdent.VarsLt 4 (Ly β r) := fun t ht v hv => by
  cases ht with
  | head =>
    rw [mem1 hv]
    exact Nat.le_add_left 1 3
  | tail _ h =>
    rw [mem1' h] at hv
    exact nomatch hv

theorem d_L : DegLe 1 (Ly β r) := fun t ht => by
  cases ht with
  | head => exact Nat.le_refl 1
  | tail _ h =>
    rw [mem1' h]
    exact Nat.zero_le 1

theorem ev_Y (q : H4 Q) : ∀ n, evP (co q) (Yn β r n) = pwR ratR (yv β r q) n
  | 0 => by
    show ratR.add (ratR.mul ratR.one ratR.one) ratR.zero = ratR.one
    lib_ring
  | n + 1 => by
    show evP (co q) (mpMul (Yn β r n) (Ly β r)) = ratR.mul (pwR ratR (yv β r q) n) (yv β r q)
    rw [evP_mul, ev_Y q n, ev_L]
    rfl

theorem v_Y : ∀ n, MPIdent.VarsLt 4 (Yn β r n)
  | 0 => MPIdent.vl_C 4 _
  | n + 1 => MPIdent.vl_mul (v_L β r) (v_Y n)

theorem d_Y : ∀ n, DegLe n (Yn β r n)
  | 0 => PolyMap.dg_c 0 _
  | n + 1 => dg_mul n 1 _ (d_L β r) _ (d_Y n)

theorem dv_L (e : V3 Q) (q : H4 Q) : dP (co q) (dl e q) (Ly β r) = ratR.neg (ratR.mul β (ratR.add (dot ratR e q.v) (dot ratR e q.v))) := by
  show ratR.add (ratR.mul β (ratR.add (ratR.mul q.w ratR.zero) (ratR.mul (ratR.add (ratR.add (ratR.mul ratR.zero q.w) (ratR.neg (dot ratR e q.v))) (ratR.add (ratR.mul ratR.zero q.w) (ratR.neg (dot ratR e q.v)))) ratR.one)))
    (ratR.add (ratR.mul r ratR.zero) ratR.zero) = _
  generalize dot ratR e q.v = d
  generalize q.w = y
  lib_ring

/-- **the derivative of y^(n+1)** -/
theorem dv_y (e : V3 Q) (q : H4 Q) : ∀ n, dP (co q) (dl e q) (Yn β r (n + 1)) =
    ratR.neg (ratR.mul (cN ratR (n + 1)) (ratR.mul (pwR ratR (yv β r q) n) (ratR.mul β (ratR.add (dot ratR e q.v) (dot ratR e q.v)))))
  | 0 => by
    show dP (co q) (dl e q) (mpMul (mpC ratR.one) (Ly β r)) = ratR.neg (ratR.mul (ratR.add ratR.one ratR.zero) (ratR.mul ratR.one _))
    rw [dP_mul, dv_L, ev_L]
    show ratR.add (ratR.mul (ratR.add (ratR.mul ratR.one ratR.one) ratR.zero) _) (ratR.mul (ratR.add (ratR.mul ratR.one ratR.zero) ratR.zero) _) = _
    generalize ratR.mul β (ratR.add (dot ratR e q.v) (dot ratR e q.v)) = d
    generalize yv β r q = y
    lib_ring
  | n + 1 => by
    show dP (co q) (dl e q) (mpMul (Yn β r (n + 1)) (Ly β r)) = ratR.neg (ratR.mul (ratR.add ratR.one (cN ratR (n + 1))) (ratR.mul (ratR.mul (pwR ratR (yv β r q) n) (yv β r q)) _))
    rw [dP_mul, dv_L, ev_L, dv_y e q n, ev_Y]
    show ratR.add (ratR.mul (ratR.mul (pwR ratR (yv β r q) n) (yv β r q)) _) _ = _
    generalize ratR.mul β (ratR.add (dot ratR e q.v) (dot ratR e q.v)) = d
    generalize yv β r q = y
    generalize pwR ratR y n = p
    generalize cN ratR (n + 1) = c
    lib_ring
end

section
variable (β r : Q) (A : H4 Q) (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hw : ∀ f, Pd D f → Li ratR (unG ratR) w l f)

/-- Σ (Re u A) y^n -/
def Nw (n : Nat) : Q := I ratR w l (fun u => ratR.mul (qm ratR u.1 A).w (pwR ratR (yv β r (qm ratR u.1 A)) n))
/-- Σ |Im u A|² y^n -/
def Nv (n : Nat) : Q := I ratR w l (fun u => ratR.mul (nr ratR (qm ratR u.1 A).v) (pwR ratR (yv β r (qm ratR u.1 A)) n))

include hw in
/-- **the powers, one direction** -/
theorem pow (e : V3 Q) (he : nr ratR e = ratR.one) (n : Nat) (h : n + 2 ≤ D) :
    Nw β r A w l (n + 1) = ratR.mul (ratR.mul (cN ratR (n + 1)) β) (I ratR w l (fun u => ratR.mul (ratR.mul (dot ratR e (qm ratR u.1 A).v) (dot ratR e (qm ratR u.1 A).v)) (pwR ratR (yv β r (qm ratR u.1 A)) n))) := by
  have q := size_A e he A w l D hw (n + 1) (Yn β r (n + 1)) (v_Y β r _) (d_Y β r _) (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 (n + 1))) h)
  have a : I ratR w l (fun u => ratR.mul (dot ratR e (qm ratR u.1 A).v) (dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) (Yn β r (n + 1)))) =
      ratR.mul (ratR.neg (ratR.add (ratR.mul (cN ratR (n + 1)) β) (ratR.mul (cN ratR (n + 1)) β))) (I ratR w l (fun u => ratR.mul (ratR.mul (dot ratR e (qm ratR u.1 A).v) (dot ratR e (qm ratR u.1 A).v)) (pwR ratR (yv β r (qm ratR u.1 A)) n))) := by
    rw [← I_c]
    refine I_cg ratR w l _ _ (fun u => ?_)
    rw [dv_y]
    generalize dot ratR e (qm ratR u.1 A).v = d
    generalize pwR ratR (yv β r (qm ratR u.1 A)) n = p
    generalize cN ratR (n + 1) = c
    lib_ring
  have b : I ratR w l (fun u => ratR.mul (ratR.add (qm ratR u.1 A).w (qm ratR u.1 A).w) (evP (co (qm ratR u.1 A)) (Yn β r (n + 1)))) = ratR.mul (ratR.add ratR.one ratR.one) (Nw β r A w l (n + 1)) := by
    unfold Nw
    rw [← I_c]
    refine I_cg ratR w l _ _ (fun u => ?_)
    rw [ev_Y]
    generalize pwR ratR (yv β r (qm ratR u.1 A)) (n + 1) = p
    generalize (qm ratR u.1 A).w = y
    lib_ring
  rw [a, b] at q
  apply halve
  revert q
  generalize I ratR w l (fun u => ratR.mul (ratR.mul (dot ratR e (qm ratR u.1 A).v) (dot ratR e (qm ratR u.1 A).v)) (pwR ratR (yv β r (qm ratR u.1 A)) n)) = x
  generalize Nw β r A w l (n + 1) = y
  generalize ratR.mul (cN ratR (n + 1)) β = c
  intro q
  have s : ratR.add y y = ratR.neg (ratR.neg (ratR.mul (ratR.add ratR.one ratR.one) y)) := by lib_ring
  rw [s, ← q]
  lib_ring

include hw in
/-- the three directions together -/
theorem pow3 (n : Nat) (h : n + 2 ≤ D) : ratR.mul t3 (Nw β r A w l (n + 1)) = ratR.mul (ratR.mul (cN ratR (n + 1)) β) (Nv β r A w l n) := by
  have a := pow β r A w l D hw e1 h1 n h
  have b := pow β r A w l D hw e2 h2 n h
  have c := pow β r A w l D hw e3 h3 n h
  have s : ratR.mul t3 (Nw β r A w l (n + 1)) = ratR.add (Nw β r A w l (n + 1)) (ratR.add (Nw β r A w l (n + 1)) (Nw β r A w l (n + 1))) := by
    unfold t3
    generalize Nw β r A w l (n + 1) = y
    lib_ring
  rw [s]
  refine (congr (congrArg ratR.add a) (congr (congrArg ratR.add b) c)).trans ?_
  have f : ∀ c x y z : Q, ratR.add (ratR.mul c x) (ratR.add (ratR.mul c y) (ratR.mul c z)) = ratR.mul c (ratR.add x (ratR.add y z)) := fun c x y z => by lib_ring
  rw [f, ← I_ad, ← I_ad]
  refine congrArg _ (I_cg ratR w l _ _ (fun u => ?_))
  generalize pwR ratR (yv β r (qm ratR u.1 A)) n = p
  cases qm ratR u.1 A with | mk q0 qv =>
  cases qv with | mk x y z =>
  dsimp only [nr, dot, e1, e2, e3]
  lib_ring

include hw in
/-- **the gradient against the action, with the weight of the whole action up to any order** -/
theorem rest (c : Nat → Q) (hc : ∀ n, ratR.mul (cN ratR (n + 1)) (c (n + 1)) = c n) : ∀ N, N + 2 ≤ D →
    ratR.mul t3 (I ratR w l (fun u => ratR.mul (qm ratR u.1 A).w (se c (yv β r (qm ratR u.1 A)) (N + 1)))) =
      ratR.mul β (I ratR w l (fun u => ratR.mul (nr ratR (qm ratR u.1 A).v) (se c (yv β r (qm ratR u.1 A)) N))) := by
  have di : ∀ t x y : Q, ratR.mul t (ratR.add x y) = ratR.add (ratR.mul t x) (ratR.mul t y) := fun t x y => by lib_ring
  have sp : ∀ (f : Un ratR → Q) N, I ratR w l (fun u => ratR.mul (f u) (se c (yv β r (qm ratR u.1 A)) (N + 1))) =
      ratR.add (I ratR w l (fun u => ratR.mul (f u) (se c (yv β r (qm ratR u.1 A)) N))) (ratR.mul (c (N + 1)) (I ratR w l (fun u => ratR.mul (f u) (pwR ratR (yv β r (qm ratR u.1 A)) (N + 1))))) := fun f N => by
    rw [← I_c, ← I_ad]
    refine I_cg ratR w l _ _ (fun u => ?_)
    show ratR.mul (f u) (ratR.add (se c (yv β r (qm ratR u.1 A)) N) (ratR.mul (c (N + 1)) (pwR ratR (yv β r (qm ratR u.1 A)) (N + 1)))) = _
    generalize pwR ratR (yv β r (qm ratR u.1 A)) (N + 1) = p
    generalize se c (yv β r (qm ratR u.1 A)) N = s
    generalize f u = y
    generalize c (N + 1) = d
    lib_ring
  have z0 : ∀ f : Un ratR → Q, I ratR w l (fun u => ratR.mul (f u) (se c (yv β r (qm ratR u.1 A)) 0)) = ratR.mul (c 0) (I ratR w l (fun u => ratR.mul (f u) (pwR ratR (yv β r (qm ratR u.1 A)) 0))) := fun f => by
    rw [← I_c]
    refine I_cg ratR w l _ _ (fun u => ?_)
    show ratR.mul (f u) (c 0) = ratR.mul (c 0) (ratR.mul (f u) ratR.one)
    generalize f u = y
    generalize c 0 = d
    lib_ring
  have co : ∀ N, N + 2 ≤ D → ratR.mul t3 (ratR.mul (c (N + 1)) (Nw β r A w l (N + 1))) = ratR.mul β (ratR.mul (c N) (Nv β r A w l N)) := fun N h => by
    have a : ratR.mul t3 (ratR.mul (c (N + 1)) (Nw β r A w l (N + 1))) = ratR.mul (c (N + 1)) (ratR.mul t3 (Nw β r A w l (N + 1))) := by
      generalize Nw β r A w l (N + 1) = y
      generalize t3 = t
      lib_ring
    have b : ratR.mul (c (N + 1)) (ratR.mul (ratR.mul (cN ratR (N + 1)) β) (Nv β r A w l N)) = ratR.mul (ratR.mul (cN ratR (N + 1)) (c (N + 1))) (ratR.mul β (Nv β r A w l N)) := by
      generalize Nv β r A w l N = y
      generalize cN ratR (N + 1) = t
      lib_ring
    rw [a, pow3 β r A w l D hw N h, b, hc]
    generalize Nv β r A w l N = y
    lib_ring
  intro N
  induction N with
  | zero =>
    intro h
    have m : I ratR w l (fun u => ratR.mul (qm ratR u.1 A).w (pwR ratR (yv β r (qm ratR u.1 A)) 0)) = ratR.zero := by
      refine Eq.trans (I_cg ratR w l _ _ (fun u => ?_)) (mom1 A w l D hw (Nat.le_trans (Nat.le_add_left 1 1) h))
      exact ratR.mul_comm _ _
    rw [sp (fun u => (qm ratR u.1 A).w) 0, z0 (fun u => (qm ratR u.1 A).w), z0 (fun u => nr ratR (qm ratR u.1 A).v), m, di]
    have o : ratR.mul t3 (ratR.mul (c 0) ratR.zero) = ratR.zero := by
      generalize t3 = t
      generalize c 0 = d
      lib_ring
    rw [o, ratR.zero_add]
    exact co 0 h
  | succ N ih =>
    intro h
    have k := ih (Nat.le_trans (Nat.le_succ _) h)
    have k2 := co (N + 1) h
    rw [sp (fun u => (qm ratR u.1 A).w) (N + 1), sp (fun u => nr ratR (qm ratR u.1 A).v) N, di, di, k]
    exact congrArg _ k2
end

end GradRest
#print axioms GradRest.dM_app
#print axioms GradRest.dP_app
#print axioms GradRest.dP_sc
#print axioms GradRest.dP_mul
#print axioms GradRest.ev_L
#print axioms GradRest.v_L
#print axioms GradRest.d_L
#print axioms GradRest.ev_Y
#print axioms GradRest.v_Y
#print axioms GradRest.d_Y
#print axioms GradRest.dv_L
#print axioms GradRest.dv_y
#print axioms GradRest.pow
#print axioms GradRest.pow3
#print axioms GradRest.rest

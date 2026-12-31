/-
  ym/FieldId — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l8a): the integration by parts for any polynomial vector field on the configurations.
  The action is y = β Re (x_i A) + r at the link i, with A and r free of the link i; X_e is the component of Im (x_i A) along e, so − 2 β X_e is the derivative of y.
    one_f     one link: Σ D_e(P) y^(n+1) = (n + 1) β Σ P (2 X_e) y^n
    ser       **Σ D_e(P) E_(N+1)(y) = β Σ P (2 X_e) E_N(y)** for every polynomial P in the coordinates of the link
    cfg       **the same for a component F of a field which may depend on all the links**, when it is a polynomial in the link i for fixed values at the others
    all       **the sum over the components: Σ (div F) E_(N+1)(y) = β Σ (F · ∇) E_N(y)**
  This is the identity needed for the field along the gradient flow; that field is not constructed here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkAt

namespace FieldId

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono TwistGap SheetSum GroupMv SliceGp PolyInv LinkInv LinkPart LinkGrad GradRest LinkAt
open CubLink (DegLe)
open LinkIntegral (pwR)
open SU2Char (cN)

section
variable (e : V3 Q) (he : nr ratR e = ratR.one) (β r : Q) (A : H4 Q) (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hw : ∀ f, Pd D f → Li ratR (unG ratR) w l f)

/-- 2 X_e -/
def tx (q : H4 Q) : Q := ratR.add (dot ratR e q.v) (dot ratR e q.v)

include he hw in
/-- **one power** -/
theorem one_f (a n : Nat) (P : MP) (vP : MPIdent.VarsLt 4 P) (gP : DegLe a P) (h : a + (n + 1) ≤ D) :
    I ratR w l (fun u => ratR.mul (dP (co u.1) (dl e u.1) P) (pwR ratR (yv β r (qm ratR u.1 A)) (n + 1))) =
      ratR.mul (ratR.mul (cN ratR (n + 1)) β) (I ratR w l (fun u => ratR.mul (ratR.mul (evP (co u.1) P) (tx e (qm ratR u.1 A))) (pwR ratR (yv β r (qm ratR u.1 A)) n))) := by
  obtain ⟨k, hp⟩ := ex_P e he P
  obtain ⟨k', hs⟩ := ex_A e he A (Yn β r (n + 1))
  obtain ⟨T, vT, dT, eT⟩ := pd_A A (n + 1) (Yn β r (n + 1)) (v_Y β r _) (d_Y β r _)
  have q := HaarPart.byp w l (mv e he) k k' _ _ _ _ hp hs (fun t => hw (fun u => ratR.mul (evP (co u.1) P) (evP (co (qm ratR u.1 A)) (Yn β r (n + 1))))
    ⟨mpMul P T, MPIdent.vl_mul vT vP, PolyMap.dg_le _ _ h _ (dg_mul a (n + 1) T dT P gP), fun u =>
      (congrArg (ratR.mul (evP (co u.1) P)) (eT u)).trans (evP_mul (co u.1) P T).symm⟩ (gt e he t))
  have a1 : I ratR w l (fun u => ratR.mul (dP (co u.1) (dl e u.1) P) (evP (co (qm ratR u.1 A)) (Yn β r (n + 1)))) =
      I ratR w l (fun u => ratR.mul (dP (co u.1) (dl e u.1) P) (pwR ratR (yv β r (qm ratR u.1 A)) (n + 1))) := I_cg ratR w l _ _ (fun u => by rw [ev_Y])
  rw [← a1, q]
  have b : I ratR w l (fun u => ratR.mul (evP (co u.1) P) (dP (co (qm ratR u.1 A)) (dl e (qm ratR u.1 A)) (Yn β r (n + 1)))) =
      ratR.mul (ratR.neg (ratR.mul (cN ratR (n + 1)) β)) (I ratR w l (fun u => ratR.mul (ratR.mul (evP (co u.1) P) (tx e (qm ratR u.1 A))) (pwR ratR (yv β r (qm ratR u.1 A)) n))) := by
    rw [← I_c]
    refine I_cg ratR w l _ _ (fun u => ?_)
    rw [dv_y]
    unfold tx
    generalize dot ratR e (qm ratR u.1 A).v = d
    generalize pwR ratR (yv β r (qm ratR u.1 A)) n = p
    generalize cN ratR (n + 1) = c
    generalize evP (co u.1) P = z
    lib_ring
  rw [b]
  generalize I ratR w l (fun u => ratR.mul (ratR.mul (evP (co u.1) P) (tx e (qm ratR u.1 A))) (pwR ratR (yv β r (qm ratR u.1 A)) n)) = x
  generalize ratR.mul (cN ratR (n + 1)) β = c
  lib_ring

include he hw in
/-- **the partial sums of the weight** -/
theorem ser (c : Nat → Q) (hc : ∀ n, ratR.mul (cN ratR (n + 1)) (c (n + 1)) = c n) (a : Nat) (P : MP) (vP : MPIdent.VarsLt 4 P) (gP : DegLe a P) :
    ∀ N, a + (N + 1) ≤ D →
      I ratR w l (fun u => ratR.mul (dP (co u.1) (dl e u.1) P) (se c (yv β r (qm ratR u.1 A)) (N + 1))) =
        ratR.mul β (I ratR w l (fun u => ratR.mul (ratR.mul (evP (co u.1) P) (tx e (qm ratR u.1 A))) (se c (yv β r (qm ratR u.1 A)) N))) := by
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
  have st : ∀ N, a + (N + 1) ≤ D → ratR.mul (c (N + 1)) (I ratR w l (fun u => ratR.mul (dP (co u.1) (dl e u.1) P) (pwR ratR (yv β r (qm ratR u.1 A)) (N + 1)))) =
      ratR.mul β (ratR.mul (c N) (I ratR w l (fun u => ratR.mul (ratR.mul (evP (co u.1) P) (tx e (qm ratR u.1 A))) (pwR ratR (yv β r (qm ratR u.1 A)) N)))) := fun N h => by
    rw [one_f e he β r A w l D hw a N P vP gP h]
    generalize I ratR w l (fun u => ratR.mul (ratR.mul (evP (co u.1) P) (tx e (qm ratR u.1 A))) (pwR ratR (yv β r (qm ratR u.1 A)) N)) = x
    have g : ratR.mul (c (N + 1)) (ratR.mul (ratR.mul (cN ratR (N + 1)) β) x) = ratR.mul β (ratR.mul (ratR.mul (cN ratR (N + 1)) (c (N + 1))) x) := by
      generalize cN ratR (N + 1) = t
      generalize c (N + 1) = d
      lib_ring
    rw [g, hc]
  intro N
  induction N with
  | zero =>
    intro h
    have m : I ratR w l (fun u => ratR.mul (dP (co u.1) (dl e u.1) P) (pwR ratR (yv β r (qm ratR u.1 A)) 0)) = ratR.zero := by
      refine Eq.trans (I_cg ratR w l _ _ (fun u => ?_)) (zero e he w l D hw P vP (PolyMap.dg_le _ _ (Nat.le_trans (Nat.le_add_right a 1) h) _ gP))
      exact (ratR.mul_comm _ _).trans (ratR.one_mul _)
    rw [sp (fun u => dP (co u.1) (dl e u.1) P) 0, z0 (fun u => dP (co u.1) (dl e u.1) P), z0 (fun u => ratR.mul (evP (co u.1) P) (tx e (qm ratR u.1 A))), m]
    have o : ratR.mul (c 0) ratR.zero = ratR.zero := by
      generalize c 0 = d
      lib_ring
    rw [o, ratR.zero_add]
    exact st 0 h
  | succ N ih =>
    intro h
    have k := ih (Nat.le_trans (Nat.le_succ _) h)
    rw [sp (fun u => dP (co u.1) (dl e u.1) P) (N + 1), sp (fun u => ratR.mul (evP (co u.1) P) (tx e (qm ratR u.1 A))) N, di, k]
    exact congrArg _ (st (N + 1) h)
end

/-! ## configurations -/

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (w1 : sm ratR w l = ratR.one) (D : Nat) (hw : ∀ f, Pd D f → Li ratR (unG ratR) w l f)

/-- the action y at the link i -/
structure At (n i : Nat) (β : Q) (y : Cf ratR n → Q) (A : Cf ratR n → H4 Q) (r : Cf ratR n → Q) : Prop where
  hi : i < n
  hA : ∀ u x, A (LinkAt.st u n i x) = A x
  hr : ∀ u x, r (LinkAt.st u n i x) = r x
  hy : ∀ x, y x = ratR.add (ratR.mul β (qm ratR (vl ratR n x i) (A x)).w) (r x)

/-- a component of a field at the link i is a polynomial P x of degree ≤ a in this link -/
structure Cp (n i a : Nat) (P : Cf ratR n → MP) : Prop where
  hv : ∀ x, MPIdent.VarsLt 4 (P x)
  hd : ∀ x, DegLe a (P x)
  hP : ∀ u x, P (LinkAt.st u n i x) = P x

/-- its value and its derivative in the direction e -/
def Fv (n i : Nat) (P : Cf ratR n → MP) (x : Cf ratR n) : Q := evP (co (vl ratR n x i)) (P x)
def Fd (n i : Nat) (e : V3 Q) (P : Cf ratR n → MP) (x : Cf ratR n) : Q := dP (co (vl ratR n x i)) (dl e (vl ratR n x i)) (P x)

include w1 hw in
/-- **a component which may depend on all the links** -/
theorem cfg (n i a : Nat) (β : Q) (y : Cf ratR n → Q) (A : Cf ratR n → H4 Q) (r : Cf ratR n → Q) (h : At n i β y A r)
    (e : V3 Q) (he : nr ratR e = ratR.one) (P : Cf ratR n → MP) (hP : Cp n i a P)
    (c : Nat → Q) (hc : ∀ n, ratR.mul (cN ratR (n + 1)) (c (n + 1)) = c n) (N : Nat) (hN : a + (N + 1) ≤ D) :
    I ratR (wn w n) (ln l n) (fun x => ratR.mul (Fd n i e P x) (se c (y x) (N + 1))) =
      ratR.mul β (I ratR (wn w n) (ln l n) (fun x => ratR.mul (ratR.mul (Fv n i P x) (tx e (qm ratR (vl ratR n x i) (A x)))) (se c (y x) N))) := by
  rw [avg w l w1 n i (fun x => ratR.mul (Fd n i e P x) (se c (y x) (N + 1))),
    avg w l w1 n i (fun x => ratR.mul (ratR.mul (Fv n i P x) (tx e (qm ratR (vl ratR n x i) (A x)))) (se c (y x) N)), ← I_c]
  refine I_cg ratR _ _ _ _ (fun x => ?_)
  have k := ser e he β (r x) (A x) w l D hw c hc a (P x) (hP.hv x) (hP.hd x) N hN
  have ey : ∀ u, y (LinkAt.st u n i x) = yv β (r x) (qm ratR u.1 (A x)) := fun u => by
    rw [h.hy, vl_i u n i x h.hi, h.hA, h.hr]
    rfl
  refine Eq.trans (I_cg ratR w l _ _ (fun u => ?_)) (k.trans (congrArg _ (I_cg ratR w l _ _ (fun u => ?_))))
  · unfold Fd
    rw [vl_i u n i x h.hi, hP.hP, ey]
  · unfold Fv
    rw [vl_i u n i x h.hi, hP.hP, h.hA, ey]

/-- **the sum over the components** -/
theorem all {K B : Type} (W : B → Q) (L : List B) (β : Q) (d f : K → B → Q) (E1 E0 : B → Q) (h : ∀ k, I ratR W L (fun x => ratR.mul (d k x) (E1 x)) = ratR.mul β (I ratR W L (fun x => ratR.mul (f k x) (E0 x)))) :
    ∀ ks : List K, I ratR W L (fun x => ratR.mul (sm ratR (fun k => d k x) ks) (E1 x)) = ratR.mul β (I ratR W L (fun x => ratR.mul (sm ratR (fun k => f k x) ks) (E0 x)))
  | [] => by
    have z : ∀ g : B → Q, I ratR W L (fun x => ratR.mul ratR.zero (g x)) = ratR.zero := fun g => by
      rw [I_c]
      generalize I ratR W L g = x
      lib_ring
    show I ratR W L (fun x => ratR.mul ratR.zero (E1 x)) = ratR.mul β (I ratR W L (fun x => ratR.mul ratR.zero (E0 x)))
    rw [z, z]
    lib_ring
  | k :: ks => by
    have s : ∀ (g : K → B → Q) (E : B → Q), I ratR W L (fun x => ratR.mul (sm ratR (fun k => g k x) (k :: ks)) (E x)) =
        ratR.add (I ratR W L (fun x => ratR.mul (g k x) (E x))) (I ratR W L (fun x => ratR.mul (sm ratR (fun k => g k x) ks) (E x))) := fun g E => by
      rw [← I_ad]
      refine I_cg ratR W L _ _ (fun x => ?_)
      show ratR.mul (ratR.add (g k x) (sm ratR (fun k => g k x) ks)) (E x) = _
      generalize sm ratR (fun k => g k x) ks = t
      lib_ring
    rw [s, s, h k, all W L β d f E1 E0 h ks]
    lib_ring
end

end FieldId
#print axioms FieldId.one_f
#print axioms FieldId.ser
#print axioms FieldId.cfg
#print axioms FieldId.all

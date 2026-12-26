/-
  ym/TwoCost — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 24): the cost of ym/TwoLoop, exactly, for the Gaussian
  chain and for one link of SU(2).
  Gaussian chain: ac x n = Σ_{t<n} (x_t − x_{t+1})² + μ (x_t² + x_{t+1}²); s is a classical solution,
  (1 + μ) s_{t+1} − s_t = s_{t+2} − (1 + μ) s_{t+1}; the path x is moved by s and the path u by −s.
    total     ac(x+s) + ac(u−s) − ac x − ac u = 2 (s_n + x_n − u_n) P_n − 2 (s_0 + x_0 − u_0) P_0, P_t = s_{t+1} − (1 + μ) s_t
    closed    **for closed paths x at y and u at z, s_0 = 0, s_n = z − y, the cost is 2 (z − y) s_1, the same for every pair of paths**
  So in the Gaussian model the cost of ym/TwoLoop has no fluctuation: its mean is its value.
  One link of SU(2): S(x,y) = re x y*, E(x,y) the vector part of y* x (the electric field), r = g h* for commuting displacements g, h:
    link      **S(xg, yh) + S(ug*, vh*) = re r (S(x,y) + S(u,v)) + (E(u,v) − E(x,y)) · r**
  The first order is the difference of the electric fields of the two paths.  Its mean over the pairs of paths is not bounded here.
  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwoLoop

namespace TwoCost

open YMChain QBinom UVRec TwistGap SheetSum RectStokes StepCost

variable {R : Type} (K : DetChain.CRing R)

section
variable (μ : R)

def sr (a : R) : R := K.mul a a
/-- the action of n steps -/
def ac (x : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (ac x n) (K.add (sr K (K.add (x n) (K.neg (x (n + 1))))) (K.mul μ (K.add (sr K (x n)) (sr K (x (n + 1))))))
/-- the momentum -/
def P (s : Nat → R) (t : Nat) : R := K.add (s (t + 1)) (K.neg (K.mul (K.add K.one μ) (s t)))
def dbl (a : R) : R := K.add a a

variable (s : Nat → R) (hs : ∀ t, K.add (K.mul (K.add K.one μ) (s (t + 1))) (K.neg (s t)) = P K μ s (t + 1))

include hs in
/-- **the total cost depends on the ends only** -/
theorem total (x u : Nat → R) : ∀ n,
    K.add (K.add (ac K μ (fun t => K.add (x t) (s t)) n) (ac K μ (fun t => K.add (u t) (K.neg (s t))) n)) (K.neg (K.add (ac K μ x n) (ac K μ u n))) =
      K.add (dbl K (K.mul (K.add (s n) (K.add (x n) (K.neg (u n)))) (P K μ s n))) (K.neg (dbl K (K.mul (K.add (s 0) (K.add (x 0) (K.neg (u 0)))) (P K μ s 0))))
  | 0 => by
    show K.add (K.add K.zero K.zero) (K.neg (K.add K.zero K.zero)) = _
    generalize dbl K (K.mul (K.add (s 0) (K.add (x 0) (K.neg (u 0)))) (P K μ s 0)) = q
    lib_ring
  | n + 1 => by
    have i := total x u n
    have e : ∀ a b c d a' b' c' d' : R, K.add (K.add (K.add a a') (K.add b b')) (K.neg (K.add (K.add c c') (K.add d d'))) =
        K.add (K.add (K.add a b) (K.neg (K.add c d))) (K.add (K.add a' b') (K.neg (K.add c' d'))) := fun a b c d a' b' c' d' => by lib_ring
    show K.add (K.add (K.add (ac K μ (fun t => K.add (x t) (s t)) n) _) (K.add (ac K μ (fun t => K.add (u t) (K.neg (s t))) n) _)) (K.neg (K.add (K.add (ac K μ x n) _) (K.add (ac K μ u n) _))) = _
    rw [e, i, ← hs n]
    generalize dbl K (K.mul (K.add (s 0) (K.add (x 0) (K.neg (u 0)))) (P K μ s 0)) = z
    unfold P dbl sr
    dsimp only
    generalize s n = a
    generalize s (n + 1) = b
    generalize x n = c
    generalize x (n + 1) = d
    generalize u n = f
    generalize u (n + 1) = g
    lib_ring

include hs in
/-- **closed paths** -/
theorem closed (x u : Nat → R) (n : Nat) (y z : R) (x0 : x 0 = y) (xn : x n = y) (u0 : u 0 = z) (un : u n = z) (s0 : s 0 = K.zero) (sn : s n = K.add z (K.neg y)) :
    K.add (K.add (ac K μ (fun t => K.add (x t) (s t)) n) (ac K μ (fun t => K.add (u t) (K.neg (s t))) n)) (K.neg (K.add (ac K μ x n) (ac K μ u n))) =
      dbl K (K.mul (K.add z (K.neg y)) (s 1)) := by
  rw [total K μ s hs x u n, x0, xn, u0, un, s0, sn]
  have p : P K μ s 0 = s 1 := by
    show K.add (s 1) (K.neg (K.mul (K.add K.one μ) (s 0))) = s 1
    rw [s0]
    generalize s 1 = a
    lib_ring
  rw [p]
  generalize P K μ s n = q
  generalize s 1 = a
  unfold dbl
  lib_ring

end

/-! ## one link of SU(2) -/

/-- the electric field -/
def El (x y : H4 R) : V3 R := (qm K (qc K y) x).v

theorem two (a b r : H4 R) : K.add (qm K a r).w (qm K b (qc K r)).w = K.add (K.mul r.w (K.add a.w b.w)) (dot K (ad K b.v (ng K a.v)) r.v) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 u =>
  cases u
  cases r with | mk r0 w =>
  cases w
  dsimp only [qm, qc, dot, ad, ng]
  lib_ring

/-- **the two links moved in opposite directions** -/
theorem link (x y u v g h : H4 R) (cm : qm K g (qc K h) = qm K (qc K h) g) :
    K.add (S K (qm K x g) (qm K y h)) (S K (qm K u (qc K g)) (qm K v (qc K h))) =
      K.add (K.mul (qm K g (qc K h)).w (K.add (S K x y) (S K u v))) (dot K (ad K (El K u v) (ng K (El K x y))) (qm K g (qc K h)).v) := by
  have e : qm K (qc K g) (qc K (qc K h)) = qc K (qm K g (qc K h)) := by
    rw [cm, qc_qm]
  rw [S_mv, S_mv, e, two, S_q K x y, S_q K u v]
  rfl

/-- the same path twice: the first order vanishes -/
theorem link_same (x y g h : H4 R) (cm : qm K g (qc K h) = qm K (qc K h) g) :
    K.add (S K (qm K x g) (qm K y h)) (S K (qm K x (qc K g)) (qm K y (qc K h))) = K.mul (qm K g (qc K h)).w (K.add (S K x y) (S K x y)) := by
  rw [link K x y x y g h cm]
  have z : dot K (ad K (El K x y) (ng K (El K x y))) (qm K g (qc K h)).v = K.zero := by
    generalize El K x y = a
    generalize (qm K g (qc K h)).v = b
    cases a
    cases b
    dsimp only [dot, ad, ng]
    lib_ring
  rw [z]
  lib_ring

end TwoCost

#print axioms TwoCost.total
#print axioms TwoCost.closed
#print axioms TwoCost.link
#print axioms TwoCost.link_same

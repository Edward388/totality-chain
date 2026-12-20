/-
  ym/VMomBd — T45, G78m 6f-A′-2c: the variance of the weights Q^(c²) on |c| ≤ N from above and below, by Laurent polynomials
  in Q^(2c) (exact moments).  r = Q⁻¹, Y_k(c) = r^(2kc) + Q^(2kc), ω_k = r^(2k) + Q^(2k) − 2, u(c) = Y₁(c) − 2 = (r^c − Q^c)² ≥ 0.
    up_pt    10 ω₁ω₂ω₃·c² ≤ 15ω₂ω₃(Y₁ − 2) − 6ω₁ω₃(Y₂ − 2) + ω₁ω₂(Y₃ − 2)      (second difference: Y₃ − 6Y₂ + 15Y₁ − 20 = u³)
    lo_pt    4ω₂(Y₁ − 2) − ω₁(Y₂ − 2) ≤ 3 ω₁ω₂·c²                             (second difference: 6 − 4Y₁ + Y₂ = u²)
    m1, m2, m3   Q^(k²)·Σ Q^(c²)Y_k(c) = 2·Σ Q^(c²) + boundary terms Q^((N+j)²) (exact)
    V_up, V_lo   the two bounds summed over |c| ≤ N
  Lean 4 core only, no axioms.
-/
import ym.VLrRec
import ym.HeatGoodL
import ym.GaussVar
import ym.GaussMom
import ym.QuatUnit

namespace VMomBd

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a convex sequence with M(0) = 0 and M(1) ≥ 0 is nonnegative -/
theorem convex (M D : Nat → R) (h0 : M 0 = K.zero) (h1 : O.le K.zero (M 1)) (hD : ∀ c, O.le K.zero (D c))
    (e : ∀ c, K.add (M (c + 2)) (M c) = K.add (K.mul (K.add K.one K.one) (M (c + 1))) (D c)) :
    ∀ c, O.le K.zero (M c) ∧ O.le (M c) (M (c + 1))
  | 0 => ⟨by rw [h0]; exact O.le_refl _, by rw [h0]; exact h1⟩
  | c + 1 => by
    have ih := convex M D h0 h1 hD e c
    refine ⟨O.le_trans _ _ _ ih.1 ih.2, ?_⟩
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ih.2) (hD c)) (R2aAbs.leq K O _ _ ?_)
    have e' : M (c + 2) = K.add (K.add (K.mul (K.add K.one K.one) (M (c + 1))) (D c)) (K.neg (M c)) := by
      rw [← e c]
      generalize M (c + 2) = a
      generalize M c = b
      lib_ring
    show _ = K.add (M (c + 2)) (K.neg (M (c + 1)))
    rw [e']
    generalize M (c + 1) = a
    generalize M c = b
    generalize D c = d
    lib_ring

section pt
variable (Q r : R) (hr : K.mul Q r = K.one)

def Y (k c : Nat) : R := K.add (pwR K r (2 * k * c)) (pwR K Q (2 * k * c))
def om (k : Nat) : R := K.add (K.add (pwR K r (2 * k)) (pwR K Q (2 * k))) (K.neg (cN K 2))

include hr in
theorem inv : ∀ n, K.mul (pwR K Q n) (pwR K r n) = K.one
  | 0 => K.one_mul _
  | n + 1 => by
    show K.mul (K.mul (pwR K Q n) Q) (K.mul (pwR K r n) r) = K.one
    have e : K.mul (K.mul (pwR K Q n) Q) (K.mul (pwR K r n) r) = K.mul (K.mul (pwR K Q n) (pwR K r n)) (K.mul Q r) := by
      generalize pwR K Q n = a
      generalize pwR K r n = b
      lib_ring
    rw [e, inv n, hr, K.one_mul]

theorem Y0 (k : Nat) : Y K Q r k 0 = cN K 2 := by
  show K.add K.one K.one = K.add K.one (K.add K.one K.zero)
  lib_ring

theorem Y1 (k : Nat) : Y K Q r k 1 = K.add (om K Q r k) (cN K 2) := by
  unfold Y om
  rw [Nat.mul_one]
  generalize cN K 2 = t
  lib_ring

include hr in
/-- Y_k(c+2) + Y_k(c) = (ω_k + 2)·Y_k(c+1) -/
theorem Yrec (k c : Nat) : K.add (Y K Q r k (c + 2)) (Y K Q r k c)
    = K.add (K.mul (om K Q r k) (Y K Q r k (c + 1))) (K.mul (K.add K.one K.one) (Y K Q r k (c + 1))) := by
  have i := inv K Q r hr (2 * k)
  have e1 : ∀ y : R, pwR K y (2 * k * (c + 1)) = K.mul (pwR K y (2 * k * c)) (pwR K y (2 * k)) := fun y => by
    rw [← GKS.pwR_add]
    rfl
  have e2 : ∀ y : R, pwR K y (2 * k * (c + 2)) = K.mul (K.mul (pwR K y (2 * k * c)) (pwR K y (2 * k))) (pwR K y (2 * k)) := fun y => by
    rw [← GKS.pwR_add, ← GKS.pwR_add]
    rfl
  unfold Y om
  rw [e1, e1, e2, e2]
  generalize pwR K r (2 * k * c) = a
  generalize pwR K Q (2 * k * c) = b
  generalize pwR K r (2 * k) = s at i ⊢
  generalize pwR K Q (2 * k) = t at i ⊢
  have f : K.add (K.mul (K.add (K.add s t) (K.neg (cN K 2))) (K.add (K.mul a s) (K.mul b t))) (K.mul (K.add K.one K.one) (K.add (K.mul a s) (K.mul b t)))
      = K.add (K.add (K.mul (K.mul a s) s) (K.mul (K.mul b t) t)) (K.mul (K.mul t s) (K.add a b)) := by
    unfold SU2Char.cN
    ring_z
  rw [f, i]
  lib_ring

/-- u(c) = (r^c − Q^c)² -/
def u (c : Nat) : R := K.mul (K.add (pwR K r c) (K.neg (pwR K Q c))) (K.add (pwR K r c) (K.neg (pwR K Q c)))

include hr in
theorem u_eqs (c : Nat) : K.add (K.add (Y K Q r 3 c) (K.neg (K.mul (cN K 6) (Y K Q r 2 c)))) (K.mul (cN K 15) (Y K Q r 1 c))
      = K.add (cN K 20) (K.mul (K.mul (u K Q r c) (u K Q r c)) (u K Q r c))
    ∧ K.add (K.mul (cN K 4) (Y K Q r 1 c)) (K.neg (Y K Q r 2 c)) = K.add (cN K 6) (K.neg (K.mul (u K Q r c) (u K Q r c))) := by
  have i := inv K Q r hr c
  have p : ∀ (y : R) (k : Nat), pwR K y (2 * k * c) = pwR K (pwR K y c) (2 * k) := fun y k => by
    rw [Nat.mul_comm, GaussMom.pw_pow]
  unfold Y u
  rw [p, p, p, p, p, p]
  generalize pwR K r c = a at i ⊢
  generalize pwR K Q c = b at i ⊢
  have i' : K.mul a b = K.one := by rw [K.mul_comm]; exact i
  constructor
  · show K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one a) a) a) a) a) a) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one b) b) b) b) b) b))
        (K.neg (K.mul (cN K 6) (K.add (K.mul (K.mul (K.mul (K.mul K.one a) a) a) a) (K.mul (K.mul (K.mul (K.mul K.one b) b) b) b)))))
        (K.mul (cN K 15) (K.add (K.mul (K.mul K.one a) a) (K.mul (K.mul K.one b) b))) = _
    have f : K.mul (K.mul (K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) (K.mul (K.add a (K.neg b)) (K.add a (K.neg b)))) (K.mul (K.add a (K.neg b)) (K.add a (K.neg b)))
        = K.add (K.add (K.add (K.mul (K.mul (K.mul a a) (K.mul a a)) (K.mul a a)) (K.mul (K.mul (K.mul b b) (K.mul b b)) (K.mul b b)))
            (K.neg (K.mul (cN K 6) (K.mul (K.mul a b) (K.add (K.mul (K.mul a a) (K.mul a a)) (K.mul (K.mul b b) (K.mul b b)))))))
          (K.add (K.mul (cN K 15) (K.mul (K.mul (K.mul a b) (K.mul a b)) (K.add (K.mul a a) (K.mul b b)))) (K.neg (K.mul (cN K 20) (K.mul (K.mul a b) (K.mul (K.mul a b) (K.mul a b)))))) := by
      unfold SU2Char.cN
      ring_z
    rw [f, i']
    generalize cN K 20 = c20
    generalize cN K 15 = c15
    generalize cN K 6 = c6
    ring_z
  · show K.add (K.mul (cN K 4) (K.add (K.mul (K.mul K.one a) a) (K.mul (K.mul K.one b) b)))
        (K.neg (K.add (K.mul (K.mul (K.mul (K.mul K.one a) a) a) a) (K.mul (K.mul (K.mul (K.mul K.one b) b) b) b))) = _
    have f : K.mul (K.mul (K.add a (K.neg b)) (K.add a (K.neg b))) (K.mul (K.add a (K.neg b)) (K.add a (K.neg b)))
        = K.add (K.add (K.add (K.mul (K.mul a a) (K.mul a a)) (K.mul (K.mul b b) (K.mul b b))) (K.neg (K.mul (cN K 4) (K.mul (K.mul a b) (K.add (K.mul a a) (K.mul b b))))))
          (K.mul (cN K 6) (K.mul (K.mul a b) (K.mul a b))) := by
      unfold SU2Char.cN
      ring_z
    rw [f, i']
    generalize cN K 4 = c4
    generalize cN K 6 = c6
    ring_z

include hr in
theorem u_nn (c : Nat) : O.le K.zero (u K Q r c) := QuatUnit.sq_nn K O _

include hr in
theorem om_u (k : Nat) : om K Q r k = u K Q r k := by
  have i := inv K Q r hr k
  unfold om u
  rw [show 2 * k = k + k by lib_nat, GKS.pwR_add, GKS.pwR_add]
  generalize pwR K r k = a at i ⊢
  generalize pwR K Q k = b at i ⊢
  have f : K.mul (K.add a (K.neg b)) (K.add a (K.neg b)) = K.add (K.add (K.mul a a) (K.mul b b)) (K.neg (K.mul (cN K 2) (K.mul b a))) := by
    unfold SU2Char.cN
    lib_ring
  rw [f, i]
  generalize cN K 2 = t
  lib_ring

/-- the upper Laurent polynomial -/
def LU (c : Nat) : R :=
  K.add (K.add (K.mul (K.mul (cN K 15) (K.mul (om K Q r 2) (om K Q r 3))) (K.add (Y K Q r 1 c) (K.neg (cN K 2))))
    (K.neg (K.mul (K.mul (cN K 6) (K.mul (om K Q r 1) (om K Q r 3))) (K.add (Y K Q r 2 c) (K.neg (cN K 2))))))
    (K.mul (K.mul (om K Q r 1) (om K Q r 2)) (K.add (Y K Q r 3 c) (K.neg (cN K 2))))

/-- the lower one -/
def LL (c : Nat) : R :=
  K.add (K.mul (K.mul (cN K 4) (om K Q r 2)) (K.add (Y K Q r 1 c) (K.neg (cN K 2))))
    (K.neg (K.mul (om K Q r 1) (K.add (Y K Q r 2 c) (K.neg (cN K 2)))))

def O3 : R := K.mul (om K Q r 1) (K.mul (om K Q r 2) (om K Q r 3))
def O2 : R := K.mul (om K Q r 1) (om K Q r 2)

theorem c15 : cN K 15 = K.add (cN K 10) (K.add (cN K 6) (K.neg K.one)) := by
  have a : cN K 15 = K.add (cN K 10) (cN K 5) := SU2Char.cN_add K 10 5
  have b : cN K 6 = K.add K.one (cN K 5) := rfl
  rw [a, b]
  lib_ring

include hr in
theorem up_pt (c : Nat) : O.le (K.mul (K.mul (cN K 10) (O3 K Q r)) (cN K (c * c))) (LU K Q r c) := by
  have D : ∀ c, O.le K.zero (K.mul (O3 K Q r) (K.mul (K.mul (u K Q r (c + 1)) (u K Q r (c + 1))) (u K Q r (c + 1)))) := fun c => by
    have un := u_nn K O Q r hr
    refine O.mul_nonneg _ _ ?_ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (un _) (un _)) (un _))
    unfold O3
    rw [om_u K Q r hr, om_u K Q r hr, om_u K Q r hr]
    exact O.mul_nonneg _ _ (un _) (O.mul_nonneg _ _ (un _) (un _))
  have m := convex K O (fun c => K.add (LU K Q r c) (K.neg (K.mul (K.mul (cN K 10) (O3 K Q r)) (K.mul (cN K c) (cN K c))))) _ ?_ ?_ D ?_ c
  · rw [SU2CharExp.cN_mul K c c]
    exact VThetaLo.le_of_sub_nn K O _ _ m.1
  · show K.add (LU K Q r 0) (K.neg (K.mul (K.mul (cN K 10) (O3 K Q r)) (K.mul K.zero K.zero))) = K.zero
    unfold LU
    rw [Y0, Y0, Y0]
    generalize cN K 2 = t
    lib_ring
  · refine R2aAbs.leq K O _ _ ?_
    show K.zero = K.add (LU K Q r 1) (K.neg (K.mul (K.mul (cN K 10) (O3 K Q r)) (K.mul (K.add K.one K.zero) (K.add K.one K.zero))))
    unfold LU O3
    rw [Y1, Y1, Y1, c15]
    generalize om K Q r 1 = a
    generalize om K Q r 2 = b
    generalize om K Q r 3 = d
    generalize cN K 2 = t
    generalize cN K 10 = t10
    generalize cN K 6 = t6
    ring_z
  · intro c
    have e1 := Yrec K Q r hr 1 c
    have e2 := Yrec K Q r hr 2 c
    have e3 := Yrec K Q r hr 3 c
    have uu := (u_eqs K Q r hr (c + 1)).1
    have s1 : Y K Q r 1 (c + 2) = K.add (K.add (K.mul (om K Q r 1) (Y K Q r 1 (c + 1))) (K.mul (K.add K.one K.one) (Y K Q r 1 (c + 1)))) (K.neg (Y K Q r 1 c)) := by rw [← e1]; generalize Y K Q r 1 c = v; lib_ring
    have s2 : Y K Q r 2 (c + 2) = K.add (K.add (K.mul (om K Q r 2) (Y K Q r 2 (c + 1))) (K.mul (K.add K.one K.one) (Y K Q r 2 (c + 1)))) (K.neg (Y K Q r 2 c)) := by rw [← e2]; generalize Y K Q r 2 c = v; lib_ring
    have s3 : Y K Q r 3 (c + 2) = K.add (K.add (K.mul (om K Q r 3) (Y K Q r 3 (c + 1))) (K.mul (K.add K.one K.one) (Y K Q r 3 (c + 1)))) (K.neg (Y K Q r 3 c)) := by rw [← e3]; generalize Y K Q r 3 c = v; lib_ring
    have s : K.mul (K.mul (u K Q r (c + 1)) (u K Q r (c + 1))) (u K Q r (c + 1))
        = K.add (K.add (K.add (Y K Q r 3 (c + 1)) (K.neg (K.mul (cN K 6) (Y K Q r 2 (c + 1))))) (K.mul (cN K 15) (Y K Q r 1 (c + 1)))) (K.neg (cN K 20)) := by
      rw [uu]; generalize cN K 20 = t; lib_ring
    show K.add (K.add (LU K Q r (c + 2)) (K.neg (K.mul (K.mul (cN K 10) (O3 K Q r)) (K.mul (K.add K.one (K.add K.one (cN K c))) (K.add K.one (K.add K.one (cN K c)))))))
        (K.add (LU K Q r c) (K.neg (K.mul (K.mul (cN K 10) (O3 K Q r)) (K.mul (cN K c) (cN K c)))))
      = K.add (K.mul (K.add K.one K.one) (K.add (LU K Q r (c + 1)) (K.neg (K.mul (K.mul (cN K 10) (O3 K Q r)) (K.mul (K.add K.one (cN K c)) (K.add K.one (cN K c))))))) _
    rw [s, show cN K 20 = K.mul (K.add K.one K.one) (cN K 10) by
      rw [show (20 : Nat) = 2 * 10 from rfl, SU2CharExp.cN_mul]; show K.mul (K.add K.one (K.add K.one K.zero)) _ = _; generalize cN K 10 = t; lib_ring]
    unfold LU O3
    rw [s1, s2, s3]
    generalize Y K Q r 1 (c + 1) = y1
    generalize Y K Q r 2 (c + 1) = y2
    generalize Y K Q r 3 (c + 1) = y3
    generalize Y K Q r 1 c = x1
    generalize Y K Q r 2 c = x2
    generalize Y K Q r 3 c = x3
    generalize om K Q r 1 = a
    generalize om K Q r 2 = b
    generalize om K Q r 3 = d
    generalize cN K 2 = t
    generalize cN K 10 = t10
    generalize cN K 6 = t6
    generalize cN K 15 = t15
    generalize cN K c = n
    ring_z

include hr in
theorem lo_pt (c : Nat) : O.le (LL K Q r c) (K.mul (K.mul (cN K 3) (O2 K Q r)) (cN K (c * c))) := by
  have D : ∀ c, O.le K.zero (K.mul (O2 K Q r) (K.mul (u K Q r (c + 1)) (u K Q r (c + 1)))) := fun c => by
    have un := u_nn K O Q r hr
    refine O.mul_nonneg _ _ ?_ (O.mul_nonneg _ _ (un _) (un _))
    unfold O2
    rw [om_u K Q r hr, om_u K Q r hr]
    exact O.mul_nonneg _ _ (un _) (un _)
  have m := convex K O (fun c => K.add (K.mul (K.mul (cN K 3) (O2 K Q r)) (K.mul (cN K c) (cN K c))) (K.neg (LL K Q r c))) _ ?_ ?_ D ?_ c
  · rw [SU2CharExp.cN_mul K c c]
    exact VThetaLo.le_of_sub_nn K O _ _ m.1
  · show K.add (K.mul (K.mul (cN K 3) (O2 K Q r)) (K.mul K.zero K.zero)) (K.neg (LL K Q r 0)) = K.zero
    unfold LL
    rw [Y0, Y0]
    generalize cN K 2 = t
    lib_ring
  · refine R2aAbs.leq K O _ _ ?_
    show K.zero = K.add (K.mul (K.mul (cN K 3) (O2 K Q r)) (K.mul (K.add K.one K.zero) (K.add K.one K.zero))) (K.neg (LL K Q r 1))
    unfold LL O2
    rw [Y1, Y1, show cN K 4 = K.add K.one (cN K 3) from rfl]
    generalize om K Q r 1 = a
    generalize om K Q r 2 = b
    generalize cN K 2 = t
    generalize cN K 3 = t3
    ring_z
  · intro c
    have e1 := Yrec K Q r hr 1 c
    have e2 := Yrec K Q r hr 2 c
    have uu := (u_eqs K Q r hr (c + 1)).2
    have s1 : Y K Q r 1 (c + 2) = K.add (K.add (K.mul (om K Q r 1) (Y K Q r 1 (c + 1))) (K.mul (K.add K.one K.one) (Y K Q r 1 (c + 1)))) (K.neg (Y K Q r 1 c)) := by rw [← e1]; generalize Y K Q r 1 c = v; lib_ring
    have s2 : Y K Q r 2 (c + 2) = K.add (K.add (K.mul (om K Q r 2) (Y K Q r 2 (c + 1))) (K.mul (K.add K.one K.one) (Y K Q r 2 (c + 1)))) (K.neg (Y K Q r 2 c)) := by rw [← e2]; generalize Y K Q r 2 c = v; lib_ring
    have s : K.mul (u K Q r (c + 1)) (u K Q r (c + 1))
        = K.add (cN K 6) (K.neg (K.add (K.mul (cN K 4) (Y K Q r 1 (c + 1))) (K.neg (Y K Q r 2 (c + 1))))) := by
      rw [uu]; generalize cN K 6 = t; lib_ring
    show K.add (K.add (K.mul (K.mul (cN K 3) (O2 K Q r)) (K.mul (K.add K.one (K.add K.one (cN K c))) (K.add K.one (K.add K.one (cN K c))))) (K.neg (LL K Q r (c + 2))))
        (K.add (K.mul (K.mul (cN K 3) (O2 K Q r)) (K.mul (cN K c) (cN K c))) (K.neg (LL K Q r c)))
      = K.add (K.mul (K.add K.one K.one) (K.add (K.mul (K.mul (cN K 3) (O2 K Q r)) (K.mul (K.add K.one (cN K c)) (K.add K.one (cN K c)))) (K.neg (LL K Q r (c + 1))))) _
    rw [s, show cN K 6 = K.mul (K.add K.one K.one) (cN K 3) by
      rw [show (6 : Nat) = 2 * 3 from rfl, SU2CharExp.cN_mul]; show K.mul (K.add K.one (K.add K.one K.zero)) _ = _; generalize cN K 3 = t; lib_ring]
    unfold LL O2
    rw [s1, s2]
    generalize Y K Q r 1 (c + 1) = y1
    generalize Y K Q r 2 (c + 1) = y2
    generalize Y K Q r 1 c = x1
    generalize Y K Q r 2 c = x2
    generalize om K Q r 1 = a
    generalize om K Q r 2 = b
    generalize cN K 2 = t
    generalize cN K 3 = t3
    generalize cN K 4 = t4
    generalize cN K c = n
    ring_z

/-! ## the moments on the box -/

def gq (c : Nat) : R := pwR K Q (c * c)
def AN (N : Nat) : R := AltDiff.tU K (gq K Q) N
def mk (k : Nat) (N : Nat) : R := AltDiff.tU K (fun c => K.mul (gq K Q c) (Y K Q r k c)) N

include hr in
/-- Qᵃ·Qᵇ·(rˢ + Qˢ) = Qᵖ + Q^(a+b+s) when p + s = a + b -/
theorem two_t (a b s p m : Nat) (h : a + b = p + s) (h' : m = a + b + s) :
    K.mul (pwR K Q a) (K.mul (pwR K Q b) (K.add (pwR K r s) (pwR K Q s))) = K.add (pwR K Q p) (pwR K Q m) := by
  have i := inv K Q r hr s
  have e : K.mul (pwR K Q a) (pwR K Q b) = K.mul (pwR K Q p) (pwR K Q s) := by rw [← GKS.pwR_add, ← GKS.pwR_add, h]
  have e2 : pwR K Q m = K.mul (K.mul (pwR K Q a) (pwR K Q b)) (pwR K Q s) := by rw [h', GKS.pwR_add, GKS.pwR_add]
  rw [e2]
  have e3 : K.mul (pwR K Q a) (K.mul (pwR K Q b) (K.add (pwR K r s) (pwR K Q s)))
      = K.add (K.mul (K.mul (pwR K Q a) (pwR K Q b)) (pwR K r s)) (K.mul (K.mul (pwR K Q a) (pwR K Q b)) (pwR K Q s)) := by
    generalize pwR K Q a = x
    generalize pwR K Q b = y
    generalize pwR K r s = z
    generalize pwR K Q s = t
    lib_ring
  rw [e3, e]
  generalize pwR K Q p = x
  generalize pwR K Q s = y at i ⊢
  generalize pwR K r s = z at i ⊢
  have e4 : K.mul (K.mul x y) z = K.mul x (K.mul y z) := by lib_ring
  rw [e4, i]
  lib_ring

theorem two_mul (x : R) : K.mul (AltDiff.two K) x = K.add x x := by
  show K.mul (K.add K.one K.one) x = _
  lib_ring

include hr in
theorem m1 : ∀ N, K.mul (pwR K Q 1) (mk K Q r 1 N)
    = K.mul (AltDiff.two K) (K.add (AN K Q N) (K.add (gq K Q (N + 1)) (K.neg (gq K Q N))))
  | 0 => by
    have h := two_t K Q r hr 1 0 0 1 1 rfl rfl
    show K.mul (pwR K Q 1) (K.mul (pwR K Q 0) (K.add (pwR K r 0) (pwR K Q 0))) = K.mul (AltDiff.two K) (K.add (pwR K Q 0) (K.add (pwR K Q 1) (K.neg (pwR K Q 0))))
    rw [h, two_mul]
    generalize pwR K Q 1 = a
    generalize pwR K Q 0 = b
    lib_ring
  | N + 1 => by
    have ih := m1 N
    have h := two_t K Q r hr 1 ((N + 1) * (N + 1)) (2 * 1 * (N + 1)) (N * N) ((N + 1 + 1) * (N + 1 + 1)) (by lib_nat) (by lib_nat)
    show K.mul (pwR K Q 1) (K.add (mk K Q r 1 N) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 1)) (Y K Q r 1 (N + 1)))))
      = K.mul (AltDiff.two K) (K.add (K.add (AN K Q N) (K.mul (AltDiff.two K) (gq K Q (N + 1)))) (K.add (gq K Q (N + 1 + 1)) (K.neg (gq K Q (N + 1)))))
    change K.mul (pwR K Q 1) (K.mul (gq K Q (N + 1)) (Y K Q r 1 (N + 1))) = K.add (gq K Q N) (gq K Q (N + 1 + 1)) at h
    have e : ∀ q m t x : R, K.mul q (K.add m (K.mul t x)) = K.add (K.mul q m) (K.mul t (K.mul q x)) := fun q m t x => by lib_ring
    rw [e, ih, h, two_mul, two_mul, two_mul, two_mul]
    generalize gq K Q N = a
    generalize gq K Q (N + 1) = b
    generalize gq K Q (N + 1 + 1) = c
    generalize AN K Q N = d
    lib_ring

include hr in
theorem m2 : ∀ N, K.mul (pwR K Q 4) (mk K Q r 2 (N + 1))
    = K.mul (AltDiff.two K) (K.add (AN K Q (N + 1)) (K.add (K.add (gq K Q (N + 2)) (gq K Q (N + 3))) (K.neg (K.add (gq K Q (N + 1)) (gq K Q N)))))
  | 0 => by
    have h0 := two_t K Q r hr 4 0 0 4 4 rfl rfl
    have h1 := two_t K Q r hr 4 1 4 1 9 rfl rfl
    show K.mul (pwR K Q 4) (K.add (K.mul (pwR K Q 0) (K.add (pwR K r 0) (pwR K Q 0))) (K.mul (AltDiff.two K) (K.mul (pwR K Q 1) (K.add (pwR K r 4) (pwR K Q 4)))))
      = K.mul (AltDiff.two K) (K.add (K.add (pwR K Q 0) (K.mul (AltDiff.two K) (pwR K Q 1))) (K.add (K.add (pwR K Q 4) (pwR K Q 9)) (K.neg (K.add (pwR K Q 1) (pwR K Q 0)))))
    have e : ∀ q m t x : R, K.mul q (K.add m (K.mul t x)) = K.add (K.mul q m) (K.mul t (K.mul q x)) := fun q m t x => by lib_ring
    rw [e, h0, h1, two_mul, two_mul, two_mul]
    generalize pwR K Q 0 = a
    generalize pwR K Q 1 = b
    generalize pwR K Q 4 = c
    generalize pwR K Q 9 = d
    lib_ring
  | N + 1 => by
    have ih := m2 N
    have h := two_t K Q r hr 4 ((N + 2) * (N + 2)) (2 * 2 * (N + 2)) (N * N) ((N + 1 + 3) * (N + 1 + 3)) (by lib_nat) (by lib_nat)
    show K.mul (pwR K Q 4) (K.add (mk K Q r 2 (N + 1)) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 2)) (Y K Q r 2 (N + 2)))))
      = K.mul (AltDiff.two K) (K.add (K.add (AN K Q (N + 1)) (K.mul (AltDiff.two K) (gq K Q (N + 2))))
          (K.add (K.add (gq K Q (N + 3)) (gq K Q (N + 1 + 3))) (K.neg (K.add (gq K Q (N + 2)) (gq K Q (N + 1))))))
    change K.mul (pwR K Q 4) (K.mul (gq K Q (N + 2)) (Y K Q r 2 (N + 2))) = K.add (gq K Q N) (gq K Q (N + 1 + 3)) at h
    have e : ∀ q m t x : R, K.mul q (K.add m (K.mul t x)) = K.add (K.mul q m) (K.mul t (K.mul q x)) := fun q m t x => by lib_ring
    rw [e, ih, h, two_mul, two_mul, two_mul, two_mul]
    generalize gq K Q N = a
    generalize gq K Q (N + 1) = b
    generalize gq K Q (N + 2) = c
    generalize gq K Q (N + 3) = d
    generalize gq K Q (N + 1 + 3) = f
    generalize AN K Q (N + 1) = g
    lib_ring

include hr in
theorem m3 : ∀ N, K.mul (pwR K Q 9) (mk K Q r 3 (N + 2))
    = K.mul (AltDiff.two K) (K.add (AN K Q (N + 2)) (K.add (K.add (K.add (gq K Q (N + 3)) (gq K Q (N + 4))) (gq K Q (N + 5)))
        (K.neg (K.add (K.add (gq K Q (N + 2)) (gq K Q (N + 1))) (gq K Q N)))))
  | 0 => by
    have h0 := two_t K Q r hr 9 0 0 9 9 rfl rfl
    have h1 := two_t K Q r hr 9 1 6 4 16 rfl rfl
    have h2 := two_t K Q r hr 9 4 12 1 25 rfl rfl
    show K.mul (pwR K Q 9) (K.add (K.add (K.mul (pwR K Q 0) (K.add (pwR K r 0) (pwR K Q 0))) (K.mul (AltDiff.two K) (K.mul (pwR K Q 1) (K.add (pwR K r 6) (pwR K Q 6)))))
        (K.mul (AltDiff.two K) (K.mul (pwR K Q 4) (K.add (pwR K r 12) (pwR K Q 12)))))
      = K.mul (AltDiff.two K) (K.add (K.add (K.add (pwR K Q 0) (K.mul (AltDiff.two K) (pwR K Q 1))) (K.mul (AltDiff.two K) (pwR K Q 4)))
          (K.add (K.add (K.add (pwR K Q 9) (pwR K Q 16)) (pwR K Q 25)) (K.neg (K.add (K.add (pwR K Q 4) (pwR K Q 1)) (pwR K Q 0)))))
    have e : ∀ q m t x : R, K.mul q (K.add m (K.mul t x)) = K.add (K.mul q m) (K.mul t (K.mul q x)) := fun q m t x => by lib_ring
    rw [e, e, h0, h1, h2, two_mul, two_mul, two_mul, two_mul, two_mul]
    generalize pwR K Q 0 = a
    generalize pwR K Q 1 = b
    generalize pwR K Q 4 = c
    generalize pwR K Q 9 = d
    generalize pwR K Q 16 = f
    generalize pwR K Q 25 = g
    lib_ring
  | N + 1 => by
    have ih := m3 N
    have h := two_t K Q r hr 9 ((N + 3) * (N + 3)) (2 * 3 * (N + 3)) (N * N) ((N + 1 + 5) * (N + 1 + 5)) (by lib_nat) (by lib_nat)
    show K.mul (pwR K Q 9) (K.add (mk K Q r 3 (N + 2)) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 3)) (Y K Q r 3 (N + 3)))))
      = K.mul (AltDiff.two K) (K.add (K.add (AN K Q (N + 2)) (K.mul (AltDiff.two K) (gq K Q (N + 3))))
          (K.add (K.add (K.add (gq K Q (N + 4)) (gq K Q (N + 5))) (gq K Q (N + 1 + 5))) (K.neg (K.add (K.add (gq K Q (N + 3)) (gq K Q (N + 2))) (gq K Q (N + 1))))))
    change K.mul (pwR K Q 9) (K.mul (gq K Q (N + 3)) (Y K Q r 3 (N + 3))) = K.add (gq K Q N) (gq K Q (N + 1 + 5)) at h
    have e : ∀ q m t x : R, K.mul q (K.add m (K.mul t x)) = K.add (K.mul q m) (K.mul t (K.mul q x)) := fun q m t x => by lib_ring
    rw [e, ih, h, two_mul, two_mul, two_mul, two_mul]
    generalize gq K Q N = a
    generalize gq K Q (N + 1) = b
    generalize gq K Q (N + 2) = c
    generalize gq K Q (N + 3) = d
    generalize gq K Q (N + 4) = f
    generalize gq K Q (N + 5) = g
    generalize gq K Q (N + 1 + 5) = i
    generalize AN K Q (N + 2) = j
    lib_ring

/-- second moment on the box -/
def VN (N : Nat) : R := AltDiff.tU K (fun c => K.mul (gq K Q c) (cN K (c * c))) N

theorem tU_mono (h1 : O.le K.zero K.one) (f g : Nat → R) (h : ∀ c, O.le (f c) (g c)) : ∀ N, O.le (AltDiff.tU K f N) (AltDiff.tU K g N)
  | 0 => h 0
  | N + 1 => by
    have t := O.add_le_add _ _ _ _ (h (N + 1)) (h (N + 1))
    show O.le (K.add _ (K.mul (AltDiff.two K) _)) (K.add _ (K.mul (AltDiff.two K) _))
    rw [two_mul, two_mul]
    exact O.add_le_add _ _ _ _ (tU_mono h1 f g h N) t

theorem LU_sum : ∀ N, AltDiff.tU K (fun c => K.mul (gq K Q c) (LU K Q r c)) N
    = K.add (K.add (K.mul (K.mul (cN K 15) (K.mul (om K Q r 2) (om K Q r 3))) (K.add (mk K Q r 1 N) (K.neg (K.mul (cN K 2) (AN K Q N)))))
        (K.neg (K.mul (K.mul (cN K 6) (K.mul (om K Q r 1) (om K Q r 3))) (K.add (mk K Q r 2 N) (K.neg (K.mul (cN K 2) (AN K Q N)))))))
        (K.mul (K.mul (om K Q r 1) (om K Q r 2)) (K.add (mk K Q r 3 N) (K.neg (K.mul (cN K 2) (AN K Q N)))))
  | 0 => by
    show K.mul (gq K Q 0) (K.add (K.add (K.mul _ (K.add (Y K Q r 1 0) _)) (K.neg (K.mul _ (K.add (Y K Q r 2 0) _)))) (K.mul _ (K.add (Y K Q r 3 0) _)))
      = K.add (K.add (K.mul _ (K.add (K.mul (gq K Q 0) (Y K Q r 1 0)) (K.neg (K.mul _ (gq K Q 0))))) (K.neg (K.mul _ (K.add (K.mul (gq K Q 0) (Y K Q r 2 0)) (K.neg (K.mul _ (gq K Q 0))))))) (K.mul _ (K.add (K.mul (gq K Q 0) (Y K Q r 3 0)) (K.neg (K.mul _ (gq K Q 0)))))
    generalize gq K Q 0 = g
    generalize Y K Q r 1 0 = y1
    generalize Y K Q r 2 0 = y2
    generalize Y K Q r 3 0 = y3
    generalize K.mul (cN K 15) (K.mul (om K Q r 2) (om K Q r 3)) = a
    generalize K.mul (cN K 6) (K.mul (om K Q r 1) (om K Q r 3)) = b
    generalize K.mul (om K Q r 1) (om K Q r 2) = d
    generalize cN K 2 = t
    lib_ring
  | N + 1 => by
    have ih := LU_sum N
    show K.add (AltDiff.tU K (fun c => K.mul (gq K Q c) (LU K Q r c)) N) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 1)) (LU K Q r (N + 1))))
      = K.add (K.add (K.mul _ (K.add (K.add (mk K Q r 1 N) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 1)) (Y K Q r 1 (N + 1))))) (K.neg (K.mul _ (K.add (AN K Q N) (K.mul (AltDiff.two K) (gq K Q (N + 1))))))))
          (K.neg (K.mul _ (K.add (K.add (mk K Q r 2 N) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 1)) (Y K Q r 2 (N + 1))))) (K.neg (K.mul _ (K.add (AN K Q N) (K.mul (AltDiff.two K) (gq K Q (N + 1))))))))))
          (K.mul _ (K.add (K.add (mk K Q r 3 N) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 1)) (Y K Q r 3 (N + 1))))) (K.neg (K.mul _ (K.add (AN K Q N) (K.mul (AltDiff.two K) (gq K Q (N + 1))))))))
    rw [ih]
    unfold LU
    generalize gq K Q (N + 1) = g
    generalize AltDiff.two K = tw
    generalize AN K Q N = A
    generalize mk K Q r 1 N = m1
    generalize mk K Q r 2 N = m2
    generalize mk K Q r 3 N = m3
    generalize Y K Q r 1 (N + 1) = y1
    generalize Y K Q r 2 (N + 1) = y2
    generalize Y K Q r 3 (N + 1) = y3
    generalize K.mul (cN K 15) (K.mul (om K Q r 2) (om K Q r 3)) = a
    generalize K.mul (cN K 6) (K.mul (om K Q r 1) (om K Q r 3)) = b
    generalize K.mul (om K Q r 1) (om K Q r 2) = d
    generalize cN K 2 = t
    ring_z

theorem LL_sum : ∀ N, AltDiff.tU K (fun c => K.mul (gq K Q c) (LL K Q r c)) N
    = K.add (K.mul (K.mul (cN K 4) (om K Q r 2)) (K.add (mk K Q r 1 N) (K.neg (K.mul (cN K 2) (AN K Q N)))))
        (K.neg (K.mul (om K Q r 1) (K.add (mk K Q r 2 N) (K.neg (K.mul (cN K 2) (AN K Q N))))))
  | 0 => by
    show K.mul (gq K Q 0) (K.add (K.mul _ (K.add (Y K Q r 1 0) _)) (K.neg (K.mul _ (K.add (Y K Q r 2 0) _))))
      = K.add (K.mul _ (K.add (K.mul (gq K Q 0) (Y K Q r 1 0)) (K.neg (K.mul _ (gq K Q 0))))) (K.neg (K.mul _ (K.add (K.mul (gq K Q 0) (Y K Q r 2 0)) (K.neg (K.mul _ (gq K Q 0))))))
    generalize gq K Q 0 = g
    generalize Y K Q r 1 0 = y1
    generalize Y K Q r 2 0 = y2
    generalize K.mul (cN K 4) (om K Q r 2) = a
    generalize om K Q r 1 = b
    generalize cN K 2 = t
    lib_ring
  | N + 1 => by
    have ih := LL_sum N
    show K.add (AltDiff.tU K (fun c => K.mul (gq K Q c) (LL K Q r c)) N) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 1)) (LL K Q r (N + 1))))
      = K.add (K.mul _ (K.add (K.add (mk K Q r 1 N) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 1)) (Y K Q r 1 (N + 1))))) (K.neg (K.mul _ (K.add (AN K Q N) (K.mul (AltDiff.two K) (gq K Q (N + 1))))))))
          (K.neg (K.mul _ (K.add (K.add (mk K Q r 2 N) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 1)) (Y K Q r 2 (N + 1))))) (K.neg (K.mul _ (K.add (AN K Q N) (K.mul (AltDiff.two K) (gq K Q (N + 1)))))))))
    rw [ih]
    unfold LL
    generalize gq K Q (N + 1) = g
    generalize AltDiff.two K = tw
    generalize AN K Q N = A
    generalize mk K Q r 1 N = m1
    generalize mk K Q r 2 N = m2
    generalize Y K Q r 1 (N + 1) = y1
    generalize Y K Q r 2 (N + 1) = y2
    generalize K.mul (cN K 4) (om K Q r 2) = a
    generalize om K Q r 1 = b
    generalize cN K 2 = t
    ring_z

theorem VN_smul (k : R) : ∀ N, K.mul k (VN K Q N) = AltDiff.tU K (fun c => K.mul (gq K Q c) (K.mul k (cN K (c * c)))) N
  | 0 => by
    show K.mul k (K.mul (gq K Q 0) (cN K (0 * 0))) = K.mul (gq K Q 0) (K.mul k (cN K (0 * 0)))
    generalize gq K Q 0 = g
    generalize cN K (0 * 0) = n
    lib_ring
  | N + 1 => by
    have ih := VN_smul k N
    show K.mul k (K.add (VN K Q N) (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 1)) (cN K ((N + 1) * (N + 1)))))) = K.add _ (K.mul (AltDiff.two K) (K.mul (gq K Q (N + 1)) (K.mul k (cN K ((N + 1) * (N + 1))))))
    rw [← ih]
    generalize gq K Q (N + 1) = g
    generalize cN K ((N + 1) * (N + 1)) = n
    generalize AltDiff.two K = t
    generalize VN K Q N = v
    lib_ring

include hr in
/-- **variance from above**, in the exact moments -/
theorem V_up (h1 : O.le K.zero K.one) (hQ : O.le K.zero Q) (N : Nat) : O.le (K.mul (K.mul (cN K 10) (O3 K Q r)) (VN K Q N))
    (K.add (K.add (K.mul (K.mul (cN K 15) (K.mul (om K Q r 2) (om K Q r 3))) (K.add (mk K Q r 1 N) (K.neg (K.mul (cN K 2) (AN K Q N)))))
        (K.neg (K.mul (K.mul (cN K 6) (K.mul (om K Q r 1) (om K Q r 3))) (K.add (mk K Q r 2 N) (K.neg (K.mul (cN K 2) (AN K Q N)))))))
        (K.mul (K.mul (om K Q r 1) (om K Q r 2)) (K.add (mk K Q r 3 N) (K.neg (K.mul (cN K 2) (AN K Q N)))))) := by
  rw [← LU_sum, VN_smul]
  refine tU_mono K O h1 _ _ (fun c => ?_) N
  have p := O.mul_le_mul_right _ _ _ (up_pt K O Q r hr c) (ThetaDup5.pw_nn K O Q hQ h1 (c * c))
  show O.le (K.mul (pwR K Q (c * c)) _) (K.mul (pwR K Q (c * c)) _)
  rw [K.mul_comm (pwR K Q (c * c)), K.mul_comm (pwR K Q (c * c))]
  exact p

include hr in
/-- **variance from below** -/
theorem V_lo (h1 : O.le K.zero K.one) (hQ : O.le K.zero Q) (N : Nat) :
    O.le (K.add (K.mul (K.mul (cN K 4) (om K Q r 2)) (K.add (mk K Q r 1 N) (K.neg (K.mul (cN K 2) (AN K Q N)))))
        (K.neg (K.mul (om K Q r 1) (K.add (mk K Q r 2 N) (K.neg (K.mul (cN K 2) (AN K Q N)))))))
      (K.mul (K.mul (cN K 3) (O2 K Q r)) (VN K Q N)) := by
  rw [← LL_sum, VN_smul]
  refine tU_mono K O h1 _ _ (fun c => ?_) N
  have p := O.mul_le_mul_right _ _ _ (lo_pt K O Q r hr c) (ThetaDup5.pw_nn K O Q hQ h1 (c * c))
  show O.le (K.mul (pwR K Q (c * c)) _) (K.mul (pwR K Q (c * c)) _)
  rw [K.mul_comm (pwR K Q (c * c)), K.mul_comm (pwR K Q (c * c))]
  exact p

end pt

end VMomBd

#print axioms VMomBd.convex
#print axioms VMomBd.Yrec
#print axioms VMomBd.u_eqs
#print axioms VMomBd.om_u
#print axioms VMomBd.up_pt
#print axioms VMomBd.lo_pt
#print axioms VMomBd.two_t
#print axioms VMomBd.m1
#print axioms VMomBd.m2
#print axioms VMomBd.m3
#print axioms VMomBd.V_up
#print axioms VMomBd.V_lo

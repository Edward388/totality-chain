/-
  ym/VTzTail — T45, W-pos, pair route for large L, x ≥ 1/100: the pair tail bracket is nonnegative.
  With F_m(d) = (m² − d²)·Z^(d²) and the single tail decrease
      Dd a M m = [2·Alt_m(k ↦ F_M(a + k)) − F_M(a)] − Z^(2M+1)·[2·Alt_m(k ↦ F_{M+1}(a + k)) − F_{M+1}(a)]:
    num      c·u ≤ d, k·dⁿ ≤ l·cⁿ  ⇒  k·uⁿ ≤ l
    rg       a ≥ 31, 100·Z ≤ 99  ⇒  (q, z) = (Z^(2a+1), Z²) is in the region of VTzAlt
    fr_eq    Z^((a+k)²) = Z^(a²)·f_k,    J_eq   (a + k)² = a² + J_k
    Dd_nn    0 ≤ Dd a (a + s) (n + 9)                                       (VTzAlt.w_nn)
    br_eq    br_{m+1}(a, xo) = Dd a M (m + 1) + Z^(2M+1)·Dd (a + 1) (M + 1) m,   M = a + xo
    br_nn    **0 ≤ br_{n+10}(a, xo)** for a ≥ 31, 0 ≤ Z, 100·Z ≤ 99
  Lean 4 core only, no axioms.
-/
import ym.VTzAlt
import ym.VTailIIa
import ym.VFarHead
import ym.VQChunk
import ym.GKS2
import ym.VRemMaj

namespace VTzTail

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem posN (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) (hn : 0 < n) : Pos K O (cN K n) := by
  cases VQChunk.le_ex hn with
  | intro j hj =>
    rw [hj, show 0 + 1 + j = j + 1 by lib_nat]
    exact B2Box.pos_succ K O h1 h10 j

theorem pw_cN (c n : Nat) : pwR K (cN K c) n = cN K (c ^ n) := by rw [N0BandM.pwR_pw, VRemMaj.pw_cN]

/-- **c·u ≤ d and k·dⁿ ≤ l·cⁿ give k·uⁿ ≤ l** -/
theorem num (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u : R) (c d n k l : Nat) (u0 : O.le K.zero u)
    (h : O.le (K.mul (cN K c) u) (cN K d)) (hn : k * d ^ n ≤ l * c ^ n) (hc : 0 < c ^ n) :
    O.le (K.mul (cN K k) (pwR K u n)) (cN K l) := by
  have a := VFarHead.pwR_le K O h1 _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 c) u0) h n
  rw [GKS2.pwR_mul, pw_cN, pw_cN] at a
  have b := PolyMono.mul_le_left K O (cN K k) _ _ (B2Box.cN_nn K O h1 k) a
  rw [← SU2CharExp.cN_mul] at b
  have e := O.le_trans _ _ _ b (SU2CharExp.cN_mono K O h1 _ _ hn)
  rw [SU2CharExp.cN_mul] at e
  have p := posN K O h1 h10 _ hc
  refine O.pos_cancel _ _ _ p.1 p.2 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) e)
  generalize cN K (c ^ n) = p
  lib_ring

theorem two_mul (Z : R) (k : Nat) : pwR K Z (2 * k) = pwR K (K.mul Z Z) k := by
  rw [GKS2.pwR_mul, ← GKS.pwR_add, show 2 * k = k + k by lib_nat]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **the region of (Z^(2a+1), Z²)** -/
theorem rg (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Z : R) (z0 : O.le K.zero Z) (z1 : O.le Z K.one)
    (h99 : O.le (K.mul (cN K 100) Z) (cN K 99)) (j : Nat) : VTzAlt.Rg K O (pwR K Z (2 * (31 + j) + 1)) (K.mul Z Z) := by
  have q0 := AreaLower.pw_nn K O Z z0 h1 (2 * (31 + j) + 1)
  have zz0 := O.mul_nonneg _ _ z0 z0
  have zz1 : O.le (K.mul Z Z) K.one := by
    have t := O.mul_le_mul_right _ _ Z z1 z0
    rw [K.one_mul] at t
    exact O.le_trans _ _ _ t z1
  refine ⟨q0, ?_, zz0, zz1, ?_⟩
  · have a := VFarHead.pw_anti K O h1 Z z0 z1 63 (2 * j)
    rw [show 63 + 2 * j = 2 * (31 + j) + 1 by lib_nat] at a
    exact O.le_trans _ _ _ (PolyMono.mul_le_left K O _ _ _ (B2Box.cN_nn K O h1 50) a)
      (num K O h1 h10 Z 100 99 63 50 27 z0 h99 (by decide) (by decide))
  · cases O.le_total (K.mul (cN K 16) (K.mul Z Z)) (cN K 15) with
    | inl h =>
      refine Or.inl ?_
      have a := VFarHead.pw_anti K O h1 Z z0 z1 (2 * 31) (2 * j + 1)
      rw [show 2 * 31 + (2 * j + 1) = 2 * (31 + j) + 1 by lib_nat, two_mul K Z 31] at a
      have n := num K O h1 h10 (K.mul Z Z) 16 15 31 5 1 zz0 h (by decide) (by decide)
      rw [VRemI.c1] at n
      exact O.le_trans _ _ _ (PolyMono.mul_le_left K O _ _ _ (B2Box.cN_nn K O h1 5) a) n
    | inr h =>
      cases O.le_total (K.mul (cN K 5) (pwR K Z (2 * (31 + j) + 1))) K.one with
      | inl g => exact Or.inl g
      | inr g => exact Or.inr ⟨g, h⟩

theorem fr_eq (Z : R) (a : Nat) : ∀ k, pwR K Z ((a + k) * (a + k)) = K.mul (pwR K Z (a * a)) (VTzAlt.fr K (pwR K Z (2 * a + 1)) (K.mul Z Z) k)
  | 0 => by
    show pwR K Z (a * a) = K.mul (pwR K Z (a * a)) K.one
    generalize pwR K Z (a * a) = p
    lib_ring
  | k + 1 => by
    rw [show (a + (k + 1)) * (a + (k + 1)) = (a + k) * (a + k) + ((2 * a + 1) + 2 * k) by lib_nat, GKS.pwR_add, GKS.pwR_add, fr_eq Z a k,
      two_mul K Z k]
    show _ = K.mul (pwR K Z (a * a)) (K.mul (VTzAlt.fr K (pwR K Z (2 * a + 1)) (K.mul Z Z) k) (K.mul (pwR K Z (2 * a + 1)) (pwR K (K.mul Z Z) k)))
    generalize pwR K Z (a * a) = p
    generalize VTzAlt.fr K (pwR K Z (2 * a + 1)) (K.mul Z Z) k = f
    generalize pwR K Z (2 * a + 1) = q
    generalize pwR K (K.mul Z Z) k = r
    lib_ring

theorem J_eq (a : Nat) : ∀ k, cN K ((a + k) * (a + k)) = K.add (cN K (a * a)) (VTzAlt.Jj K (cN K (2 * a + 1)) k)
  | 0 => by
    show cN K (a * a) = K.add (cN K (a * a)) K.zero
    generalize cN K (a * a) = p
    lib_ring
  | k + 1 => by
    rw [show (a + (k + 1)) * (a + (k + 1)) = (a + k) * (a + k) + ((2 * a + 1) + (k + k)) by lib_nat, SU2Char.cN_add, SU2Char.cN_add, SU2Char.cN_add K k k,
      J_eq a k]
    show _ = K.add (cN K (a * a)) (K.add (VTzAlt.Jj K (cN K (2 * a + 1)) k) (K.add (cN K (2 * a + 1)) (K.add (cN K k) (cN K k))))
    generalize cN K (a * a) = p
    generalize VTzAlt.Jj K (cN K (2 * a + 1)) k = j
    generalize cN K (2 * a + 1) = t
    generalize cN K k = c
    lib_ring

/-- 2·Alt_m(k ↦ f(a + k)) − f(a) -/
def tw (f : Nat → R) (a m : Nat) : R :=
  K.add (K.add (BooleAlt.alt K (fun k => f (a + k)) m) (BooleAlt.alt K (fun k => f (a + k)) m)) (K.neg (f a))

/-- the single tail decrease -/
def Dd (Z : R) (a M m : Nat) : R :=
  K.add (tw K (VPairTheta.Ff K Z M) a m) (K.neg (K.mul (pwR K Z (2 * M + 1)) (tw K (VPairTheta.Ff K Z (M + 1)) a m)))

set_option maxHeartbeats 0 in
/-- F_M(a + k) − U·F_{M+1}(a + k) = Z^(a²)·w_k for M = a + s -/
theorem Ff_w (Z : R) (a s k : Nat) :
    K.add (K.mul K.one (VPairTheta.Ff K Z (a + s) (a + k))) (K.mul (K.neg (pwR K Z (2 * (a + s) + 1))) (VPairTheta.Ff K Z (a + s + 1) (a + k)))
      = K.add (K.mul (pwR K Z (a * a)) (VTzAlt.ww K (pwR K Z (2 * a + 1)) (K.mul Z Z) (cN K (2 * a + 1)) (K.mul (pwR K Z (2 * a + 1)) (pwR K Z (2 * s))) (cN K s) k))
          (K.mul K.zero (VTzAlt.ww K (pwR K Z (2 * a + 1)) (K.mul Z Z) (cN K (2 * a + 1)) (K.mul (pwR K Z (2 * a + 1)) (pwR K Z (2 * s))) (cN K s) k)) := by
  have eU : pwR K Z (2 * (a + s) + 1) = K.mul (pwR K Z (2 * a + 1)) (pwR K Z (2 * s)) := by
    rw [← GKS.pwR_add, show 2 * (a + s) + 1 = 2 * a + 1 + 2 * s by lib_nat]
  have eT : cN K (2 * a + 1) = K.add (K.add (cN K a) (cN K a)) K.one := by
    rw [show 2 * a + 1 = a + a + 1 by lib_nat, SU2Char.cN_add, SU2Char.cN_add, VRemI.c1]
  unfold VPairTheta.Ff VXL.sub VTzAlt.ww VTzAlt.Nn
  rw [← N0BandM.pwR_pw, fr_eq K Z a k, eU, J_eq K a k, SU2CharExp.cN_mul K (a + s) (a + s), SU2CharExp.cN_mul K (a + s + 1) (a + s + 1),
    SU2Char.cN_add K (a + s) 1, VRemI.c1, SU2Char.cN_add K a s, SU2CharExp.cN_mul K a a]
  generalize VTzAlt.Jj K (cN K (2 * a + 1)) k = j
  rw [eT]
  generalize pwR K Z (a * a) = p
  generalize VTzAlt.fr K (pwR K Z (2 * a + 1)) (K.mul Z Z) k = f
  generalize pwR K Z (2 * a + 1) = q
  generalize pwR K Z (2 * s) = y
  generalize cN K a = A
  generalize cN K s = S
  lib_ring

set_option maxHeartbeats 0 in
/-- **the single tail decrease is nonnegative** -/
theorem Dd_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Z : R) (z0 : O.le K.zero Z) (z1 : O.le Z K.one)
    (h99 : O.le (K.mul (cN K 100) Z) (cN K 99)) (j s n : Nat) : O.le K.zero (Dd K Z (31 + j) (31 + j + s) (n + 9)) := by
  have H := rg K O h1 h10 Z z0 z1 h99 j
  have eT : cN K (2 * (31 + j) + 1) = K.add (cN K 63) (cN K (2 * j)) := by
    rw [show 2 * (31 + j) + 1 = 63 + 2 * j by lib_nat, SU2Char.cN_add]
  have w := VTzAlt.w_nn K O h1 h10 _ _ (cN K (2 * j)) (pwR K Z (2 * s)) (cN K s) H (B2Box.cN_nn K O h1 _)
    (HeatClass.pw_le_one K O Z z0 z1 _) (B2Box.cN_nn K O h1 s) n
  rw [← eT] at w
  have p0 := AreaLower.pw_nn K O Z z0 h1 ((31 + j) * (31 + j))
  have e := VTauPair.alt_ext K _ _ (Ff_w K Z (31 + j) s) (n + 9)
  rw [R2aLin.alt_lin, R2aLin.alt_lin] at e
  have e0 := Ff_w K Z (31 + j) s 0
  have a0 : 31 + j + 0 = 31 + j := rfl
  rw [a0] at e0
  refine O.le_trans _ _ _ (O.mul_nonneg _ _ p0 w) (R2aAbs.leq K O _ _ ?_)
  unfold Dd tw
  generalize BooleAlt.alt K (VTzAlt.ww K (pwR K Z (2 * (31 + j) + 1)) (K.mul Z Z) (cN K (2 * (31 + j) + 1))
    (K.mul (pwR K Z (2 * (31 + j) + 1)) (pwR K Z (2 * s))) (cN K s)) (n + 9) = aw at e ⊢
  generalize VTzAlt.ww K (pwR K Z (2 * (31 + j) + 1)) (K.mul Z Z) (cN K (2 * (31 + j) + 1))
    (K.mul (pwR K Z (2 * (31 + j) + 1)) (pwR K Z (2 * s))) (cN K s) 0 = w0 at e0 ⊢
  generalize BooleAlt.alt K (fun k => VPairTheta.Ff K Z (31 + j + s) (31 + j + k)) (n + 9) = a1 at e ⊢
  generalize BooleAlt.alt K (fun k => VPairTheta.Ff K Z (31 + j + s + 1) (31 + j + k)) (n + 9) = a2 at e ⊢
  generalize VPairTheta.Ff K Z (31 + j + s) (31 + j) = f1 at e0 ⊢
  generalize VPairTheta.Ff K Z (31 + j + s + 1) (31 + j) = f2 at e0 ⊢
  generalize pwR K Z ((31 + j) * (31 + j)) = p at e e0 ⊢
  generalize pwR K Z (2 * (31 + j + s) + 1) = U at e e0 ⊢
  have r1 : K.mul p (K.add (K.add aw aw) (K.neg w0))
      = K.add (K.add (K.add (K.mul p aw) (K.mul K.zero aw)) (K.add (K.mul p aw) (K.mul K.zero aw))) (K.neg (K.add (K.mul p w0) (K.mul K.zero w0))) := by
    lib_ring
  rw [r1, ← e, ← e0]
  lib_ring

/-- the pair summand as a combination of three F's -/
theorem hAB_eq (Z U V : R) (M d : Nat) :
    VThetaAB.hAB K Z (VPairTheta2.cA K U V M) (VPairTheta2.cB K U V) d
      = K.add (K.mul K.one (K.add (K.mul K.one (VPairTheta.Ff K Z M d)) (K.mul (K.neg (K.add U U)) (VPairTheta.Ff K Z (M + 1) d))))
          (K.mul V (VPairTheta.Ff K Z (M + 2) d)) := by
  unfold VThetaAB.hAB VPairTheta.Ff VXL.sub VPairTheta2.cA VPairTheta2.cB
  rw [← N0BandM.pwR_pw, SU2CharExp.cN_mul K d d]
  generalize pwR K Z (d * d) = P
  generalize cN K d = c
  generalize cN K (M * M) = m0
  generalize cN K ((M + 1) * (M + 1)) = m1
  generalize cN K ((M + 2) * (M + 2)) = m2
  lib_ring

/-- 2·Alt at a, shifted by one -/
theorem tw_shift (f : Nat → R) (a m : Nat) :
    BooleAlt.alt K (fun k => f (a + k)) (m + 1) = K.add (f a) (K.neg (BooleAlt.alt K (fun k => f (a + 1 + k)) m)) := by
  rw [VTauPair.alt_shift K (fun k => f (a + k)) m]
  have e : BooleAlt.alt K (fun k => (fun k => f (a + k)) (k + 1)) m = BooleAlt.alt K (fun k => f (a + 1 + k)) m :=
    VTauPair.alt_ext K _ _ (fun k => by show f (a + (k + 1)) = f (a + 1 + k); rw [show a + (k + 1) = a + 1 + k by lib_nat]) m
  rw [e]
  rfl

set_option maxHeartbeats 0 in
/-- **the bracket as two single tail decreases** -/
theorem br_eq (Z : R) (a xo m : Nat) :
    VTailIIa.br K Z a xo (m + 1) = K.add (Dd K Z a (a + xo) (m + 1)) (K.mul (pwR K Z (2 * (a + xo) + 1)) (Dd K Z (a + 1) (a + xo + 1) m)) := by
  have eV : pwR K Z (4 * (a + xo) + 4) = K.mul (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (2 * (a + xo + 1) + 1)) := by
    rw [← GKS.pwR_add, show 4 * (a + xo) + 4 = 2 * (a + xo) + 1 + (2 * (a + xo + 1) + 1) by lib_nat]
  have e := VTauPair.alt_ext K (fun k => VThetaAB.hAB K Z (VTailIIa.Ac K Z a xo) (VTailIIa.Bc K Z a xo) (a + k)) _
    (fun k => hAB_eq K Z (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo) (a + k)) (m + 1)
  rw [R2aLin.alt_lin K K.one _ (fun k => K.add (K.mul K.one (VPairTheta.Ff K Z (a + xo) (a + k)))
      (K.mul (K.neg (K.add (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (2 * (a + xo) + 1)))) (VPairTheta.Ff K Z (a + xo + 1) (a + k))))
      (fun k => VPairTheta.Ff K Z (a + xo + 2) (a + k)),
    R2aLin.alt_lin K K.one _ (fun k => VPairTheta.Ff K Z (a + xo) (a + k)) (fun k => VPairTheta.Ff K Z (a + xo + 1) (a + k))] at e
  unfold VTailIIa.br VTailIIa.bd Dd tw
  rw [e, tw_shift K (VPairTheta.Ff K Z (a + xo + 1)) a m, tw_shift K (VPairTheta.Ff K Z (a + xo + 2)) a m, eV]
  have e2 : VPairTheta.Ff K Z (a + xo + 1 + 1) = VPairTheta.Ff K Z (a + xo + 2) := rfl
  rw [e2]
  generalize BooleAlt.alt K (fun k => VPairTheta.Ff K Z (a + xo) (a + k)) (m + 1) = A0
  generalize BooleAlt.alt K (fun k => VPairTheta.Ff K Z (a + xo + 1) (a + 1 + k)) m = A1
  generalize BooleAlt.alt K (fun k => VPairTheta.Ff K Z (a + xo + 2) (a + 1 + k)) m = A2
  generalize VPairTheta.Ff K Z (a + xo) a = f0
  generalize VPairTheta.Ff K Z (a + xo + 1) a = f1
  generalize VPairTheta.Ff K Z (a + xo + 2) a = f2
  generalize VPairTheta.Ff K Z (a + xo + 1) (a + 1) = g1
  generalize VPairTheta.Ff K Z (a + xo + 2) (a + 1) = g2
  generalize pwR K Z (2 * (a + xo) + 1) = U
  generalize pwR K Z (2 * (a + xo + 1) + 1) = U'
  lib_ring

/-- **the pair tail bracket is nonnegative for x ≥ 1/100** -/
theorem br_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Z : R) (z0 : O.le K.zero Z) (z1 : O.le Z K.one)
    (h99 : O.le (K.mul (cN K 100) Z) (cN K 99)) (a xo n : Nat) (ha : 31 ≤ a) : O.le K.zero (VTailIIa.br K Z a xo (n + 10)) := by
  cases VQChunk.le_ex ha with
  | intro j hj =>
    subst hj
    have e := br_eq K Z (31 + j) xo (n + 9)
    have e9 : n + 9 + 1 = n + 10 := rfl
    rw [e9] at e
    rw [e]
    have d1 := Dd_nn K O h1 h10 Z z0 z1 h99 j xo (n + 1)
    have e1 : n + 1 + 9 = n + 10 := by lib_nat
    rw [e1] at d1
    have d2 := Dd_nn K O h1 h10 Z z0 z1 h99 (j + 1) xo n
    rw [show 31 + (j + 1) + xo = 31 + j + xo + 1 by lib_nat, show 31 + (j + 1) = 31 + j + 1 by lib_nat] at d2
    exact HeatGoodL.add_nn K O _ _ d1 (O.mul_nonneg _ _ (AreaLower.pw_nn K O Z z0 h1 _) d2)

end VTzTail

#print axioms VTzTail.num
#print axioms VTzTail.rg
#print axioms VTzTail.Ff_w
#print axioms VTzTail.Dd_nn
#print axioms VTzTail.br_eq
#print axioms VTzTail.br_nn

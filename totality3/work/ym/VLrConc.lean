/-
  ym/VLrConc — T45, G78m 6f-A′-2c: the concavity of J(n)/((n+1)(n+4)²) along n, n + 2, n + 4 (heat-lr at L = ∞).
  w = Q⁻² − 1, q = 1 + w, moments G(j) within η ≤ w²S/20 of V − j²·S, with S ≤ wV and 2wV ≤ (2 + w)S.
    jj_eq    J(m) = (m + 4)·J1(m)
    bin_lo, bin_up   24·(q²)^(n+4) between the binomial sums SA and SB (the latter for (n + 1)(q² − 1) ≤ 3)
    main_id  24 q¹²(q²)^(n+4)·(second difference) is the signed combination of VLrConcC, linear in (q²)^(n+4)
    conc     **0 ≤ 2·W(n)W(n+4)·J1(n+2) − W(n+2)W(n+4)·J1(n) − W(n)W(n+2)·J1(n+4)**,   W(n) = (n+1)(n+4)
  Lean 4 core only, no axioms.
-/
import ym.VLrConcC
import ym.VLrRec
import ym.GaussMom
import ym.DiagRho

namespace VLrConc

open YMChain LinkIntegral SU2Char VSosP VLrConcC VLrRec
open LibRing hiding P

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def J1 (Q : R) (G : Nat → R) (m : Nat) : R :=
  K.add (K.mul (pwR K Q 2) (K.mul (KK K Q (m + 2)) (K.add (K.mul (cN K (m + 2)) (G (m + 2))) (K.neg (K.mul (K.mul (cN K (m + 1)) (pwR K Q 2)) (G (m + 3)))))))
    (K.neg (K.mul (pwR K Q (4 * m + 16)) (K.mul (KK K Q m)
      (K.add (K.mul (K.mul (cN K (m + 6)) (pwR K Q 2)) (G (m + 4))) (K.neg (K.mul (cN K (m + 5)) (G (m + 5))))))))

theorem pw4 (Q : R) : pwR K Q 4 = K.mul (pwR K Q 2) (pwR K Q 2) := GKS.pwR_add K Q 2 2

theorem jj_eq (Q : R) (G : Nat → R) (m : Nat) : JJ K Q G m = K.mul (cN K (m + 4)) (J1 K Q G m) := by
  have k : KK K Q m = K.add (K.mul (cN K (m + 2)) (cN K (m + 3))) (K.neg (K.mul (K.mul (cN K (m + 1)) (cN K (m + 4))) (K.mul (pwR K Q 2) (pwR K Q 2)))) := by
    unfold KK
    rw [pw4]
  unfold JJ J1 PP
  rw [k, show m + 2 + 4 = m + 6 by rfl, show m + 2 + 2 = m + 4 by rfl, show m + 2 + 3 = m + 5 by rfl]
  generalize KK K Q (m + 2) = k'
  generalize pwR K Q 2 = z
  generalize pwR K Q (4 * m + 16) = B
  generalize cN K (m + 1) = a1
  generalize cN K (m + 2) = a2
  generalize cN K (m + 3) = a3
  generalize cN K (m + 4) = a4
  generalize cN K (m + 5) = a5
  generalize cN K (m + 6) = a6
  generalize G (m + 2) = g2
  generalize G (m + 3) = g3
  generalize G (m + 4) = g4
  generalize G (m + 5) = g5
  ring_z

/-! ## the binomial bounds -/

def PE3 (n y : E) (k : Nat) : E :=
  .mul (.mul (.mul (.mul (.const 4) (.add n (.const 4))) (.add n (.const 3))) (.add n (.const 2))) (.pow y k)

def SAy (n y : E) : E :=
  .add (.add (.add (.const 24) (.mul (.mul (.const 24) (.add n (.const 4))) y))
    (.mul (.mul (.mul (.const 12) (.add n (.const 4))) (.add n (.const 3))) (.pow y 2))) (PE3 n y 3)

def SBy (n y : E) : E :=
  .add (SAy n y) (.mul (.mul (.mul (.mul (.mul (.const 4) (.add n (.const 4))) (.add n (.const 3))) (.add n (.const 2))) (.add n (.const 1))) (.pow y 4))

def ev2 (N y : R) (e : E) : R := eval K (asg K [N, y]) e

set_option maxRecDepth 100000 in
theorem cLo0 : RingD.check (.mul (.const 24) (.pow (.add .one (.var 1)) 4)) (.add (SAy .zero (.var 1)) (.mul (.const 24) (.pow (.var 1) 4))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cLoS : RingD.check (.mul (.add .one (.var 1)) (SAy (.var 0) (.var 1))) (.add (SAy (.add .one (.var 0)) (.var 1)) (PE3 (.var 0) (.var 1) 4)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cUp0 : RingD.check (SBy .zero (.var 1)) (.add (.mul (.const 24) (.pow (.add .one (.var 1)) 4)) (.mul (.const 72) (.pow (.var 1) 4))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cUpS : RingD.check (SBy (.add .one (.var 0)) (.var 1)) (.add (.mul (.add .one (.var 1)) (SBy (.var 0) (.var 1)))
    (.mul (PE3 (.var 0) (.var 1) 4) (.sub (.const 3) (.mul (.add .one (.var 0)) (.var 1))))) = true := by
  decide +kernel

variable (h1 : O.le K.zero K.one)

include h1 in
theorem pe3_nn (N y : R) (hN : O.le K.zero N) (hy : O.le K.zero y) : O.le K.zero (ev2 K N y (PE3 (.var 0) (.var 1) 4)) := by
  have c : ∀ k, O.le K.zero (LibRing.castN K k) := fun k => by rw [castN_eq]; exact B2Box.cN_nn K O h1 k
  exact O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 4) (HeatGoodL.add_nn K O _ _ hN (c 4)))
    (HeatGoodL.add_nn K O _ _ hN (c 3))) (HeatGoodL.add_nn K O _ _ hN (c 2))) (VSosP.pw_nn K O y h1 hy 4)

def c24 : R := LibRing.castN K 24

include h1 in
theorem bin_lo (y : R) (hy : O.le K.zero y) : ∀ n : Nat,
    O.le (ev2 K (cN K n) y (SAy (.var 0) (.var 1))) (K.mul (c24 K) (LibRing.pw K (K.add K.one y) (n + 4)))
  | 0 => by
    have e := RingD.sound K (asg K [cN K 0, y]) _ _ cLo0
    have e' : K.mul (c24 K) (LibRing.pw K (K.add K.one y) 4)
        = K.add (ev2 K (cN K 0) y (SAy (.var 0) (.var 1))) (K.mul (c24 K) (LibRing.pw K y 4)) := e
    rw [show 0 + 4 = 4 by rfl, e']
    apply VThetaLo.le_of_sub_nn K O
    have c0 : O.le K.zero (c24 K) := by unfold c24; rw [castN_eq]; exact B2Box.cN_nn K O h1 24
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ c0 (VSosP.pw_nn K O y h1 hy 4)) (R2aAbs.leq K O _ _ ?_)
    generalize K.mul (c24 K) (LibRing.pw K y 4) = a
    generalize ev2 K (cN K 0) y (SAy (.var 0) (.var 1)) = b
    lib_ring
  | n + 1 => by
    have ih := bin_lo y hy n
    have e := RingD.sound K (asg K [cN K n, y]) _ _ cLoS
    have e' : K.mul (K.add K.one y) (ev2 K (cN K n) y (SAy (.var 0) (.var 1)))
        = K.add (ev2 K (cN K (n + 1)) y (SAy (.var 0) (.var 1))) (ev2 K (cN K n) y (PE3 (.var 0) (.var 1) 4)) := e
    have q0 := HeatGoodL.add_nn K O _ _ h1 hy
    have m := O.mul_nonneg _ _ q0 (VHPart.le_sub K O _ _ ih)
    have p := pe3_nn K O h1 (cN K n) y (B2Box.cN_nn K O h1 n) hy
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ m p) (R2aAbs.leq K O _ _ ?_)
    have e2 : LibRing.pw K (K.add K.one y) (n + 1 + 4) = K.mul (LibRing.pw K (K.add K.one y) (n + 4)) (K.add K.one y) := by
      rw [show n + 1 + 4 = n + 4 + 1 by lib_nat]
      rfl
    rw [e2]
    generalize ev2 K (cN K (n + 1)) y (SAy (.var 0) (.var 1)) = u at e' ⊢
    generalize ev2 K (cN K n) y (PE3 (.var 0) (.var 1) 4) = v at e' ⊢
    generalize ev2 K (cN K n) y (SAy (.var 0) (.var 1)) = t at e' ⊢
    generalize LibRing.pw K (K.add K.one y) (n + 4) = P
    generalize K.add K.one y = q at e' ⊢
    generalize c24 K = c
    have e3 : u = K.add (K.mul q t) (K.neg v) := by
      rw [e']
      lib_ring
    rw [e3]
    lib_ring

include h1 in
theorem bin_up (y : R) (hy : O.le K.zero y) : ∀ n : Nat, O.le (K.mul (cN K (n + 1)) y) (cN K 3) →
    O.le (K.mul (c24 K) (LibRing.pw K (K.add K.one y) (n + 4))) (ev2 K (cN K n) y (SBy (.var 0) (.var 1)))
  | 0, _ => by
    have e := RingD.sound K (asg K [cN K 0, y]) _ _ cUp0
    have e' : ev2 K (cN K 0) y (SBy (.var 0) (.var 1))
        = K.add (K.mul (c24 K) (LibRing.pw K (K.add K.one y) 4)) (K.mul (LibRing.castN K 72) (LibRing.pw K y 4)) := e
    rw [show 0 + 4 = 4 by rfl, e']
    apply VThetaLo.le_of_sub_nn K O
    have c0 : O.le K.zero (LibRing.castN K 72) := by rw [castN_eq]; exact B2Box.cN_nn K O h1 72
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ c0 (VSosP.pw_nn K O y h1 hy 4)) (R2aAbs.leq K O _ _ ?_)
    generalize K.mul (LibRing.castN K 72) (LibRing.pw K y 4) = a
    generalize K.mul (c24 K) (LibRing.pw K (K.add K.one y) 4) = b
    lib_ring
  | n + 1, h => by
    have hn : O.le (K.mul (cN K (n + 1)) y) (cN K 3) :=
      O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 (n + 1) (n + 1 + 1) (Nat.le_succ _)) hy) h
    have ih := bin_up y hy n hn
    have e := RingD.sound K (asg K [cN K n, y]) _ _ cUpS
    have e' : ev2 K (cN K (n + 1)) y (SBy (.var 0) (.var 1))
        = K.add (K.mul (K.add K.one y) (ev2 K (cN K n) y (SBy (.var 0) (.var 1))))
          (K.mul (ev2 K (cN K n) y (PE3 (.var 0) (.var 1) 4)) (K.add (LibRing.castN K 3) (K.neg (K.mul (cN K (n + 1)) y)))) := e
    have q0 := HeatGoodL.add_nn K O _ _ h1 hy
    have m := O.mul_nonneg _ _ q0 (VHPart.le_sub K O _ _ ih)
    have s3 := VHPart.le_sub K O _ _ hn
    rw [← castN_eq K 3] at s3
    have p := O.mul_nonneg _ _ (pe3_nn K O h1 (cN K n) y (B2Box.cN_nn K O h1 n) hy) s3
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ m p) (R2aAbs.leq K O _ _ ?_)
    have e2 : LibRing.pw K (K.add K.one y) (n + 1 + 4) = K.mul (LibRing.pw K (K.add K.one y) (n + 4)) (K.add K.one y) := by
      rw [show n + 1 + 4 = n + 4 + 1 by lib_nat]
      rfl
    rw [e2, e']
    generalize K.mul (ev2 K (cN K n) y (PE3 (.var 0) (.var 1) 4)) (K.add (LibRing.castN K 3) (K.neg (K.mul (cN K (n + 1)) y))) = v
    generalize ev2 K (cN K n) y (SBy (.var 0) (.var 1)) = t
    generalize LibRing.pw K (K.add K.one y) (n + 4) = P
    generalize K.add K.one y = q
    generalize c24 K = c
    lib_ring

/-! ## the combination as real numbers -/

section comb
variable (W0 W2 W4 k0 k2 k4 k6 q : R) (n g : Nat → R)

/-- the part multiplied by (q²)^(n+4) -/
def AA (t : R) : R :=
  K.add (K.add (K.neg (K.mul W0 (K.mul k2 (K.add (K.mul (K.mul (n 2) q) (g 2)) (K.neg (K.mul (n 1) (g 3)))))))
    (K.mul t (K.mul W2 (K.mul k4 (K.add (K.mul (K.mul (n 4) q) (g 4)) (K.neg (K.mul (n 3) (g 5))))))))
    (K.neg (K.mul W4 (K.mul k6 (K.add (K.mul (K.mul (n 6) q) (g 6)) (K.neg (K.mul (n 5) (g 7)))))))

/-- the part without it -/
def CC (t q8 q4 q2 : R) : R :=
  K.add (K.add (K.neg (K.mul (K.mul W0 q8) (K.mul k0 (K.add (K.mul (K.mul (n 6) q) (g 4)) (K.neg (K.mul (K.mul (n 5) q2) (g 5)))))))
    (K.mul t (K.mul (K.mul W2 q4) (K.mul k2 (K.add (K.mul (K.mul (n 8) q) (g 6)) (K.neg (K.mul (K.mul (n 7) q2) (g 7))))))))
    (K.neg (K.mul W4 (K.mul k4 (K.add (K.mul (K.mul (n 10) q) (g 8)) (K.neg (K.mul (K.mul (n 9) q2) (g 9)))))))

def XX (s c t q8 q4 q2 : R) : R :=
  K.add (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul W0 k2) q8) s) (n 2)) q) (g 2)))
  (K.add (K.mul (K.mul (K.mul (K.mul (K.mul W0 k2) q8) s) (n 1)) (g 3))
  (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul t W2) k4) q8) s) (n 4)) q) (g 4))
  (K.add (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul t W2) k4) q8) s) (n 3)) (g 5)))
  (K.add (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul W4 k6) q8) s) (n 6)) q) (g 6)))
  (K.add (K.mul (K.mul (K.mul (K.mul (K.mul W4 k6) q8) s) (n 5)) (g 7))
  (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul c W0) k0) q8) (n 6)) q) (g 4))
  (K.add (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul c W0) k0) q8) (n 5)) q2) (g 5)))
  (K.add (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul t c) W2) k2) q4) (n 8)) q) (g 6)))
  (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul t c) W2) k2) q4) (n 7)) q2) (g 7))
  (K.add (K.mul (K.mul (K.mul (K.mul (K.mul c W4) k4) (n 10)) q) (g 8))
  (K.add (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul c W4) k4) (n 9)) q2) (g 9))) K.zero)))))))))))

theorem xx_eq (s c t q8 q4 q2 : R) : XX K W0 W2 W4 k0 k2 k4 k6 q n g s c t q8 q4 q2
    = K.add (K.mul (K.mul q8 s) (AA K W0 W2 W4 k2 k4 k6 q n g t)) (K.neg (K.mul c (CC K W0 W2 W4 k0 k2 k4 q n g t q8 q4 q2))) := by
  unfold XX AA CC
  generalize n 1 = n1
  generalize n 2 = n2
  generalize n 3 = n3
  generalize n 4 = n4
  generalize n 5 = n5
  generalize n 6 = n6
  generalize n 7 = n7
  generalize n 8 = n8
  generalize n 9 = n9
  generalize n 10 = n10
  generalize g 2 = g2
  generalize g 3 = g3
  generalize g 4 = g4
  generalize g 5 = g5
  generalize g 6 = g6
  generalize g 7 = g7
  generalize g 8 = g8
  generalize g 9 = g9
  ring_z
end comb

def ep (ρ : Nat → R) (p : P) : R := eval K ρ (toE p)
def NN (ρ : Nat → R) (j : Nat) : R := K.add (ρ 0) (LibRing.castN K j)

theorem val_mk (ρ : Nat → R) (g : Nat → R) (S : P) : valG K ρ g (mkL S)
    = XX K (ep K ρ w0) (ep K ρ w2) (ep K ρ w4) (ep K ρ (KQ 2 3)) (ep K ρ (KQ 4 5)) (ep K ρ (KQ 6 7)) (ep K ρ (KQ 8 9))
        (ep K ρ qp) (NN K ρ) g (ep K ρ S) (c24 K) (LibRing.castN K 2) (LibRing.pw K (ep K ρ qp) 8) (LibRing.pw K (ep K ρ qp) 4)
        (LibRing.pw K (ep K ρ qp) 2) := rfl

/-- one J1, scaled: the first half -/
theorem la (q z k kq a b g g' : R) (hz : K.mul q z = K.one) (hk : K.mul (K.mul q q) k = kq) :
    K.mul (K.mul (K.mul q q) (K.mul q q)) (K.mul z (K.mul k (K.add (K.mul a g) (K.neg (K.mul (K.mul b z) g')))))
      = K.mul kq (K.add (K.mul (K.mul a q) g) (K.neg (K.mul b g'))) := by
  have e : K.mul (K.mul (K.mul q q) (K.mul q q)) (K.mul z (K.mul k (K.add (K.mul a g) (K.neg (K.mul (K.mul b z) g')))))
      = K.mul (K.mul (K.mul q q) k) (K.add (K.mul (K.mul q z) (K.mul (K.mul a q) g)) (K.neg (K.mul (K.mul (K.mul q z) (K.mul q z)) (K.mul b g')))) := by
    lib_ring
  rw [e, hk, hz]
  lib_ring

theorem lb (q z k kq a b g g' : R) (hz : K.mul q z = K.one) (hk : K.mul (K.mul q q) k = kq) :
    K.mul (K.mul (K.mul q q) (K.mul q q)) (K.mul k (K.add (K.mul (K.mul a z) g) (K.neg (K.mul b g'))))
      = K.mul kq (K.add (K.mul (K.mul a q) g) (K.neg (K.mul (K.mul b (LibRing.pw K q 2)) g'))) := by
  have e : K.mul (K.mul (K.mul q q) (K.mul q q)) (K.mul k (K.add (K.mul (K.mul a z) g) (K.neg (K.mul b g'))))
      = K.mul (K.mul (K.mul q q) k) (K.add (K.mul (K.mul q z) (K.mul (K.mul a q) g)) (K.neg (K.mul (K.mul b (K.mul q q)) g'))) := by
    lib_ring
  have e2 : LibRing.pw K q 2 = K.mul q q := by
    show K.mul (K.mul K.one q) q = K.mul q q
    rw [K.one_mul]
  rw [e, hk, hz, e2]
  lib_ring

theorem tb (Q q : R) (hz : K.mul q (pwR K Q 2) = K.one) : ∀ k, K.mul (LibRing.pw K (K.mul q q) k) (pwR K Q (4 * k)) = K.one
  | 0 => K.one_mul _
  | k + 1 => by
    have e : pwR K Q (4 * (k + 1)) = K.mul (pwR K Q (4 * k)) (K.mul (pwR K Q 2) (pwR K Q 2)) := by
      rw [← pw4, ← GKS.pwR_add]
      rfl
    have ih := tb Q q hz k
    rw [e]
    show K.mul (K.mul (LibRing.pw K (K.mul q q) k) (K.mul q q)) _ = _
    have f : K.mul (K.mul (LibRing.pw K (K.mul q q) k) (K.mul q q)) (K.mul (pwR K Q (4 * k)) (K.mul (pwR K Q 2) (pwR K Q 2)))
        = K.mul (K.mul (LibRing.pw K (K.mul q q) k) (pwR K Q (4 * k))) (K.mul (K.mul q (pwR K Q 2)) (K.mul q (pwR K Q 2))) := by
      generalize LibRing.pw K (K.mul q q) k = a
      generalize pwR K Q (4 * k) = b
      generalize pwR K Q 2 = z
      lib_ring
    rw [f, ih, hz]
    lib_ring

theorem cNN (n j : Nat) (ρ : Nat → R) (hρ : ρ 0 = cN K n) : cN K (n + j) = NN K ρ j := by
  unfold NN
  rw [hρ, castN_eq, SU2Char.cN_add]

/-- q²·KK(n + s) -/
theorem kq (Q w : R) (hz : K.mul (K.add K.one w) (pwR K Q 2) = K.one) (n s : Nat) (ρ : Nat → R) (hρ : ρ 0 = cN K n) (hw : ρ 1 = w) :
    K.mul (K.mul (K.add K.one w) (K.add K.one w)) (KK K Q (n + s)) = ep K ρ (KQ (s + 2) (s + 3)) := by
  have e : ep K ρ (KQ (s + 2) (s + 3)) = K.add (K.mul (K.mul (NN K ρ (s + 2)) (NN K ρ (s + 3)))
      (K.add (K.mul (LibRing.castN K 2) (ρ 1)) (K.mul (ρ 1) (ρ 1)))) (LibRing.castN K 2) := rfl
  have n2 : NN K ρ (s + 2) = K.add K.one (cN K (n + s + 1)) := by rw [← cNN K n (s + 2) ρ hρ]; rfl
  have n3 : NN K ρ (s + 3) = K.add K.one (K.add K.one (cN K (n + s + 1))) := by rw [← cNN K n (s + 3) ρ hρ]; rfl
  rw [e, n2, n3, hw]
  unfold KK
  have c2 : cN K (n + s + 2) = K.add K.one (cN K (n + s + 1)) := rfl
  have c3 : cN K (n + s + 3) = K.add K.one (K.add K.one (cN K (n + s + 1))) := rfl
  have c4 : cN K (n + s + 4) = K.add K.one (K.add K.one (K.add K.one (cN K (n + s + 1)))) := rfl
  rw [c2, c3, c4, pw4]
  generalize cN K (n + s + 1) = m
  have f : K.mul (K.mul (K.add K.one w) (K.add K.one w)) (K.add (K.mul (K.add K.one m) (K.add K.one (K.add K.one m)))
        (K.neg (K.mul (K.mul m (K.add K.one (K.add K.one (K.add K.one m)))) (K.mul (pwR K Q 2) (pwR K Q 2)))))
      = K.add (K.mul (K.mul (K.add K.one w) (K.add K.one w)) (K.mul (K.add K.one m) (K.add K.one (K.add K.one m))))
        (K.neg (K.mul (K.mul m (K.add K.one (K.add K.one (K.add K.one m))))
          (K.mul (K.mul (K.add K.one w) (pwR K Q 2)) (K.mul (K.add K.one w) (pwR K Q 2))))) := by
    generalize pwR K Q 2 = z
    generalize K.add K.one w = q
    ring_z
  rw [f, hz]
  show _ = K.add (K.mul (K.mul (K.add K.one m) (K.add K.one (K.add K.one m)))
      (K.add (K.mul (K.add K.one (K.add K.one K.zero)) w) (K.mul w w))) (K.add K.one (K.add K.one K.zero))
  ring_z

def rh (w : R) (n : Nat) : Nat → R := asg K [cN K n, w]

/-- the second difference of J/((n+1)(n+4)²), cross-multiplied -/
def DD (Q : R) (G : Nat → R) (w : R) (n : Nat) : R :=
  K.add (K.add (K.neg (K.mul (ep K (rh K w n) w0) (J1 K Q G n))) (K.mul (LibRing.castN K 2) (K.mul (ep K (rh K w n) w2) (J1 K Q G (n + 2)))))
    (K.neg (K.mul (ep K (rh K w n) w4) (J1 K Q G (n + 4))))

/-- linear bookkeeping of the three J1 = u − B·v -/
theorem lin (W0 W2 W4 u0 v0 u2 v2 u4 v4 B0 B2 B4 T q4 q8 a0 a2 a4 b0 b2 b4 t q4' : R)
    (e0 : K.mul q4 u0 = a0) (e2 : K.mul q4 u2 = a2) (e4 : K.mul q4 u4 = a4)
    (f0 : K.mul q4 v0 = b0) (f2 : K.mul q4 v2 = b2) (f4 : K.mul q4 v4 = b4)
    (g0 : K.mul T B0 = K.one) (g2 : K.mul q8 (K.mul T B2) = q4') (g4 : K.mul q8 (K.mul T B4) = K.one) :
    K.mul (K.mul (K.mul q8 q4) T) (K.add (K.add (K.neg (K.mul W0 (K.add u0 (K.neg (K.mul B0 v0))))) (K.mul t (K.mul W2 (K.add u2 (K.neg (K.mul B2 v2))))))
        (K.neg (K.mul W4 (K.add u4 (K.neg (K.mul B4 v4))))))
      = K.add (K.mul (K.mul q8 T) (K.add (K.add (K.neg (K.mul W0 a0)) (K.mul t (K.mul W2 a2))) (K.neg (K.mul W4 a4))))
          (K.neg (K.add (K.add (K.neg (K.mul (K.mul W0 q8) b0)) (K.mul t (K.mul (K.mul W2 q4') b2))) (K.neg (K.mul W4 b4)))) := by
  rw [← g2, ← e0, ← e2, ← e4, ← f0, ← f2, ← f4]
  have h0 : K.mul (K.mul W0 q8) (K.mul q4 v0) = K.mul (K.mul T B0) (K.mul (K.mul W0 q8) (K.mul q4 v0)) := by rw [g0, K.one_mul]
  have h4 : K.mul W4 (K.mul q4 v4) = K.mul (K.mul q8 (K.mul T B4)) (K.mul W4 (K.mul q4 v4)) := by rw [g4, K.one_mul]
  rw [h0, h4]
  ring_z

theorem main_id (Q w : R) (hz : K.mul (K.add K.one w) (pwR K Q 2) = K.one) (G : Nat → R) (n : Nat) :
    K.mul (K.mul (K.mul (LibRing.pw K (K.add K.one w) 8) (K.mul (K.mul (K.add K.one w) (K.add K.one w)) (K.mul (K.add K.one w) (K.add K.one w))))
        (LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (n + 4))) (DD K Q G w n)
      = K.add (K.mul (K.mul (LibRing.pw K (K.add K.one w) 8) (LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (n + 4)))
            (AA K (ep K (rh K w n) w0) (ep K (rh K w n) w2) (ep K (rh K w n) w4) (ep K (rh K w n) (KQ 4 5)) (ep K (rh K w n) (KQ 6 7))
              (ep K (rh K w n) (KQ 8 9)) (K.add K.one w) (NN K (rh K w n)) (fun j => G (n + j)) (LibRing.castN K 2)))
          (K.neg (CC K (ep K (rh K w n) w0) (ep K (rh K w n) w2) (ep K (rh K w n) w4) (ep K (rh K w n) (KQ 2 3)) (ep K (rh K w n) (KQ 4 5))
              (ep K (rh K w n) (KQ 6 7)) (K.add K.one w) (NN K (rh K w n)) (fun j => G (n + j)) (LibRing.castN K 2)
              (LibRing.pw K (K.add K.one w) 8) (LibRing.pw K (K.add K.one w) 4) (LibRing.pw K (K.add K.one w) 2))) := by
  have hρ : rh K w n 0 = cN K n := rfl
  have hw : rh K w n 1 = w := rfl
  have nn : ∀ j, cN K (n + j) = NN K (rh K w n) j := fun j => cNN K n j _ hρ
  have k0 := kq K Q w hz n 0 _ hρ hw
  have k2 := kq K Q w hz n 2 _ hρ hw
  have k4 := kq K Q w hz n 4 _ hρ hw
  have k6 := kq K Q w hz n 6 _ hρ hw
  have B0 : K.mul (LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (n + 4)) (pwR K Q (4 * n + 16)) = K.one := by
    have := tb K Q _ hz (n + 4)
    rw [show 4 * (n + 4) = 4 * n + 16 by lib_nat] at this
    exact this
  have p8 : pwR K Q 8 = K.mul (K.mul (pwR K Q 2) (pwR K Q 2)) (K.mul (pwR K Q 2) (pwR K Q 2)) := by
    rw [← pw4, ← GKS.pwR_add]
  have B2 : pwR K Q (4 * (n + 2) + 16) = K.mul (pwR K Q (4 * n + 16)) (pwR K Q 8) := by
    rw [← GKS.pwR_add, show 4 * (n + 2) + 16 = 4 * n + 16 + 8 by lib_nat]
  have B4 : pwR K Q (4 * (n + 4) + 16) = K.mul (pwR K Q (4 * n + 16)) (K.mul (pwR K Q 8) (pwR K Q 8)) := by
    rw [← GKS.pwR_add, ← GKS.pwR_add, show 4 * (n + 4) + 16 = 4 * n + 16 + (8 + 8) by lib_nat]
  have u8 : LibRing.pw K (K.add K.one w) 8 = K.mul (K.mul (K.mul (K.add K.one w) (K.add K.one w)) (K.mul (K.add K.one w) (K.add K.one w)))
      (K.mul (K.mul (K.add K.one w) (K.add K.one w)) (K.mul (K.add K.one w) (K.add K.one w))) := by
    show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one _) _) _) _) _) _) _) _ = _
    generalize K.add K.one w = q
    lib_ring
  have u4 : LibRing.pw K (K.add K.one w) 4 = K.mul (K.mul (K.add K.one w) (K.add K.one w)) (K.mul (K.add K.one w) (K.add K.one w)) := by
    show K.mul (K.mul (K.mul (K.mul K.one _) _) _) _ = _
    generalize K.add K.one w = q
    lib_ring
  have g2 : K.mul (LibRing.pw K (K.add K.one w) 8) (K.mul (LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (n + 4)) (pwR K Q (4 * (n + 2) + 16)))
      = LibRing.pw K (K.add K.one w) 4 := by
    rw [B2, u8, u4, p8]
    generalize LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (n + 4) = T at B0 ⊢
    generalize pwR K Q (4 * n + 16) = B at B0 ⊢
    generalize pwR K Q 2 = z at hz ⊢
    generalize K.add K.one w = q at hz ⊢
    have e : K.mul (K.mul (K.mul (K.mul q q) (K.mul q q)) (K.mul (K.mul q q) (K.mul q q))) (K.mul T (K.mul B (K.mul (K.mul z z) (K.mul z z))))
        = K.mul (K.mul T B) (K.mul (K.mul (K.mul (K.mul q z) (K.mul q z)) (K.mul (K.mul q z) (K.mul q z))) (K.mul (K.mul q q) (K.mul q q))) := by
      ring_z
    rw [e, B0, hz]
    lib_ring
  have g4 : K.mul (LibRing.pw K (K.add K.one w) 8) (K.mul (LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (n + 4)) (pwR K Q (4 * (n + 4) + 16)))
      = K.one := by
    rw [B4, u8, p8]
    generalize LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (n + 4) = T at B0 ⊢
    generalize pwR K Q (4 * n + 16) = B at B0 ⊢
    generalize pwR K Q 2 = z at hz ⊢
    generalize K.add K.one w = q at hz ⊢
    have e : K.mul (K.mul (K.mul (K.mul q q) (K.mul q q)) (K.mul (K.mul q q) (K.mul q q)))
          (K.mul T (K.mul B (K.mul (K.mul (K.mul z z) (K.mul z z)) (K.mul (K.mul z z) (K.mul z z)))))
        = K.mul (K.mul T B) (K.mul (K.mul (K.mul (K.mul q z) (K.mul q z)) (K.mul (K.mul q z) (K.mul q z)))
            (K.mul (K.mul (K.mul q z) (K.mul q z)) (K.mul (K.mul q z) (K.mul q z)))) := by
      ring_z
    rw [e, B0, hz]
    lib_ring
  have L := fun (s a b : Nat) => la K (K.add K.one w) (pwR K Q 2) (KK K Q (n + (s + 2))) (ep K (rh K w n) (KQ (s + 2 + 2) (s + 2 + 3)))
    (NN K (rh K w n) (s + 2)) (NN K (rh K w n) (s + 1)) (G (n + (s + 2))) (G (n + (s + 3))) hz (kq K Q w hz n (s + 2) _ hρ hw)
  have M := fun (s : Nat) => lb K (K.add K.one w) (pwR K Q 2) (KK K Q (n + s)) (ep K (rh K w n) (KQ (s + 2) (s + 3)))
    (NN K (rh K w n) (s + 6)) (NN K (rh K w n) (s + 5)) (G (n + (s + 4))) (G (n + (s + 5))) hz (kq K Q w hz n s _ hρ hw)
  have j : ∀ s, J1 K Q G (n + s) = K.add (K.mul (pwR K Q 2) (K.mul (KK K Q (n + (s + 2)))
        (K.add (K.mul (NN K (rh K w n) (s + 2)) (G (n + (s + 2)))) (K.neg (K.mul (K.mul (NN K (rh K w n) (s + 1)) (pwR K Q 2)) (G (n + (s + 3))))))))
      (K.neg (K.mul (pwR K Q (4 * (n + s) + 16)) (K.mul (KK K Q (n + s))
        (K.add (K.mul (K.mul (NN K (rh K w n) (s + 6)) (pwR K Q 2)) (G (n + (s + 4)))) (K.neg (K.mul (NN K (rh K w n) (s + 5)) (G (n + (s + 5))))))))) := by
    intro s
    rw [← nn (s + 2), ← nn (s + 1), ← nn (s + 6), ← nn (s + 5)]
    rfl
  have r := lin K (ep K (rh K w n) w0) (ep K (rh K w n) w2) (ep K (rh K w n) w4) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LibRing.castN K 2) _
    (L 0 0 0) (L 2 0 0) (L 4 0 0) (M 0) (M 2) (M 4) B0 g2 g4
  unfold DD
  rw [show J1 K Q G n = _ from j 0, j 2, j 4]
  exact r

include h1 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **the second difference is nonnegative** -/
theorem conc (h10 : K.one ≠ K.zero) (Q w : R) (hz : K.mul (K.add K.one w) (pwR K Q 2) = K.one) (hw : YMChain.Pos K O w)
    (hw9 : O.le (K.mul (cN K 9) w) K.one) (n : Nat)
    (h4 : O.le (K.mul (cN K 4) (K.mul (cN K n) w)) (cN K 5))
    (h3 : O.le (K.mul (cN K (n + 1)) (K.add (K.mul (cN K 2) w) (K.mul w w))) (cN K 3))
    (G : Nat → R) (V S η : R) (hS : O.le K.zero S) (hV0 : O.le S (K.mul w V))
    (hV1 : O.le (K.mul (cN K 2) (K.mul w V)) (K.mul (K.add (cN K 2) w) S))
    (hη : O.le (K.mul (cN K 20) η) (K.mul (K.mul w w) S))
    (hG : ∀ j, 2 ≤ j → j ≤ 9 → Near K O (rh K w n) (fun j => G (n + j)) V S η j) : O.le K.zero (DD K Q G w n) := by
  have dom : Dom K O (rh K w n) := ⟨h1, B2Box.cN_nn K O h1 n, hw.1, h4, hw9⟩
  have qp0 : YMChain.Pos K O (K.add K.one w) := ⟨HeatGoodL.add_nn K O _ _ h1 hw.1, by rw [K.add_comm]; exact DiagRho.add_ne K O w K.one hw.1 h1 h10⟩
  have hd : YMChain.Pos K O (eval K (rh K w n) dE) := by
    have c60 : YMChain.Pos K O (LibRing.castN K 60) := by rw [castN_eq]; exact B2Box.pos_succ K O h1 h10 59
    have q' : YMChain.Pos K O (K.add (LibRing.castN K 1) w) := by
      rw [castN_eq, show K.add (cN K 1) w = K.add K.one w by show K.add (K.add K.one K.zero) w = _; lib_ring]
      exact qp0
    exact B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ c60 hw) q'
  have Vl : O.le (K.mul (eval K (rh K w n) (vE 60)) S) (K.mul (eval K (rh K w n) dE) V) := by
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 60) qp0.1) (VHPart.le_sub K O _ _ hV0)
    have b := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 5) (O.mul_nonneg _ _ hw.1 hw.1)) hS
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a b) (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.mul (K.mul (K.mul (LibRing.castN K 60) w) (K.add (LibRing.castN K 1) w)) V)
      (K.neg (K.mul (K.add (K.add (K.mul (LibRing.castN K 60) (LibRing.pw K (K.add (LibRing.castN K 1) w) 2))
        (K.neg (K.mul (LibRing.castN K 60) (K.mul w (K.add (LibRing.castN K 1) w))))) (K.neg (K.mul (LibRing.castN K 5) (LibRing.pw K w 2)))) S))
    rw [castN_eq, castN_eq, castN_eq]
    show _ = K.add (K.mul (K.mul (K.mul (cN K 60) w) (K.add (K.add K.one K.zero) w)) V)
      (K.neg (K.mul (K.add (K.add (K.mul (cN K 60) (K.mul (K.mul K.one (K.add (K.add K.one K.zero) w)) (K.add (K.add K.one K.zero) w)))
        (K.neg (K.mul (cN K 60) (K.mul w (K.add (K.add K.one K.zero) w))))) (K.neg (K.mul (cN K 5) (K.mul (K.mul K.one w) w)))) S))
    generalize cN K 60 = c60
    generalize cN K 5 = c5
    ring_z
  have Vh : O.le (K.mul (eval K (rh K w n) dE) V) (K.mul (eval K (rh K w n) (vE 24)) S) := by
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 30) qp0.1) (VHPart.le_sub K O _ _ hV1)
    have b := O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 6) hw.1) (O.mul_nonneg _ _ hw.1 hw.1)) hS
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a b) (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.mul (K.add (K.add (K.mul (LibRing.castN K 60) (LibRing.pw K (K.add (LibRing.castN K 1) w) 2))
        (K.neg (K.mul (LibRing.castN K 24) (K.mul w (K.add (LibRing.castN K 1) w))))) (K.neg (K.mul (LibRing.castN K 5) (LibRing.pw K w 2)))) S)
      (K.neg (K.mul (K.mul (K.mul (LibRing.castN K 60) w) (K.add (LibRing.castN K 1) w)) V))
    rw [castN_eq, castN_eq, castN_eq, castN_eq]
    have e60 : cN K 60 = K.mul (cN K 2) (cN K 30) := SU2CharExp.cN_mul K 2 30
    have e30 : cN K 30 = K.add (cN K 24) (cN K 6) := SU2Char.cN_add K 24 6
    have e6 : cN K 6 = K.add (cN K 5) K.one := by rw [show cN K 6 = cN K (5 + 1) by rfl, SU2Char.cN_add]; show K.add (cN K 5) (K.add K.one K.zero) = _; lib_ring
    show _ = K.add (K.mul (K.add (K.add (K.mul (cN K 60) (K.mul (K.mul K.one (K.add (K.add K.one K.zero) w)) (K.add (K.add K.one K.zero) w)))
        (K.neg (K.mul (cN K 24) (K.mul w (K.add (K.add K.one K.zero) w))))) (K.neg (K.mul (cN K 5) (K.mul (K.mul K.one w) w)))) S)
      (K.neg (K.mul (K.mul (K.mul (cN K 60) w) (K.add (K.add K.one K.zero) w)) V))
    rw [e60, e30, e6]
    show K.add (K.mul (K.mul (K.add (cN K 24) (K.add (cN K 5) K.one)) (K.add K.one w)) (K.add (K.mul (K.add (K.add K.one (K.add K.one K.zero)) w) S) (K.neg (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul w V))))) _
      = K.add (K.mul (K.add (K.add (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add (cN K 24) (K.add (cN K 5) K.one))) _) _) _) S) _
    show K.add (K.mul (K.mul (K.add (cN K 24) (K.add (cN K 5) K.one)) (K.add K.one w)) (K.add (K.mul (K.add (K.add K.one (K.add K.one K.zero)) w) S) (K.neg (K.mul (K.add K.one (K.add K.one K.zero)) (K.mul w V))))) _
      = K.add (K.mul (K.add (K.add (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add (cN K 24) (K.add (cN K 5) K.one))) _) _) _) S)
        (K.neg (K.mul (K.mul (K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add (cN K 24) (K.add (cN K 5) K.one))) w) _) V))
    generalize cN K 24 = c24'
    generalize cN K 5 = c5
    ring_z
  have hη' : O.le (K.mul (eval K (rh K w n) dE) η) (K.mul (eval K (rh K w n) hE) S) := by
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 3) hw.1) qp0.1) (VHPart.le_sub K O _ _ hη)
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.mul (K.mul (K.mul (LibRing.castN K 3) (LibRing.pw K w 3)) (K.add (LibRing.castN K 1) w)) S)
      (K.neg (K.mul (K.mul (K.mul (LibRing.castN K 60) w) (K.add (LibRing.castN K 1) w)) η))
    rw [castN_eq, castN_eq, castN_eq, show cN K 60 = K.mul (cN K 3) (cN K 20) from SU2CharExp.cN_mul K 3 20]
    show _ = K.add (K.mul (K.mul (K.mul (cN K 3) (K.mul (K.mul (K.mul K.one w) w) w)) (K.add (K.add K.one K.zero) w)) S)
      (K.neg (K.mul (K.mul (K.mul (K.mul (cN K 3) (cN K 20)) w) (K.add (K.add K.one K.zero) w)) η))
    generalize cN K 3 = c3
    generalize cN K 20 = c20
    ring_z
  have near : ∀ Sp : P, ∀ t, t ∈ mkL Sp → Near K O (rh K w n) (fun j => G (n + j)) V S η t.2.2 := by
    intro Sp t ht
    have hj : 2 ≤ t.2.2 ∧ t.2.2 ≤ 9 := by
      unfold mkL at ht
      repeat (cases ht with
        | head => exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
        | tail _ ht => ?_)
      cases ht
    exact hG _ hj.1 hj.2
  have vA : O.le K.zero (valG K (rh K w n) (fun j => G (n + j)) LA) :=
    cert K O h10 _ dom _ V S η LA _ _ _ _ _ _ _ _ cA0 cA1 hd hS Vl Vh hη' (near SA)
  have vB : O.le K.zero (valG K (rh K w n) (fun j => G (n + j)) LB) :=
    cert K O h10 _ dom _ V S η LB _ _ _ _ _ _ _ _ cB0 cB1 hd hS Vl Vh hη' (near SB)
  have y0 : O.le K.zero (K.add (K.mul (cN K 2) w) (K.mul w w)) :=
    HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) hw.1) (O.mul_nonneg _ _ hw.1 hw.1)
  have lo := bin_lo K O h1 _ y0 n
  have up := bin_up K O h1 _ y0 n h3
  have qq : K.add K.one (K.add (K.mul (cN K 2) w) (K.mul w w)) = K.mul (K.add K.one w) (K.add K.one w) := by
    show K.add K.one (K.add (K.mul (K.add K.one (K.add K.one K.zero)) w) (K.mul w w)) = _
    lib_ring
  rw [qq] at lo up
  have sA : ep K (rh K w n) SA = ev2 K (cN K n) (K.add (K.mul (cN K 2) w) (K.mul w w)) (SAy (.var 0) (.var 1)) := rfl
  have sB : ep K (rh K w n) SB = ev2 K (cN K n) (K.add (K.mul (cN K 2) w) (K.mul w w)) (SBy (.var 0) (.var 1)) := rfl
  rw [← sA] at lo
  rw [← sB] at up
  have q1 : ep K (rh K w n) qp = K.add K.one w := by
    show K.add (K.add K.one K.zero) w = _
    lib_ring
  have eA : valG K (rh K w n) (fun j => G (n + j)) LA = _ := val_mk K (rh K w n) (fun j => G (n + j)) SA
  have eB : valG K (rh K w n) (fun j => G (n + j)) LB = _ := val_mk K (rh K w n) (fun j => G (n + j)) SB
  rw [xx_eq, q1] at eA eB
  rw [eA] at vA
  rw [eB] at vB
  have q8 := VSosP.pw_nn K O (K.add K.one w) h1 qp0.1 8
  have id := main_id K Q w hz G n
  have pT : YMChain.Pos K O (LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (n + 4)) := B2Box.pos_pw K O h1 h10 _ (B2Box.pos_mul K O _ _ qp0 qp0) _
  have p24 : YMChain.Pos K O (c24 K) := by unfold c24; rw [castN_eq]; exact B2Box.pos_succ K O h1 h10 23
  have pq4 := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ qp0 qp0) (B2Box.pos_mul K O _ _ qp0 qp0)
  apply B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ p24 (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ qp0 8) pq4) pT))
  have e : ∀ c x y : R, K.mul (K.mul c x) y = K.mul c (K.mul x y) := fun c x y => by lib_ring
  rw [e, id]
  generalize DD K Q G w n = dd
  generalize AA K _ _ _ _ _ _ _ _ _ _ = a at vA vB ⊢
  generalize CC K _ _ _ _ _ _ _ _ _ _ _ _ _ = c at vA vB ⊢
  generalize LibRing.pw K (K.add K.one w) 8 = Q8 at vA vB q8 ⊢
  generalize LibRing.pw K (K.mul (K.add K.one w) (K.add K.one w)) (n + 4) = T at lo up ⊢
  generalize c24 K = f at vA vB lo up ⊢
  generalize ep K (rh K w n) SA = sa at vA lo
  generalize ep K (rh K w n) SB = sb at vB up
  cases O.le_total K.zero a with
  | inl ha =>
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ vA (O.mul_nonneg _ _ (O.mul_nonneg _ _ q8 (VHPart.le_sub K O _ _ lo)) ha)) (R2aAbs.leq K O _ _ ?_)
    lib_ring
  | inr ha =>
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ vB (O.mul_nonneg _ _ (O.mul_nonneg _ _ q8 (VHPart.le_sub K O _ _ up)) (VOneCut.nn_of_np K O _ ha))) (R2aAbs.leq K O _ _ ?_)
    lib_ring

end VLrConc

#print axioms VLrConc.jj_eq
#print axioms VLrConc.bin_lo
#print axioms VLrConc.bin_up
#print axioms VLrConc.val_mk
#print axioms VLrConc.main_id
#print axioms VLrConc.conc

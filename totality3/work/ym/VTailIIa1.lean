/-
  ym/VTailIIa1 — T45, W-pos, pair route, step e10, region IIa (5·w ≤ 2, no Boole): the alternating tail after the
  first eight terms is bounded by geometric moments.  With G_e = P₃(e)·w^e·q^{e²} (R2aDiff.gq of VPairRem.P3) and
  |p_d| ≤ c_d:
    gq_abs1    |G_e| ≤ (c₀ + c₁e + c₂e²)·w^e
    sum_eq     Σ_{k<n} (c₀ + c₁(8+k) + c₂(8+k)²)·w^{8+k} = w⁸·(α₀S₀ + α₁S₁ + α₂S₂),   S_j = Σ_{k<n} w^k k^j
    S_le       3^{j+1}·S_j ≤ 5^{j+1}·j!   (MomentI.moment, 1 − w ≥ 3/5)
    tail_abs   27·|Σ_{k<n} (−1)^k G_{8+k}| ≤ w⁸·(45c₀ + 435c₁ + 4330c₂)
  Lean 4 core only, no axioms.
-/
import ym.VFarHead
import ym.AltAbs
import ym.MomentI
import ym.RingZ

namespace VTailIIa1

open YMChain LinkIntegral SU2Char QBinom VRemP

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **one term**: |P₃(e)·w^e·q^{e²}| ≤ (c₀ + c₁e + c₂e²)·w^e -/
theorem gq_abs1 (h1 : O.le K.zero K.one) (p0 p1 p2 c0 c1 c2 w q : R) (w0 : O.le K.zero w)
    (q0 : O.le K.zero q) (q1 : O.le q K.one) (n0 : O.le K.zero c0) (n1 : O.le K.zero c1) (n2 : O.le K.zero c2)
    (h0 : Ab K O c0 p0) (h1' : Ab K O c1 p1) (h2 : Ab K O c2 p2) (e : Nat) :
    Ab K O (K.mul (K.add c0 (K.add (K.mul c1 (cN K e)) (K.mul c2 (K.mul (cN K e) (cN K e))))) (pwR K w e))
      (R2aDiff.gq K (VPairRem.P3 K p0 p1 p2) w q e) := by
  have e0 := B2Box.cN_nn K O h1 e
  have P : Ab K O (K.add c0 (K.add (K.mul c1 (cN K e)) (K.mul c2 (K.mul (cN K e) (cN K e)))))
      (VPairRem.P3 K p0 p1 p2 e) := by
    unfold VPairRem.P3
    have t := VFarHead.ab_add K O _ _ _ _ h0 (VFarHead.ab_add K O _ _ _ _ (VFarHead.ab_mul K O _ _ _ _ h1' n1 e0 (O.le_refl _))
      (VFarHead.ab_mul K O _ _ _ _ h2 n2 (O.mul_nonneg _ _ e0 e0) (O.le_refl _)))
    have a1 : K.mul p0 K.one = p0 := by lib_ring
    rw [a1, K.one_mul]
    exact t
  have b0 := O.mul_nonneg _ _ (AreaLower.pw_nn K O w w0 h1 e) (AreaLower.pw_nn K O q q0 h1 (e * e))
  have b1 : O.le (K.mul (pwR K w e) (pwR K q (e * e))) (pwR K w e) := by
    have t := PolyMono.mul_le_left K O (pwR K w e) _ _ (AreaLower.pw_nn K O w w0 h1 e)
      (HeatClass.pw_le_one K O q q0 q1 (e * e))
    have e' : K.mul (pwR K w e) K.one = pwR K w e := by
      generalize pwR K w e = p
      lib_ring
    rw [e'] at t
    exact t
  unfold R2aDiff.gq
  exact VFarHead.ab_mul K O _ _ _ _ P (HeatGoodL.add_nn K O _ _ n0 (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ n1 e0)
    (O.mul_nonneg _ _ n2 (O.mul_nonneg _ _ e0 e0)))) b0 b1

/-! ## sums -/

theorem sum_congr (f g : Nat → R) (h : ∀ k, f k = g k) : ∀ n, sumN K f n = sumN K g n
  | 0 => rfl
  | n + 1 => by
    show K.add (sumN K f n) (f n) = K.add (sumN K g n) (g n)
    rw [sum_congr f g h n, h n]

theorem sum_nn (f : Nat → R) (h : ∀ k, O.le K.zero (f k)) : ∀ n, O.le K.zero (sumN K f n)
  | 0 => O.le_refl _
  | n + 1 => by
    show O.le K.zero (K.add (sumN K f n) (f n))
    exact HeatGoodL.add_nn K O _ _ (sum_nn f h n) (h n)

/-- the moment terms w^k·k^j -/
def g (w : R) (j k : Nat) : R := K.mul (pwR K w k) (pwR K (cN K k) j)

/-- the tail majorant (c₀ + c₁(8+k) + c₂(8+k)²)·w^{8+k} -/
def tm (c0 c1 c2 w : R) (k : Nat) : R :=
  K.mul (K.add c0 (K.add (K.mul c1 (cN K (8 + k))) (K.mul c2 (K.mul (cN K (8 + k)) (cN K (8 + k)))))) (pwR K w (8 + k))

set_option maxHeartbeats 0 in
theorem term_eq (c0 c1 c2 w : R) (k : Nat) :
    tm K c0 c1 c2 w k = K.mul (pwR K w 8)
      (K.add (K.add (K.mul (K.add (K.add c0 (K.mul (cN K 8) c1)) (K.mul (cN K 64) c2)) (g K w 0 k))
        (K.mul (K.add c1 (K.mul (cN K 16) c2)) (g K w 1 k))) (K.mul c2 (g K w 2 k))) := by
  unfold tm g
  rw [SU2Char.cN_add K 8 k, GKS.pwR_add K w 8 k]
  have p0' : pwR K (cN K k) 0 = K.one := rfl
  have p1' : pwR K (cN K k) 1 = K.mul K.one (cN K k) := rfl
  have p2' : pwR K (cN K k) 2 = K.mul (K.mul K.one (cN K k)) (cN K k) := rfl
  rw [p0', p1', p2']
  generalize cN K k = t
  generalize pwR K w k = u
  generalize pwR K w 8 = v
  unfold SU2Char.cN
  ring_z

/-- **the majorant sum through three moments** -/
theorem sum_eq (c0 c1 c2 w : R) (n : Nat) :
    sumN K (tm K c0 c1 c2 w) n = K.mul (pwR K w 8)
      (K.add (K.add (K.mul (K.add (K.add c0 (K.mul (cN K 8) c1)) (K.mul (cN K 64) c2)) (sumN K (g K w 0) n))
        (K.mul (K.add c1 (K.mul (cN K 16) c2)) (sumN K (g K w 1) n))) (K.mul c2 (sumN K (g K w 2) n))) := by
  have t := sum_congr K _ _ (term_eq K c0 c1 c2 w) n
  have m1 := QBinom.sumN_mul K (pwR K w 8) (fun k =>
    K.add (K.add (K.mul (K.add (K.add c0 (K.mul (cN K 8) c1)) (K.mul (cN K 64) c2)) (g K w 0 k))
        (K.mul (K.add c1 (K.mul (cN K 16) c2)) (g K w 1 k))) (K.mul c2 (g K w 2 k))) n
  have a1 := QBinom.sumN_add K (fun k =>
    K.add (K.mul (K.add (K.add c0 (K.mul (cN K 8) c1)) (K.mul (cN K 64) c2)) (g K w 0 k))
        (K.mul (K.add c1 (K.mul (cN K 16) c2)) (g K w 1 k))) (fun k => K.mul c2 (g K w 2 k)) n
  have a2 := QBinom.sumN_add K (fun k => K.mul (K.add (K.add c0 (K.mul (cN K 8) c1)) (K.mul (cN K 64) c2)) (g K w 0 k))
    (fun k => K.mul (K.add c1 (K.mul (cN K 16) c2)) (g K w 1 k)) n
  have s0 := QBinom.sumN_mul K (K.add (K.add c0 (K.mul (cN K 8) c1)) (K.mul (cN K 64) c2)) (g K w 0) n
  have s1 := QBinom.sumN_mul K (K.add c1 (K.mul (cN K 16) c2)) (g K w 1) n
  have s2 := QBinom.sumN_mul K c2 (g K w 2) n
  rw [t, m1, a1, a2, s0, s1, s2]

/-- **one moment**: 3^{j+1}·S_j ≤ 5^{j+1}·j! when 5·w ≤ 2 -/
theorem S_le (h1 : O.le K.zero K.one) (w : R) (w0 : O.le K.zero w) (w1 : O.le w K.one)
    (w5 : O.le (K.mul (cN K 5) w) (cN K 2)) (j n : Nat) :
    O.le (K.mul (pwR K (cN K 3) (j + 1)) (sumN K (g K w j) n))
      (K.mul (pwR K (cN K 5) (j + 1)) (cN K (MomentI.fct j))) := by
  have y0 : O.le (cN K 3) (K.mul (cN K 5) (K.add K.one (K.neg w))) := by
    apply VThetaLo.le_of_sub_nn K O
    have d := VHPart.le_sub K O _ _ w5
    have e : K.add (K.mul (cN K 5) (K.add K.one (K.neg w))) (K.neg (cN K 3))
        = K.add (cN K 2) (K.neg (K.mul (cN K 5) w)) := by
      unfold SU2Char.cN
      ring_z
    rw [e]
    exact d
  have p := VFarHead.pwR_le K O h1 (cN K 3) _ (B2Box.cN_nn K O h1 3) y0 (j + 1)
  have Snn : O.le K.zero (sumN K (g K w j) n) :=
    sum_nn K O _ (fun k => O.mul_nonneg _ _ (AreaLower.pw_nn K O w w0 h1 k)
      (AreaLower.pw_nn K O _ (B2Box.cN_nn K O h1 k) h1 j)) n
  have t1 := O.mul_le_mul_right _ _ _ p Snn
  have m := MomentI.moment K O h1 w w0 w1 j n
  have t2 := PolyMono.mul_le_left K O (pwR K (cN K 5) (j + 1)) _ _
    (AreaLower.pw_nn K O _ (B2Box.cN_nn K O h1 5) h1 (j + 1)) m
  have e : K.mul (pwR K (K.mul (cN K 5) (K.add K.one (K.neg w))) (j + 1)) (sumN K (g K w j) n)
      = K.mul (pwR K (cN K 5) (j + 1))
          (K.mul (pwR K (K.add K.one (K.neg w)) (j + 1)) (sumN K (fun i => K.mul (pwR K w i) (pwR K (cN K i) j)) n)) := by
    rw [GKS2.pwR_mul K (cN K 5) (K.add K.one (K.neg w)) (j + 1)]
    have r : sumN K (g K w j) n = sumN K (fun i => K.mul (pwR K w i) (pwR K (cN K i) j)) n := rfl
    rw [r]
    generalize pwR K (cN K 5) (j + 1) = a
    generalize pwR K (K.add K.one (K.neg w)) (j + 1) = b
    generalize sumN K (fun i => K.mul (pwR K w i) (pwR K (cN K i) j)) n = s
    lib_ring
  rw [e] at t1
  exact O.le_trans _ _ _ t1 t2

/-- **the constants**: 27·(α₀S₀ + α₁S₁ + α₂S₂) ≤ 45c₀ + 435c₁ + 4330c₂ -/
theorem bnd27 (h1 : O.le K.zero K.one) (c0 c1 c2 s0 s1 s2 : R)
    (n0 : O.le K.zero c0) (n1 : O.le K.zero c1) (n2 : O.le K.zero c2)
    (B0 : O.le (K.mul (cN K 3) s0) (cN K 5)) (B1 : O.le (K.mul (cN K 9) s1) (cN K 25))
    (B2 : O.le (K.mul (cN K 27) s2) (cN K 250)) :
    O.le (K.mul (cN K 27) (K.add (K.add (K.mul (K.add (K.add c0 (K.mul (cN K 8) c1)) (K.mul (cN K 64) c2)) s0)
        (K.mul (K.add c1 (K.mul (cN K 16) c2)) s1)) (K.mul c2 s2)))
      (K.add (K.add (K.mul (cN K 45) c0) (K.mul (cN K 435) c1)) (K.mul (cN K 4330) c2)) := by
  have a0 : O.le K.zero (K.add (K.add c0 (K.mul (cN K 8) c1)) (K.mul (cN K 64) c2)) :=
    HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ n0 (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 8) n1))
      (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 64) n2)
  have a1 : O.le K.zero (K.add c1 (K.mul (cN K 16) c2)) :=
    HeatGoodL.add_nn K O _ _ n1 (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 16) n2)
  have T0 := PolyMono.mul_le_left K O (K.mul (cN K 9) (K.add (K.add c0 (K.mul (cN K 8) c1)) (K.mul (cN K 64) c2))) _ _
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 9) a0) B0
  have T1 := PolyMono.mul_le_left K O (K.mul (cN K 3) (K.add c1 (K.mul (cN K 16) c2))) _ _
    (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 3) a1) B1
  have T2 := PolyMono.mul_le_left K O c2 _ _ n2 B2
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ T0 T1) T2
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · unfold SU2Char.cN
    ring_z
  · unfold SU2Char.cN
    ring_z

/-- **the region IIa tail**: 27·|Σ_{k<n} (−1)^k G_{8+k}| ≤ w⁸·(45c₀ + 435c₁ + 4330c₂) -/
theorem tail_abs (h1 : O.le K.zero K.one) (p0 p1 p2 c0 c1 c2 w q : R) (w0 : O.le K.zero w) (w1 : O.le w K.one)
    (w5 : O.le (K.mul (cN K 5) w) (cN K 2))
    (q0 : O.le K.zero q) (q1 : O.le q K.one) (n0 : O.le K.zero c0) (n1 : O.le K.zero c1) (n2 : O.le K.zero c2)
    (h0 : Ab K O c0 p0) (h1' : Ab K O c1 p1) (h2 : Ab K O c2 p2) (n : Nat) :
    Ab K O (K.mul (pwR K w 8) (K.add (K.add (K.mul (cN K 45) c0) (K.mul (cN K 435) c1)) (K.mul (cN K 4330) c2)))
      (K.mul (cN K 27) (BooleAlt.alt K (fun k => R2aDiff.gq K (VPairRem.P3 K p0 p1 p2) w q (8 + k)) n)) := by
  have hk : ∀ k, Ab K O (tm K c0 c1 c2 w k) (R2aDiff.gq K (VPairRem.P3 K p0 p1 p2) w q (8 + k)) :=
    fun k => gq_abs1 K O h1 p0 p1 p2 c0 c1 c2 w q w0 q0 q1 n0 n1 n2 h0 h1' h2 (8 + k)
  have A := AltAbs.alt_abs K O (fun k => R2aDiff.gq K (VPairRem.P3 K p0 p1 p2) w q (8 + k)) (tm K c0 c1 c2 w)
    (fun k => (hk k).1) (fun k => (hk k).2) n
  have A27 := VFarHead.ab_cN K O h1 27 _ _ (show Ab K O (sumN K (tm K c0 c1 c2 w) n) _ from A)
  apply VFarHead.ab_mono K O _ _ _ A27
  rw [sum_eq K c0 c1 c2 w n]
  have B0 := S_le K O h1 w w0 w1 w5 0 n
  have B1 := S_le K O h1 w w0 w1 w5 1 n
  have B2 := S_le K O h1 w w0 w1 w5 2 n
  have f0 : MomentI.fct 0 = 1 := rfl
  have f1 : MomentI.fct 1 = 1 := rfl
  have f2 : MomentI.fct 2 = 2 := rfl
  rw [f0] at B0
  rw [f1] at B1
  rw [f2] at B2
  have q3a : pwR K (cN K 3) (0 + 1) = cN K 3 := by
    show K.mul K.one (cN K 3) = cN K 3
    rw [K.one_mul]
  have q5a : K.mul (pwR K (cN K 5) (0 + 1)) (cN K 1) = cN K 5 := by
    show K.mul (K.mul K.one (cN K 5)) (cN K 1) = cN K 5
    unfold SU2Char.cN
    ring_z
  have q3b : pwR K (cN K 3) (1 + 1) = cN K 9 := by
    show K.mul (K.mul K.one (cN K 3)) (cN K 3) = cN K 9
    unfold SU2Char.cN
    ring_z
  have q5b : K.mul (pwR K (cN K 5) (1 + 1)) (cN K 1) = cN K 25 := by
    show K.mul (K.mul (K.mul K.one (cN K 5)) (cN K 5)) (cN K 1) = cN K 25
    unfold SU2Char.cN
    ring_z
  have q3c : pwR K (cN K 3) (2 + 1) = cN K 27 := by
    show K.mul (K.mul (K.mul K.one (cN K 3)) (cN K 3)) (cN K 3) = cN K 27
    unfold SU2Char.cN
    ring_z
  have q5c : K.mul (pwR K (cN K 5) (2 + 1)) (cN K 2) = cN K 250 := by
    show K.mul (K.mul (K.mul (K.mul K.one (cN K 5)) (cN K 5)) (cN K 5)) (cN K 2) = cN K 250
    unfold SU2Char.cN
    ring_z
  rw [q3a, q5a] at B0
  rw [q3b, q5b] at B1
  rw [q3c, q5c] at B2
  have C := bnd27 K O h1 c0 c1 c2 _ _ _ n0 n1 n2 B0 B1 B2
  have W := PolyMono.mul_le_left K O (pwR K w 8) _ _ (AreaLower.pw_nn K O w w0 h1 8) C
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) W
  generalize pwR K w 8 = v
  generalize sumN K (g K w 0) n = s0
  generalize sumN K (g K w 1) n = s1
  generalize sumN K (g K w 2) n = s2
  generalize cN K 27 = c
  lib_ring

end VTailIIa1

#print axioms VTailIIa1.gq_abs1
#print axioms VTailIIa1.sum_congr
#print axioms VTailIIa1.sum_nn
#print axioms VTailIIa1.term_eq
#print axioms VTailIIa1.sum_eq
#print axioms VTailIIa1.S_le
#print axioms VTailIIa1.bnd27
#print axioms VTailIIa1.tail_abs

/-
  ym/TwUnit — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 65): one mode in the units of the sum over the
  modes.
  x = k + y is the mode with its phases, a = ε c x the chords, e = ε² c' d their change, with 1 − κ ≤ c_i, c'_i ≤ 1; T = |x|, S = |c x|, W_0 = 1/T⁵,
  U = Λ V the inverse length of a, V S = 1, Λ ε = 1.
    sym      the balance nt is symmetric in the mode and the change of the background
    both     W nt(c' d, c x) ≥ W_0 (nt(d, x) − κ C T² |d|²), C explicit
    unit     **U⁵ nt(e, a) = ε V⁵ nt(c' d, c x)**
    mode     **w ≤ −U⁵ nt(e, a) + error gives w ≤ −ε (W_0 nt(d, x) − b3)** with b3 the bound of a shell of ym/TwThird, ν = ε² and ω = ε, when
             κ ≤ κ_0 ε² T² and 1/T ≤ c r_j, and the error is that of ym/TwShel.fin
  So the exponent of a mode at one step is in the form which ym/TwThird.run3 sums over the modes.  That the chords 2 sin satisfy the hypothesis on κ is
  not proved here.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwShel

namespace TwUnit

open YMChain QBinom UVRec GaussLoss
open TwAng (ip sq3 nt)
open TwGroup (pw mul2)
open TwWgt (tn)
open TwPert (Nr)
open TwShel (p4)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the fifth power as in ym/TwFull -/
def p5 (V : R) : R := K.mul V (K.mul (K.mul V V) (K.mul V V))

theorem sym (e1 e2 e3 α β x y z : R) : nt K e1 e2 e3 α β x y z = nt K x y z α β e1 e2 e3 := by
  unfold nt ip sq3
  lib_ring

/-- the constant of the two replacements -/
def Cp (α β : R) : R := K.add (K.add (K.add (K.mul (tw K) α) (K.mul (K.add K.one (tw K)) (K.add α β))) (K.mul (K.mul (tn K 5) (tw K)) (K.add α β)))
  (K.add (K.mul (tw K) α) (K.mul (K.add K.one (tw K)) (K.add α β)))

theorem Cp0 (h1 : O.le K.zero K.one) (α β : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β) : O.le K.zero (Cp K α β) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have s := nn_add K O _ _ a0 b0
  have p := nn_add K O _ _ (O.mul_nonneg _ _ t0 a0) (O.mul_nonneg _ _ (nn_add K O _ _ h1 t0) s)
  exact nn_add K O _ _ (nn_add K O _ _ p (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwWgt.tn0 K O h1 5) t0) s)) p

/-- **chords in both arguments** -/
theorem both (h1 : O.le K.zero K.one) (κ lam : R) (k0 : O.le K.zero κ) (k1 : O.le (K.mul (tw K) κ) K.one) (hl : K.mul κ lam = K.one) (l0 : O.le K.zero lam)
    (x y z c1 c2 c3 d1 d2 d3 b1 b2 b3 : R) (n1 : Nr K O κ c1) (n2 : Nr K O κ c2) (n3 : Nr K O κ c3) (m1 : Nr K O κ b1) (m2 : Nr K O κ b2) (m3 : Nr K O κ b3)
    (α β : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β) (S T W W0 : R) (S0 : O.le K.zero S) (T0 : O.le K.zero T) (hT : K.mul T T = sq3 K x y z)
    (hS : K.mul S S = sq3 K (K.mul c1 x) (K.mul c2 y) (K.mul c3 z)) (w0 : O.le K.zero W) (w00 : O.le K.zero W0) (hW : K.mul W (pw K S 5) = K.one) (hW0 : K.mul W0 (pw K T 5) = K.one) :
    O.le (K.mul W0 (K.add (nt K d1 d2 d3 α β x y z) (K.neg (K.mul (K.mul κ (Cp K α β)) (K.mul (sq3 K x y z) (sq3 K d1 d2 d3))))))
      (K.mul W (nt K (K.mul b1 d1) (K.mul b2 d2) (K.mul b3 d3) α β (K.mul c1 x) (K.mul c2 y) (K.mul c3 z))) := by
  have t0 : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
  have s := nn_add K O _ _ a0 b0
  have p := TwPert.pert K O h1 κ k0 k1 x y z c1 c2 c3 n1 n2 n3 (K.mul b1 d1) (K.mul b2 d2) (K.mul b3 d3) lam hl l0 α β a0 b0 S T W W0 S0 T0 hT hS w0 w00 hW hW0
  have q := TwPert.ntp K O h1 κ k0 k1 d1 d2 d3 b1 b2 b3 m1 m2 m3 x y z lam hl l0 α β a0 b0
  rw [sym K x y z α β d1 d2 d3, sym K x y z α β (K.mul b1 d1) (K.mul b2 d2) (K.mul b3 d3)] at q
  have u := (TwPert.nrm K O h1 κ k0 k1 d1 d2 d3 b1 b2 b3 m1 m2 m3).2
  have M0 : O.le K.zero (sq3 K x y z) := nn_add K O _ _ (TwistGap.sq0 K O x) (nn_add K O _ _ (TwistGap.sq0 K O y) (TwistGap.sq0 K O z))
  have P0 : O.le K.zero (K.add (K.add (K.mul (tw K) α) (K.mul (K.add K.one (tw K)) (K.add α β))) (K.mul (K.mul (tn K 5) (tw K)) (K.add α β))) :=
    nn_add K O _ _ (nn_add K O _ _ (O.mul_nonneg _ _ t0 a0) (O.mul_nonneg _ _ (nn_add K O _ _ h1 t0) s)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (TwWgt.tn0 K O h1 5) t0) s)
  have v := O.mul_nonneg _ _ (O.mul_nonneg _ _ k0 P0) (O.mul_nonneg _ _ M0 (to_sub K O _ _ u))
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (O.mul_nonneg _ _ w00 (nn_add K O _ _ (to_sub K O _ _ q) v)) ?_) p
  unfold Cp
  generalize K.add (K.add (K.mul (tw K) α) (K.mul (K.add K.one (tw K)) (K.add α β))) (K.mul (K.mul (tn K 5) (tw K)) (K.add α β)) = c
  generalize K.add (K.mul (tw K) α) (K.mul (K.add K.one (tw K)) (K.add α β)) = c'
  generalize nt K (K.mul b1 d1) (K.mul b2 d2) (K.mul b3 d3) α β x y z = v1
  generalize nt K d1 d2 d3 α β x y z = v2
  generalize sq3 K (K.mul b1 d1) (K.mul b2 d2) (K.mul b3 d3) = D'
  generalize sq3 K d1 d2 d3 = D
  generalize sq3 K x y z = m
  lib_ring

/-- **the units** -/
theorem unit (Λ ε V d1 d2 d3 x y z α β : R) (hl : K.mul Λ ε = K.one) :
    K.mul (p5 K (K.mul Λ V)) (nt K (K.mul (K.mul ε ε) d1) (K.mul (K.mul ε ε) d2) (K.mul (K.mul ε ε) d3) α β (K.mul ε x) (K.mul ε y) (K.mul ε z)) =
      K.mul ε (K.mul (p5 K V) (nt K d1 d2 d3 α β x y z)) := by
  have e : K.mul (p5 K (K.mul Λ V)) (nt K (K.mul (K.mul ε ε) d1) (K.mul (K.mul ε ε) d2) (K.mul (K.mul ε ε) d3) α β (K.mul ε x) (K.mul ε y) (K.mul ε z)) =
      K.mul (p5 K (K.mul Λ ε)) (K.mul ε (K.mul (p5 K V) (nt K d1 d2 d3 α β x y z))) := by
    have f : nt K (K.mul (K.mul ε ε) d1) (K.mul (K.mul ε ε) d2) (K.mul (K.mul ε ε) d3) α β (K.mul ε x) (K.mul ε y) (K.mul ε z) =
        K.mul (K.mul (K.mul ε ε) (K.mul (K.mul ε ε) (K.mul ε ε))) (nt K d1 d2 d3 α β x y z) := by
      unfold nt ip sq3
      lib_ring
    rw [f]
    generalize nt K d1 d2 d3 α β x y z = v
    unfold p5
    lib_ring
  rw [e, hl]
  generalize K.mul ε (K.mul (p5 K V) (nt K d1 d2 d3 α β x y z)) = v
  unfold p5
  lib_ring

theorem inv5 (V S : R) (h : K.mul V S = K.one) : K.mul (p5 K V) (pw K S 5) = K.one := by
  have e : K.mul (p5 K V) (pw K S 5) = p5 K (K.mul V S) := by
    show K.mul (p5 K V) (K.mul (K.mul (K.mul (K.mul (K.mul K.one S) S) S) S) S) = _
    unfold p5
    lib_ring
  rw [e, h]
  unfold p5
  lib_ring

/-- **one mode in the form of the sum over the modes** -/
theorem mode (h1 : O.le K.zero K.one) (κ lam κ0 c ε Λ D A1 A2 : R) (k0 : O.le K.zero κ) (k1 : O.le (K.mul (tw K) κ) K.one) (hl : K.mul κ lam = K.one) (l0 : O.le K.zero lam)
    (hΛ : K.mul Λ ε = K.one) (e0 : O.le K.zero ε) (κ00 : O.le K.zero κ0) (A10 : O.le K.zero A1) (A20 : O.le K.zero A2) (x y z c1 c2 c3 d1 d2 d3 b1 b2 b3 : R)
    (n1 : Nr K O κ c1) (n2 : Nr K O κ c2) (n3 : Nr K O κ c3) (m1 : Nr K O κ b1) (m2 : Nr K O κ b2) (m3 : Nr K O κ b3) (α β : R) (a0 : O.le K.zero α) (b0 : O.le K.zero β)
    (S T V W0 : R) (S0 : O.le K.zero S) (T0 : O.le K.zero T) (V0 : O.le K.zero V) (hT : K.mul T T = sq3 K x y z) (hS : K.mul S S = sq3 K (K.mul c1 x) (K.mul c2 y) (K.mul c3 z))
    (hV : K.mul V S = K.one) (w00 : O.le K.zero W0) (hW0 : K.mul W0 (pw K T 5) = K.one) (hD : D = sq3 K d1 d2 d3) (r : Nat → R) (j : Nat) (r0 : O.le K.zero (r j)) (c0 : O.le K.zero c)
    (hκ : O.le κ (K.mul κ0 (K.mul (K.mul ε ε) (K.mul T T)))) (hr : O.le (K.mul W0 (pw K T 4)) (K.mul c (r j))) (w Er : R)
    (hE : O.le Er (K.mul (K.mul ε D) (K.add (K.mul A1 (K.mul ε (K.mul (r j) (r j)))) (K.mul A2 (p4 K (r j))))))
    (hw : O.le w (K.add (K.neg (K.mul (p5 K (K.mul Λ V)) (nt K (K.mul (K.mul ε ε) (K.mul b1 d1)) (K.mul (K.mul ε ε) (K.mul b2 d2)) (K.mul (K.mul ε ε) (K.mul b3 d3)) α β
      (K.mul ε (K.mul c1 x)) (K.mul ε (K.mul c2 y)) (K.mul ε (K.mul c3 z))))) Er)) :
    O.le w (K.neg (K.mul ε (K.add (K.mul W0 (nt K d1 d2 d3 α β x y z))
      (K.neg (TwThird.b3 K r (K.mul D (K.add (K.mul (K.mul κ0 (Cp K α β)) c) (K.add A1 A2))) (K.mul ε ε) ε j))))) := by
  rw [unit K Λ ε V _ _ _ _ _ _ α β hΛ] at hw
  have v5 : O.le K.zero (p5 K V) := O.mul_nonneg _ _ V0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ V0 V0) (O.mul_nonneg _ _ V0 V0))
  have b := both K O h1 κ lam k0 k1 hl l0 x y z c1 c2 c3 d1 d2 d3 b1 b2 b3 n1 n2 n3 m1 m2 m3 α β a0 b0 S T (p5 K V) W0 S0 T0 hT hS v5 w00 (inv5 K V S hV) hW0
  have D0 : O.le K.zero D := by
    rw [hD]
    exact nn_add K O _ _ (TwistGap.sq0 K O d1) (nn_add K O _ _ (TwistGap.sq0 K O d2) (TwistGap.sq0 K O d3))
  have C0 := Cp0 K O h1 α β a0 b0
  have M0 := O.mul_nonneg _ _ T0 T0
  have r2 := O.mul_nonneg _ _ r0 r0
  have CD := O.mul_nonneg _ _ C0 D0
  have g1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ w00 M0) CD) (to_sub K O _ _ hκ)
  have g2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ κ00 (O.mul_nonneg _ _ e0 e0)) CD) (to_sub K O _ _ hr)
  have kc := O.mul_nonneg _ _ (O.mul_nonneg _ _ κ00 C0) c0
  have g3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ D0 kc) (nn_add K O _ _ (O.mul_nonneg _ _ e0 r2) (O.mul_nonneg _ _ r2 r2))
  have g4 := O.mul_nonneg _ _ D0 (nn_add K O _ _ (O.mul_nonneg _ _ A10 (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ e0 e0) r0) (O.mul_nonneg _ _ r2 r2)))
    (O.mul_nonneg _ _ A20 (nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ e0 e0) r0) (O.mul_nonneg _ _ e0 r2))))
  have b' := to_sub K O _ _ b
  rw [← hT, ← hD] at b'
  have big := O.mul_nonneg _ _ e0 (nn_add K O _ _ b' (nn_add K O _ _ (nn_add K O _ _ g1 g2) (nn_add K O _ _ g3 g4)))
  refine of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hw) (nn_add K O _ _ (to_sub K O _ _ hE) big)) ?_
  have p : pw K T 4 = K.mul (K.mul T T) (K.mul T T) := by
    show K.mul (K.mul (K.mul (K.mul K.one T) T) T) T = _
    lib_ring
  rw [p]
  unfold TwThird.b3 p4
  generalize nt K (K.mul b1 d1) (K.mul b2 d2) (K.mul b3 d3) α β (K.mul c1 x) (K.mul c2 y) (K.mul c3 z) = v1
  generalize nt K d1 d2 d3 α β x y z = v2
  generalize Cp K α β = C
  generalize p5 K V = P
  generalize r j = u
  lib_ring

end TwUnit
#print axioms TwUnit.sym
#print axioms TwUnit.Cp0
#print axioms TwUnit.both
#print axioms TwUnit.unit
#print axioms TwUnit.inv5
#print axioms TwUnit.mode

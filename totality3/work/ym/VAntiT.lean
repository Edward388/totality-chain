/-
  ym/VAntiT — T45, G56e-4b5f (a): one antidiagonal T = e + f of the u gap in the A_L(M) form (σ-regrouping).
  With P(e,f) = g(j+2e+1)g(j+2f+1) − g(j+2e)g(j+2f+2) and M = j + 1 + T,
      anti_T P = 4·y^{2M²}·Σ_{k ≤ T} [φ_M(|2k − T|) − φ_M(|2k − T − 1|)]            (anti_pair)
  the sum being VXL.AL at L = T (φ_M(d) = (M² − d²) y^{2d²}).  Lean 4 core only, no axioms.
-/
import ym.VPairD
import ym.HeatPair
import ym.ThetaDup2

namespace VAntiT

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R)

/-- congruence on the antidiagonal -/
theorem anti_on : ∀ T (f g : Nat → Nat → R), (∀ j k, j + k = T → f j k = g j k) → anti K f T = anti K g T
  | 0, f, g, h => h 0 0 rfl
  | T + 1, f, g, h => by
    show K.add (f 0 (T + 1)) (anti K (fun j k => f (j + 1) k) T) = K.add (g 0 (T + 1)) (anti K (fun j k => g (j + 1) k) T)
    rw [h 0 (T + 1) (by lib_nat), anti_on T _ _ (fun j k hjk => h (j + 1) k (by rw [← hjk]; lib_nat))]

/-- an antidiagonal sum whose entries depend on (j, j + k) is a plain sum -/
theorem anti_sum : ∀ T (H : Nat → Nat → R), anti K (fun j k => H j (j + k)) T = QBinom.sumN K (fun i => H i T) (T + 1)
  | 0, H => by show H 0 (0 + 0) = K.add K.zero (H 0 0); rw [K.zero_add]
  | T + 1, H => by
    show K.add (H 0 (0 + (T + 1))) (anti K (fun j k => H (j + 1) (j + 1 + k)) T) = _
    rw [ThetaDup2.sumN_front K _ (T + 1)]
    have e1 : anti K (fun j k => H (j + 1) (j + 1 + k)) T = anti K (fun j k => (fun a b => H (a + 1) (b + 1)) j (j + k)) T :=
      anti_on K T _ _ (fun j k _ => by show H (j + 1) (j + 1 + k) = H (j + 1) (j + k + 1); rw [show j + 1 + k = j + k + 1 by lib_nat])
    rw [e1, anti_sum T (fun a b => H (a + 1) (b + 1)), show 0 + (T + 1) = T + 1 by lib_nat]

theorem dist_two : ∀ e f, CgSplit.dist e f = CgSplit.dist (2 * e) (e + f)
  | 0, f => by show CgSplit.dist 0 f = CgSplit.dist 0 (0 + f); rw [Nat.zero_add]
  | e + 1, 0 => by
    show e + 1 = CgSplit.dist (2 * (e + 1)) (e + 1 + 0)
    rw [show 2 * (e + 1) = (e + 1) + (e + 1) by lib_nat, show e + 1 + 0 = e + 1 by lib_nat, ThetaDup4.dist_right]
  | e + 1, f + 1 => by
    rw [show 2 * (e + 1) = 2 * e + 1 + 1 by lib_nat, show e + 1 + (f + 1) = e + f + 1 + 1 by lib_nat]
    show CgSplit.dist e f = CgSplit.dist (2 * e) (e + f)
    exact dist_two e f

theorem dist_two' (e f : Nat) : CgSplit.dist e (f + 1) = CgSplit.dist (2 * e) (e + f + 1) := by
  rw [dist_two e (f + 1), show e + (f + 1) = e + f + 1 by lib_nat]

def P (y : R) (j e f : Nat) : R :=
  K.add (K.mul (VFourG.g K y (j + 2 * e + 1)) (VFourG.g K y (j + 2 * f + 1)))
    (K.neg (K.mul (VFourG.g K y (j + 2 * e)) (VFourG.g K y (j + 2 * f + 2))))

theorem anti_pair (y : R) (j T : Nat) :
    anti K (fun e f => P K y j e f) T
      = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + T) * (j + 1 + T)))))
          (QBinom.sumN K (fun k => K.add (VPair.phi K y (j + 1 + T) (CgSplit.dist (2 * k) T))
            (K.neg (VPair.phi K y (j + 1 + T) (CgSplit.dist (2 * k) (T + 1))))) (T + 1)) := by
  have h1 : anti K (fun e f => P K y j e f) T
      = anti K (fun e f => K.mul ((fun s => K.mul (cN K 4) (pwR K y (2 * ((j + 1 + s) * (j + 1 + s))))) (e + f))
          ((fun a s => K.add (VPair.phi K y (j + 1 + s) (CgSplit.dist (2 * a) s))
            (K.neg (VPair.phi K y (j + 1 + s) (CgSplit.dist (2 * a) (s + 1))))) e (e + f))) T :=
    anti_ext K _ _ (fun e f => by
      show P K y j e f = K.mul (K.mul (cN K 4) (pwR K y (2 * ((j + 1 + (e + f)) * (j + 1 + (e + f))))))
        (K.add (VPair.phi K y (j + 1 + (e + f)) (CgSplit.dist (2 * e) (e + f)))
          (K.neg (VPair.phi K y (j + 1 + (e + f)) (CgSplit.dist (2 * e) (e + f + 1)))))
      rw [← dist_two', ← dist_two]
      exact VPairD.pair_dist K y j e f) T
  rw [h1, anti_diag K (fun s => K.mul (cN K 4) (pwR K y (2 * ((j + 1 + s) * (j + 1 + s))))) (fun a b => (fun a s => K.add (VPair.phi K y (j + 1 + s) (CgSplit.dist (2 * a) s))
      (K.neg (VPair.phi K y (j + 1 + s) (CgSplit.dist (2 * a) (s + 1))))) a (a + b)) T,
    anti_sum K T (fun a s => K.add (VPair.phi K y (j + 1 + s) (CgSplit.dist (2 * a) s))
      (K.neg (VPair.phi K y (j + 1 + s) (CgSplit.dist (2 * a) (s + 1)))))]

end VAntiT

#print axioms VAntiT.anti_on
#print axioms VAntiT.anti_sum
#print axioms VAntiT.dist_two
#print axioms VAntiT.dist_two'
#print axioms VAntiT.anti_pair

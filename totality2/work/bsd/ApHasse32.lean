/-
  bsd/ApHasse32.lean — T39 goal BB-1d (the trace of E32 at every odd prime, modulo p): for E32 : y^2 = x^3 - x
  (bsd/BB1Stmt) and every prime p = 2m + 3, with h = (p - 1)/2 = m + 1,
      a_p(E32) = (-1)^h H_p(-1)   in Z/p,      H_p(lambda) = sum_{i <= h} C(h, i)^2 lambda^i,      (ap_hasse : ApHasse32)
  the Hasse invariant of the Legendre family at lambda = -1. Steps: the affine count is p + sum_x ((x^3 - x)/p)
  (point_count of lib/SqrtCount through the bridge of bsd/BB1c), Euler's criterion (x/p) = x^h in Z/p
  (lib/Legendre.leg_euler), x^3 - x = x (x - 1)(x + 1), and the Hasse sum lib/LegHasse.leg_hasse_Fp.
  At the split primes p = 1 (mod 4) this fixes a_p modulo p; with the Hasse bound |a_p| < 2 sqrt p (cell P3')
  it fixes a_p.
    ApHasse32      the statement
    cnt_e32_all    cntMod E32 p = p + sum_x ((x^3 - x)/p) as integers
    ap_leg         a_p(E32) = - sum_x ((x^3 - x)/p)
    fcm_legF       x^3 - x = legF (-1) x
    ap_hasse       the statement
  Lean 4 core plus bsd/BB1c, lib/LegHasse, lib/CastZ. Proofs by hand.
-/
import bsd.BB1c
import lib.LegHasse
import lib.CastZ

namespace ApHasse32
open Open.BSDF DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt CntFold CntZN
  BB1Stmt BB1c LibBinom LibLegHasse LibCastZ

/-- a_p(E32) modulo p is (-1)^h H_p(-1) at every odd prime p = 2m + 3. -/
def ApHasse32 : Prop :=
  ∀ m : Nat, Prime1 (k m) →
    castZ (znR (k m)) (ap e32 (k m + 1))
      = (znR (k m)).mul (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (m + 1))
          (sum (toSemi (znR (k m))) (fun i => (znR (k m)).mul ((znR (k m)).mul (castN (znR (k m)) (C (m + 1) i))
            (castN (znR (k m)) (C (m + 1) i))) (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) i)) (rng (m + 1 + 1)))

/-- **The affine count of E32 at an odd prime.** -/
theorem cnt_e32_all (m : Nat) (hp : Prime1 (k m)) :
    Int.ofNat (cntMod e32 (k m + 1))
      = Int.ofNat (k m + 1) + sum ZK (fun x => leg m (CMLegSum.fcm m x)) (allZN m) := by
  rw [cnt_mod, range_eq,
    cnt2_congr _ (fun x y => decide ((znR (k m)).mul (mk (k m) y) (mk (k m) y) = fc (k m) (mk (k m) x)))
      (fun x y => pt_zn (k m) x y) (rng (k m + 1)) (rng (k m + 1)),
    cnt2_int]
  have e := point_count m hp (CMLegSum.fcm m)
  rw [show (allZN m).length = k m + 1 by
    show ((rng (k m + 1)).map (mk (k m))).length = k m + 1
    rw [len_map, len_rng]] at e
  have s1 : sum ZK (fun x => sum ZK (fun y => indK ZK (decide ((znR (k m)).mul y y = CMLegSum.fcm m x))) (allZN m))
      (allZN m) = sum ZK (fun x => sum ZK (fun y => indK ZK
        (decide ((znR (k m)).mul (mk (k m) y) (mk (k m) y) = fc (k m) (mk (k m) x)))) (rng (k m + 1)))
        (rng (k m + 1)) := by
    show sum ZK _ ((rng (k m + 1)).map (mk (k m))) = _
    rw [sum_map]
    apply sum_ext
    intro x
    show sum ZK _ ((rng (k m + 1)).map (mk (k m))) = _
    rw [sum_map]
    rfl
  rw [← s1, e]
  rfl

/-- **a_p(E32) = - sum_x ((x^3 - x)/p).** -/
theorem ap_leg (m : Nat) (hp : Prime1 (k m)) :
    ap e32 (k m + 1) = - sum ZK (fun x => leg m (CMLegSum.fcm m x)) (allZN m) := by
  show Int.ofNat (k m + 1) - Int.ofNat (cntMod e32 ((k m + 1) ^ 1)) = _
  rw [pow_one', cnt_e32_all m hp]
  generalize Int.ofNat (k m + 1) = z
  generalize sum ZK (fun x => leg m (CMLegSum.fcm m x)) (allZN m) = s
  lib_int

/-- **x^3 - x = x (x - 1)(x + 1).** -/
theorem fcm_legF (m : Nat) (x : ZN (k m)) :
    CMLegSum.fcm m x = legF (znR (k m)) ((znR (k m)).neg (znR (k m)).one) x := by
  unfold CMLegSum.fcm legF
  show (znR (k m)).add ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).mul (znR (k m)).one x) x) x) ((znR (k m)).neg x)
    = (znR (k m)).mul ((znR (k m)).mul x (sub (znR (k m)) x (znR (k m)).one))
        (sub (znR (k m)) x ((znR (k m)).neg (znR (k m)).one))
  unfold sub
  lib_ring

/-- **a_p(E32) = (-1)^h H_p(-1) in Z/p.** -/
theorem ap_hasse : ApHasse32 := fun m hp => by
  rw [ap_leg m hp, castZ_neg, castZ_sum]
  rw [sum_ext (toSemi (znR (k m))) _ _ (fun x => leg_euler m hp (CMLegSum.fcm m x))]
  rw [sum_ext (toSemi (znR (k m))) _ _ (fun x => congrArg (fun u => pw (znR (k m)) u (m + 1)) (fcm_legF m x))]
  rw [leg_hasse_Fp m hp ((znR (k m)).neg (znR (k m)).one)]
  generalize (znR (k m)).mul (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (m + 1)) _ = w
  lib_ring

end ApHasse32

#print axioms ApHasse32.ApHasse32
#print axioms ApHasse32.cnt_e32_all
#print axioms ApHasse32.ap_leg
#print axioms ApHasse32.fcm_legF
#print axioms ApHasse32.ap_hasse

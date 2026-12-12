/-
  lang/HenselRed — a simple root modulo (ℓ, h) from data over ℤ/ℓ (LGL P2d-0, T4, Tr23b-iii, second part).
  For ℓ = j + 2 and an integer polynomial P, if over ℤ/ℓ
      P̄ = h̄ q̄   and   Ā P̄ + C̄ P̄' = 1          (coefficientwise),
  then with h the lift of h̄ (values in {0, …, ℓ − 1}) the Newton sequence is a root sequence:
      ∃ r, RootSeq ℓ P h r.                                                                        (rootSeq_red)
    liftL, lift_map      the lift of a list over ℤ/ℓ and its reduction
    cong_of_red          equal reductions ⇒ congruent mod ℓ (IntRed.red_zero)
    one_red              the reduction of [1]
    rootSeq_red
  Lean 4 core plus lang/HenselInt, lang/CoefIrrRed; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.HenselInt
import lang.CoefIrrRed

namespace HenselRed

open DetChain
open LibInt (intR)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR mulR coef_add)
open NumField (ZP PEqMod mulZ addZ cf)
open HenselPoly (derivP)

/-- the lift of a list over ℤ/(m + 1): each element by its value. -/
def liftL (m : Nat) (l : List (ZMod.Zp m)) : ZP := l.map (fun x => Int.ofNat x.val)

/-- the reduction of the lift is the list. -/
theorem lift_map (m : Nat) : ∀ l : List (ZMod.Zp m), (liftL m l).map (IntRed.rho m).f = l
  | [] => rfl
  | x :: l => by
    show (IntRed.rho m).f (Int.ofNat x.val) :: (liftL m l).map (IntRed.rho m).f = x :: l
    rw [lift_map m l]
    show LibRing.castN (ZMod.ring m) x.val :: l = x :: l
    rw [IntCast.castN_mk, ZMod.mk_val]

/-- **equal reductions mod p = j + 2 ⇒ congruent.** -/
theorem cong_of_red (j : Nat) (x y : Int) (h : (IntRed.rho (j + 1)).f x = (IntRed.rho (j + 1)).f y) :
    Exists fun k : Int => x - y = Int.ofNat (j + 1 + 1) * k := by
  apply IntRed.red_zero (j + 1) (x - y)
  show (IntRed.rho (j + 1)).f (intR.add x (intR.neg y)) = _
  rw [(IntRed.rho (j + 1)).add, (IntRed.rho (j + 1)).neg, h]
  lib_ring

/-- the reduction of the coefficients of [1]. -/
theorem one_red (m : Nat) (i : Nat) : (IntRed.rho m).f (cf [1] i) = coef (ZMod.ring m) [(ZMod.ring m).one] i := by
  cases i with
  | zero => exact (IntRed.rho m).one
  | succ i =>
    show (IntRed.rho m).f (cf [] i) = coef (ZMod.ring m) [] i
    cases i <;> exact (IntRed.rho m).zero

/-- reduction of a coefficient of an integer list. -/
theorem red_cf (m : Nat) (p : ZP) (i : Nat) :
    (IntRed.rho m).f (cf p i) = coef (ZMod.ring m) (p.map (IntRed.rho m).f) i := by
  rw [KronMap.cf_eq]
  exact (FactorRoot.coef_mapH intR _ (IntRed.rho m) p i).symm

/-- reduction of a coefficient of a product. -/
theorem red_mul (m : Nat) (a b : ZP) (i : Nat) :
    (IntRed.rho m).f (cf (mulZ a b) i)
      = coef (ZMod.ring m) (mulR (ZMod.ring m) (a.map (IntRed.rho m).f) (b.map (IntRed.rho m).f)) i := by
  rw [KronMap.cf_eq, KronMap.mulZ_eq]
  exact (FactorRoot.coef_mapH intR _ (IntRed.rho m) (mulR intR a b) i).symm.trans
    (FactorRoot.map_mulR intR _ (IntRed.rho m) b a i)

/-- **a simple root modulo (ℓ, h̄) over ℤ/ℓ ⇒ a root sequence.** -/
theorem rootSeq_red (j : Nat) (P : ZP) (hb qb Ab Cb : List (ZMod.Zp (j + 1)))
    (hq : Ext (ZMod.ring (j + 1)) (P.map (IntRed.rho (j + 1)).f) (mulR (ZMod.ring (j + 1)) hb qb))
    (hs : Ext (ZMod.ring (j + 1))
      (addR (ZMod.ring (j + 1)) (mulR (ZMod.ring (j + 1)) Ab (P.map (IntRed.rho (j + 1)).f))
        (mulR (ZMod.ring (j + 1)) Cb (derivP (ZMod.ring (j + 1)) (P.map (IntRed.rho (j + 1)).f))))
      [(ZMod.ring (j + 1)).one]) :
    Exists fun r : Nat → ZP => AlgClos.RootSeq (j + 1 + 1) P (liftL (j + 1) hb) r := by
  apply HenselInt.rootSeq_int (j + 1 + 1) P (liftL (j + 1) hb) (liftL (j + 1) qb) (liftL (j + 1) Ab)
    (liftL (j + 1) Cb)
  · intro i
    apply cong_of_red
    rw [red_cf, red_mul, lift_map, lift_map]
    exact hq i
  · intro i
    apply cong_of_red
    rw [ZPDeg.cf_addZ]
    refine ((IntRed.rho (j + 1)).add (cf (mulZ (liftL (j + 1) Ab) P) i)
      (cf (mulZ (liftL (j + 1) Cb) (derivP intR P)) i)).trans ?_
    rw [red_mul, red_mul, lift_map, lift_map,
      ← SepUnit.derivP_map intR _ (IntRed.rho (j + 1)) P, one_red]
    exact (coef_add _ _ _ i).symm.trans (hs i)

end HenselRed

#print axioms HenselRed.liftL
#print axioms HenselRed.lift_map
#print axioms HenselRed.cong_of_red
#print axioms HenselRed.one_red
#print axioms HenselRed.red_cf
#print axioms HenselRed.red_mul
#print axioms HenselRed.rootSeq_red

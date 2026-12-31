/-
  lib/SU2SatakeTop.lean — T46 shared library, cycle 577 (G287): leading coefficient of Satake local factors.

  Any commutative ring, satT a d n i = aⁱd^{n−i}:
    prod_scale   M ≤ n + 1 ⇒ Π_{i<M} satT (n+1) i = d^M · Π_{i<M} satT n i
    prod_top     Π_{i≤n+1} satT (n+1) i = (ad)^{n+1} · Π_{i≤n} satT n i       (hence Π = Π_{k≤n} (ad)^k)
    sat_top      leading coefficient of P_n: cf (n+1) (n+1) = Π_{i≤n} (−aⁱd^{n−i})       (BaseChangeTri.cf_diag of TriCoeff)
  Lean 4 core only, no axioms.
-/
import lib.SU2Satake

namespace LibSU2SatakeTop
open DetChain LibRing LibCircDet LibTriCoeff LibSU2Satake

variable {R : Type} (K : CRing R) (a d : R)

theorem prod_scale (n : Nat) : ∀ M, M ≤ n + 1 →
    prodN K (satT K a d (n + 1)) M = K.mul (pw K d M) (prodN K (satT K a d n) M)
  | 0, _ => by show K.one = K.mul K.one K.one; lib_ring
  | M + 1, h => by
    rw [LibTriEuler.prodN_last, prod_scale n M (Nat.le_of_succ_le h), satT_succ K a d n M (Nat.le_of_lt_succ h),
      LibTriEuler.prodN_last K M (satT K a d n)]
    show _ = K.mul (K.mul (pw K d M) d) _
    generalize pw K d M = p; generalize prodN K (satT K a d n) M = q; generalize satT K a d n M = r; lib_ring

/-- **Π_{i≤n+1} aⁱd^{n+1−i} = (ad)^{n+1} Π_{i≤n} aⁱd^{n−i}.** -/
theorem prod_top (n : Nat) :
    prodN K (satT K a d (n + 1)) (n + 2) = K.mul (pw K (K.mul a d) (n + 1)) (prodN K (satT K a d n) (n + 1)) := by
  rw [LibTriEuler.prodN_last, prod_scale K a d n (n + 1) (Nat.le_refl _), LibCentralBinom2.pw_mul]
  show K.mul _ (K.mul (pw K a (n + 1)) (pw K d (n + 1 - (n + 1)))) = _
  rw [Nat.sub_self]
  show K.mul (K.mul (pw K d (n + 1)) (prodN K (satT K a d n) (n + 1))) (K.mul (pw K a (n + 1)) K.one) = _
  generalize pw K d (n + 1) = p; generalize pw K a (n + 1) = q; generalize prodN K (satT K a d n) (n + 1) = r; lib_ring

/-- **Leading coefficient of P_n.** -/
theorem sat_top (n : Nat) : cf K (satT K a d n) (n + 1) (n + 1) = prodN K (fun i => K.neg (satT K a d n i)) (n + 1) :=
  LibBaseChangeTri.cf_diag K (satT K a d n) (n + 1)

end LibSU2SatakeTop

#print axioms LibSU2SatakeTop.prod_top
#print axioms LibSU2SatakeTop.sat_top

#print axioms LibSU2SatakeTop.prod_scale

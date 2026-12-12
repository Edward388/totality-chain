/-
  lang/CycCoef — T49 (general ℓ = m + 1): **coefficient reduction ℤ[ζ_ℓ] → K[ζ_ℓ]** (ℤ[C_ℓ]/(N) → K[C_ℓ]/(N)) for any ring K:
    cmap               v ↦ (castZ v(a))_a on normal forms
    gmap_red           reduction commutes with the normal form
    cmap_add, cmap_mul, cmap_one, cmap_zero      a ring map
    cmap_u             u ↦ u
    cmap_pw            powers are preserved
  So identities proved over ℤ[ζ_ℓ] (e.g. J(ψ, ψ)·J(ψ̄, ψ̄) = p, CycNorm) hold over 𝔽_q[ζ_ℓ] (CycFq, CycSym).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycEval

namespace CycCoef

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob GEval
open LibRing (castZ castN)

variable {R : Type} (K : CRing R) (m : Nat)

theorem gmap_red (w : V Int (m + 1)) :
    gmap LibInt.intR m (castZ K) (CycRing.red LibInt.intR m w) = CycRing.red K m (gmap LibInt.intR m (castZ K) w) :=
  ext K m _ _ (fun a => by
    unfold gmap
    rw [gt_tb, CycRing.gt_red, CycRing.gt_red, gt_tb, gt_tb, CycEval.cast_add, CycEval.cast_neg])

theorem gmap_top (v : CycRing.C LibInt.intR m) : gt K m (gmap LibInt.intR m (castZ K) v.val) (CycRing.top m) = K.zero := by
  unfold gmap
  rw [gt_tb, v.property]
  rfl

/-- the coefficient map on normal forms. -/
def cmap (v : CycRing.C LibInt.intR m) : CycRing.C K m := ⟨gmap LibInt.intR m (castZ K) v.val, gmap_top K m v⟩

theorem cmap_add (a b : CycRing.C LibInt.intR m) :
    cmap K m ((CycRing.cyc LibInt.intR m).add a b) = (CycRing.cyc K m).add (cmap K m a) (cmap K m b) :=
  CycRing.cext K m _ _ (gmap_add LibInt.intR m K (castZ K) (fun x y => IntCast.castZ_add K x y) a.val b.val)

theorem cmap_mul (a b : CycRing.C LibInt.intR m) :
    cmap K m ((CycRing.cyc LibInt.intR m).mul a b) = (CycRing.cyc K m).mul (cmap K m a) (cmap K m b) :=
  CycRing.cext K m _ _ (by
    show gmap LibInt.intR m (castZ K) (CycRing.red LibInt.intR m (gmul LibInt.intR m a.val b.val)) =
      CycRing.red K m (gmul K m (gmap LibInt.intR m (castZ K) a.val) (gmap LibInt.intR m (castZ K) b.val))
    rw [gmap_red, gmap_mul LibInt.intR m K (castZ K) (fun x y => IntCast.castZ_add K x y)
      (fun x y => HasseDavenport.castZ_mul K x y) rfl])

theorem gmap_gone : gmap LibInt.intR m (castZ K) (gone LibInt.intR m) = gone K m :=
  ext K m _ _ (fun a => by
    unfold gmap gone
    rw [gt_tb, gt_tb, gt_tb, CycPrim.cast_delta])

theorem cmap_one : cmap K m (CycRing.cyc LibInt.intR m).one = (CycRing.cyc K m).one :=
  CycRing.cext K m _ _ (by
    show gmap LibInt.intR m (castZ K) (CycRing.red LibInt.intR m (gone LibInt.intR m)) = CycRing.red K m (gone K m)
    rw [gmap_red, gmap_gone])

theorem cmap_zero : cmap K m (CycRing.cyc LibInt.intR m).zero = (CycRing.cyc K m).zero :=
  CycRing.cext K m _ _ (ext K m _ _ (fun a => by
    show gt K m (gmap LibInt.intR m (castZ K) (gzero LibInt.intR m)) a = gt K m (gzero K m) a
    unfold gmap gzero
    rw [gt_tb, gt_tb, gt_tb]
    rfl))

theorem gmap_sig : gmap LibInt.intR m (castZ K) (CycUnit.sig LibInt.intR m) = CycUnit.sig K m :=
  ext K m _ _ (fun a => by
    unfold gmap CycUnit.sig
    rw [gt_tb, gt_mono, gt_mono]
    show castZ K (Int.mul 1 (delta LibInt.intR a (ring m).one)) = _
    rw [show Int.mul 1 (delta LibInt.intR a (ring m).one) = 1 * delta LibInt.intR a (ring m).one from rfl,
      HasseDavenport.castZ_mul, CycPrim.cast_delta]
    show K.mul (K.add K.one K.zero) _ = _
    lib_ring)

/-- **u ↦ u**. -/
theorem cmap_u : cmap K m (CycUnit.u LibInt.intR m) = CycUnit.u K m :=
  CycRing.cext K m _ _ (by
    show gmap LibInt.intR m (castZ K) (CycRing.red LibInt.intR m (CycUnit.sig LibInt.intR m)) = CycRing.red K m (CycUnit.sig K m)
    rw [gmap_red, gmap_sig])

theorem cmap_pw (a : CycRing.C LibInt.intR m) :
    ∀ k, cmap K m (pw (CycRing.cyc LibInt.intR m) a k) = pw (CycRing.cyc K m) (cmap K m a) k
  | 0 => cmap_one K m
  | k + 1 => by
    show cmap K m ((CycRing.cyc LibInt.intR m).mul (pw (CycRing.cyc LibInt.intR m) a k) a) =
      (CycRing.cyc K m).mul (pw (CycRing.cyc K m) (cmap K m a) k) (cmap K m a)
    rw [cmap_mul, cmap_pw a k]

end CycCoef

#print axioms CycCoef.gmap_red
#print axioms CycCoef.gmap_top
#print axioms CycCoef.cmap_add
#print axioms CycCoef.cmap_mul
#print axioms CycCoef.gmap_gone
#print axioms CycCoef.cmap_one
#print axioms CycCoef.cmap_zero
#print axioms CycCoef.gmap_sig
#print axioms CycCoef.cmap_u
#print axioms CycCoef.cmap_pw

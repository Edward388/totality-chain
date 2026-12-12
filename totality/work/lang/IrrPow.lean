/-
  lang/IrrPow — a nonconstant monic divisor of a power of an irreducible polynomial is divisible by it (LGL P2d-0,
  T4, Tr19). In a commutative ring,
      x p + y g = 1,  g^m = p w   ⇒   p is a unit                                              (unit_of_cop_pow)
  (1 = p z_m + y^m g^m by induction on m). Over a field K with a zero test and 1 ≠ 0, for H irreducible
  (lib/IrrDomain) and P monic of degree ≥ 1 with H^m = P W:
      H ∣ P.                                                                                       (irr_dvd_of_pow)
    cop_pow, unit_of_cop_pow, irr_dvd_of_pow
  Lean 4 core plus lib/IrrDomain, lang/NormScalar and lang/NormCoprime; proofs by hand (lib_ring), no axioms.
-/
import lib.IrrDomain
import lang.NormCoprime

namespace IrrPow

open DetChain
open Found.Mot60 (PolT mk polRing mk_val)
open ResEuclid (FieldT)
open NormScalar (powK)
open MonicD (MonicD)

section
variable {P : Type} (KP : CRing P)

/-- 1 = p z + y^m g^m from x p + y g = 1. -/
theorem cop_pow (p g x y : P) (h : KP.add (KP.mul x p) (KP.mul y g) = KP.one) :
    ∀ m : Nat, Exists fun z : P => KP.one = KP.add (KP.mul p z) (KP.mul (powK KP y m) (powK KP g m))
  | 0 => ⟨KP.zero, by
      show KP.one = KP.add (KP.mul p KP.zero) (KP.mul KP.one KP.one)
      lib_ring⟩
  | m + 1 => by
    cases cop_pow p g x y h m with
    | intro z hz =>
      refine ⟨KP.add z (KP.mul x (KP.mul (powK KP y m) (powK KP g m))), ?_⟩
      show KP.one = KP.add (KP.mul p (KP.add z (KP.mul x (KP.mul (powK KP y m) (powK KP g m)))))
        (KP.mul (KP.mul y (powK KP y m)) (KP.mul g (powK KP g m)))
      have e : KP.add (KP.mul p z) (KP.mul (powK KP y m) (powK KP g m))
          = KP.add (KP.mul p z) (KP.mul (KP.mul (powK KP y m) (powK KP g m)) (KP.add (KP.mul x p) (KP.mul y g))) := by
        rw [h]; lib_ring
      have e2 : KP.add (KP.mul p z) (KP.mul (KP.mul (powK KP y m) (powK KP g m)) (KP.add (KP.mul x p) (KP.mul y g)))
          = KP.add (KP.mul p (KP.add z (KP.mul x (KP.mul (powK KP y m) (powK KP g m)))))
            (KP.mul (KP.mul y (powK KP y m)) (KP.mul g (powK KP g m))) := by lib_ring
      exact hz.trans (e.trans e2)

/-- **p is a unit if it is coprime to g and divides a power of g.** -/
theorem unit_of_cop_pow (p g x y w : P) (h : KP.add (KP.mul x p) (KP.mul y g) = KP.one) (m : Nat)
    (hw : powK KP g m = KP.mul p w) : Exists fun u : P => KP.mul p u = KP.one :=
  match cop_pow KP p g x y h m with
  | ⟨z, hz⟩ => ⟨KP.add z (KP.mul (powK KP y m) w), by
      rw [hz, hw]
      lib_ring⟩
end

/-- **an irreducible H divides every monic divisor of degree ≥ 1 of a power of H.** -/
theorem irr_dvd_of_pow {R : Type} (K : CRing R) (F : FieldT K) (h10 : K.one = K.zero → False)
    (H P W : PolT K F.Z) (m e : Nat) (hirr : LibIrrDomain.Irr (polRing K F.Z) H)
    (hP : MonicD K P.1 (e + 1)) (hw : powK (polRing K F.Z) H m = (polRing K F.Z).mul P W) :
    LibIrrDomain.Dvd' (polRing K F.Z) H P := by
  have hirr' : LibIrrDomain.Irr (polRing K F.Z) (mk K F.Z H.1) := by
    rw [mk_val]; exact hirr
  cases LibIrrDomain.irr_split_pol K F H.1.length P.1 H.1 (Nat.le_refl _) hirr' with
  | inl hd =>
    rw [mk_val, mk_val] at hd
    exact hd
  | inr hb =>
    cases hb with
    | intro x hx =>
      cases hx with
      | intro y hy =>
        rw [mk_val, mk_val] at hy
        cases unit_of_cop_pow (polRing K F.Z) P H x y W hy m hw with
        | intro u hu => exact (NormCoprime.monic_not_unit K F.Z h10 P u e hP hu).elim

end IrrPow

#print axioms IrrPow.cop_pow
#print axioms IrrPow.unit_of_cop_pow
#print axioms IrrPow.irr_dvd_of_pow

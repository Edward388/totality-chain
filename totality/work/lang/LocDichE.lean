/-
  lang/LocDichE — the ℓ-adic dichotomy of lang/LocDich when the Bézout identity of h and h′ holds only modulo
  M = ℓ^(2δ+1) (LGL P2d-0, T4, Tr23f-3g, K6d-4a: the form the factors of a lifted factorization inherit,
  lang/FacDerBez). Let ℓ = l′ + 2 be prime, d = ℓ^δ w with ℓ ∤ w given, h ∈ ℤ[x] monic of degree e + 1 and
      A h + B h′ = d + ℓ^(2δ+1) E     (in polRing over ℤ, zero test LocDich.intZT).
  Then either CoefIrr ℓ h, or a factor of degree r, 1 ≤ r ≤ e, found modulo ℓ^(2δ+1) lifts with HenselIter.Inv at
  scale ℓ^n for every n (loc_dich_e; lang/LocLiftE does the lifting).
    loc_dich_e
  Lean 4 core plus lang/LocDich and lang/LocLiftE; proofs by hand (lib_ring), no axioms.
-/
import lang.LocDich
import lang.LocLiftE
import lib.RingTac

namespace LocDichE

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq)
open HenselPoly (derivP)
open NumField (Monic degZ)
open LocDich (intZT pow_add' pow_pos')

/-- **the ℓ-adic dichotomy with a Bézout identity modulo ℓ^(2δ+1).** -/
theorem loc_dich_e (l' : Nat) (hp : ∀ d, d ∣ (l' + 1 + 1) → d = 1 ∨ d = l' + 1 + 1) (h : List Int) (e : Nat)
    (hm : Monic h) (hd : degZ h = e + 1) (A B E : List Int) (δ w : Nat) (hnd : FTAChain.Dv (l' + 1 + 1) w → False)
    (hB : (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT A) (mk intR intZT h))
        ((polRing intR intZT).mul (mk intR intZT B) (mk intR intZT (derivP intR h)))
      = (polRing intR intZT).add (mk intR intZT [Int.ofNat ((l' + 1 + 1) ^ δ * w)])
        ((polRing intR intZT).mul (mk intR intZT [Int.ofNat ((l' + 1 + 1) ^ (δ + δ + 1))]) (mk intR intZT E))) :
    GalRepW.CoefIrr (l' + 1 + 1) h ∨
      Exists fun r : Nat => Exists fun a : PolT intR intZT => Exists fun b : PolT intR intZT =>
        Exists fun S : Nat → List Int × PolT intR intZT × PolT intR intZT × PolT intR intZT × PolT intR intZT =>
          1 ≤ r ∧ r ≤ e ∧ ∀ n, HenselIter.Inv intR intZT h r a b (polRing intR intZT).zero
            (Int.ofNat ((l' + 1 + 1) ^ δ)) (Int.ofNat (l' + 1 + 1)) intR.zero
            (intR.mul intR.one (pw intR (Int.ofNat (l' + 1 + 1)) n)) (S n) := by
  obtain ⟨a', k', hu⟩ := ValSplit.unit_mod (l' + 1 + 1) w hp hnd
  obtain ⟨q, hq⟩ := pow_pos' l' (δ + δ)
  have hMj : (l' + 1 + 1) ^ (δ + δ + 1) = q * (l' + 1 + 1) + l' + 1 + 1 := by
    show (l' + 1 + 1) ^ (δ + δ) * (l' + 1 + 1) = _
    rw [hq]
    lib_nat
  cases ht : IrrModT.irrT (q * (l' + 1 + 1) + l') h e with
  | true => exact Or.inl (IrrModT.coefIrr_of (l' + 1 + 1) (δ + δ) _ hMj h e hm hd ht)
  | false =>
    obtain ⟨g, k, hk, hke, hE⟩ := IrrModT.fac_of_not _ h e ht
    obtain ⟨e0, he0⟩ := LiftFac.lift_fac_mk intZT _ h g _ hE
    rw [hMj] at hB
    have hD : Int.ofNat ((l' + 1 + 1) ^ δ * w) = intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (Int.ofNat w) := rfl
    have h1 : q * (l' + 1 + 1) + l' + 1 + 1 = (l' + 1 + 1) ^ δ * ((l' + 1 + 1) ^ δ * (l' + 1 + 1)) :=
      hMj.symm.trans (pow_add' (l' + 1 + 1) δ (δ + 1))
    have hM : Int.ofNat (q * (l' + 1 + 1) + l' + 1 + 1) = intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ))
        (intR.mul intR.one (intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (Int.ofNat (l' + 1 + 1)))) := by
      rw [h1]
      show intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (Int.ofNat (l' + 1 + 1)))
        = intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ))
          (intR.mul intR.one (intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (Int.ofNat (l' + 1 + 1))))
      lib_ring
    have hw : intR.add (intR.mul a' (Int.ofNat w)) (intR.mul k' (Int.ofNat (l' + 1 + 1))) = intR.one := hu
    have hr : (g.map (LiftFac.liftZ _)).length = k + 1 := (FixFp.len_map _ g).trans hk
    obtain ⟨a1, b1, d1, hS⟩ := LocLiftE.loc_lift_e intR intZT h _ _ e0 A B E (k + 1) _ _ a' k' _ intR.one _ _
      hr he0 hB hD hM hw
    exact Or.inr ⟨k + 1, a1, b1, _, Nat.succ_le_succ (Nat.zero_le k), hke, hS⟩

end LocDichE

#print axioms LocDichE.loc_dich_e

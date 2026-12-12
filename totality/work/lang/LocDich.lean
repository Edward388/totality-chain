/-
  lang/LocDich — the ℓ-adic dichotomy for a separable monic integer polynomial (LGL P2d-0, T4, Tr23f-3g, K6c).
  Let ℓ = l′ + 2 be prime, h ∈ ℤ[x] monic of degree e + 1 with an integer Bézout identity A h + B h′ = d > 0
  (lang/IntBez). Write d = ℓ^δ w with ℓ ∤ w (lang/ValSplit), w′ w + k ℓ = 1 (ValSplit.unit_mod) and run the finite
  test of lang/IrrModT at M = ℓ^(2δ+1). Then (loc_dich) either
    (i)  the test passes and h satisfies the level condition GalRepW.CoefIrr ℓ h (with N = 2δ), or
    (ii) the test fails, and the candidate factor of degree r, 1 ≤ r ≤ e, found modulo M (lang/LiftFac) lifts:
         there is an explicit sequence S with HenselIter.Inv at scale ℓ^n for every n, i.e.
             h = G1_n G2_n + ℓ^δ ℓ^n (ℓ^δ ℓ) e_n,     G1_n monic of degree r,
         with a fixed Bézout pair and constant ℓ^δ (lang/LocLift).
  The zero test on ℤ used for polRing is intZT.
    isZI, isZI_sound, intZT, pow_add', pow_pos', loc_dich
  Lean 4 core plus lang/IrrModT, lang/LiftFac, lang/LocLift, lang/ValSplit; proofs by hand (lib_ring, lib_nat),
  no axioms.
-/
import lang.IrrModT
import lang.LiftFac
import lang.LocLift
import lang.ValSplit
import lang.FixFp
import lib.RingTac

namespace LocDich

open DetChain LibRing
open LibInt (intR)
open Found.Mot57 (Ext)
open Found.Mot58 (addR mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq)
open HenselDeg (mk_add mk_mul)
open HenselPoly (derivP)
open NumField (Monic degZ)

/-- the zero test on ℤ. -/
def isZI : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

theorem isZI_sound : ∀ a : Int, isZI a = true → a = intR.zero
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (_ + 1), h => Bool.noConfusion h
  | Int.negSucc _, h => Bool.noConfusion h

def intZT : ZTest intR := ⟨isZI, isZI_sound, rfl⟩

theorem pow_add' (x a : Nat) : ∀ b, x ^ (a + b) = x ^ a * x ^ b
  | 0 => by
    show x ^ a = x ^ a * 1
    generalize x ^ a = P
    lib_nat
  | b + 1 => by
    show x ^ (a + b) * x = x ^ a * (x ^ b * x)
    rw [pow_add' x a b]
    generalize x ^ a = P
    generalize x ^ b = Q
    lib_nat

theorem pow_pos' (l' : Nat) : ∀ n, Exists fun q : Nat => (l' + 1 + 1) ^ n = q + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    obtain ⟨q, hq⟩ := pow_pos' l' n
    refine ⟨q * (l' + 1 + 1) + l' + 1, ?_⟩
    show (l' + 1 + 1) ^ n * (l' + 1 + 1) = _
    rw [hq]
    lib_nat

/-- **the ℓ-adic dichotomy.** -/
theorem loc_dich (l' : Nat) (hp : ∀ d, d ∣ (l' + 1 + 1) → d = 1 ∨ d = l' + 1 + 1) (h : List Int) (e : Nat)
    (hm : Monic h) (hd : degZ h = e + 1) (A B : List Int) (d : Nat) (hd0 : 0 < d)
    (hB : Ext intR (addR intR (mulR intR A h) (mulR intR B (derivP intR h))) [Int.ofNat d]) :
    GalRepW.CoefIrr (l' + 1 + 1) h ∨
      Exists fun r : Nat => Exists fun a : PolT intR intZT => Exists fun b : PolT intR intZT => Exists fun c : Int =>
        Exists fun S : Nat → List Int × PolT intR intZT × PolT intR intZT × PolT intR intZT × PolT intR intZT =>
          1 ≤ r ∧ r ≤ e ∧ ∀ n, HenselIter.Inv intR intZT h r a b (polRing intR intZT).zero c
            (Int.ofNat (l' + 1 + 1)) intR.zero (intR.mul intR.one (pw intR (Int.ofNat (l' + 1 + 1)) n)) (S n) := by
  obtain ⟨δ, w, hdw, hnd⟩ := ValSplit.val_split l' d hd0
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
    have hBm := mk_eq intR intZT _ _ hB
    rw [mk_add, mk_mul, mk_mul] at hBm
    have hD : Int.ofNat d = intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (Int.ofNat w) := by
      rw [hdw]; rfl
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
    exact Or.inr ⟨k + 1, _, _, _, _, Nat.succ_le_succ (Nat.zero_le k), hke,
      LocLift.loc_lift intR intZT h _ _ e0 A B (k + 1) _ _ a' k' _ intR.one _ _ hr he0 hBm hD hM hw⟩

end LocDich

#print axioms LocDich.isZI
#print axioms LocDich.isZI_sound
#print axioms LocDich.intZT
#print axioms LocDich.pow_add'
#print axioms LocDich.pow_pos'
#print axioms LocDich.loc_dich

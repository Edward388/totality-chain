/-
  lang/Euc5Main — T49 (ℓ = 5): **Eisenstein reciprocity data for a primary α ∈ ℤ[ζ_5]**, all degree-one data built.
  For a prime q = k' + 2 ≠ 2 with q^e = 5M + 1, M = (q − 1)s, and a primary α ∈ ℤ[ζ_5] prime to λ whose prime factors
  have norm ≠ q: α = ε·Π π_i and the computed symbol satisfies z^(S(α)) = z^(Σ f(π_i)) where f π = 0 when σ₄(π²) = π²
  and otherwise f π = 4i with (q^(−e)/π)_5 = ζ^i (Euc5AsmR.Spec). The degree-one hypothesis of Euc5AsmR is discharged
  by lang/Euc5D1Spec, with the primitive root from PrimRoot, the exponents k from Euc5K and the casts from Euc5Cop.
    main5
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Euc5AsmR
import lang.Euc5D1Spec
import lang.Euc5K
import lang.Euc5Cop
import lang.PrimRoot
import lib.RingTac
import lib.Semi

namespace Euc5Main

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob Euc5Ev Euc5Lst Euc5Fact
open Euc5Gcd (Dvd')
open Euc5Rat (zI)

/-- **ℓ = 5 assembly with every degree-one factor resolved.** -/
theorem main5 (k' e : Nat) (hℓ : ∀ d, Dv d 5 → d = 1 ∨ d = 5) (gl : Zp 4) (hgl : OrdMul.Ord (ring 4) gl 4)
    {T : Type} (F : CRing T) (hF : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
    (hpF : nsm F (k' + 1 + 1) F.one = F.zero)
    (z : T) (hz : pw F z 5 = F.one) (hz1 : z ≠ F.one) (M : Nat)
    (α : Int × Int × Int × Int) (hFac : Fac α) (hP : PrimAlpha1.Prim 3 (lift α))
    (hlam : (Euc5PUnit.evD α).1 ≠ (ring 4).zero)
    (hY : ∀ x, Dvd' x α → pw (CycRing.cyc (ring (k' + 1)) 4) (pw (CycRing.cyc (ring (k' + 1)) 4)
      (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift x)) M) 5 = (CycRing.cyc (ring (k' + 1)) 4).one)
    (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hq2 : k' + 1 + 1 ≠ 2)
    (hqn : (k' + 1 + 1) ^ e = 5 * M + 1) (s : Nat) (hs' : M = (k' + 1) * s)
    (hc0 : nsm (ring 4) (k' + 1 + 1) (ring 4).one ≠ (ring 4).zero)
    (hcq : ∀ π, Dvd' π α → Euc5Bal.Nq π ≠ Int.ofNat (k' + 1 + 1)) :
    ∃ (ε : Int × Int × Int × Int) (L : List (Int × Int × Int × Int)) (f : Int × Int × Int × Int → Nat),
      α = (Cyclo5.cyc5 LibInt.intR).mul ε (prodC L) ∧ AllP (fun π => Irr π ∧ PrimAlpha1.Prim 3 (lift π)) L ∧
      (∀ π, π ∈ L → (Euc5Cj.cj ((Cyclo5.cyc5 LibInt.intR).mul π π) = (Cyclo5.cyc5 LibInt.intR).mul π π ∧ f π = 0) ∨ Euc5AsmR.Spec (k' + 1 + 1) e π (f π)) ∧
      pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift α)) M)) 4) = pw F z (((ε :: L).map lift |>.map (fun a => f (red a))).foldr (· + ·) 0) := by
  refine Euc5AsmR.asmR k' e hℓ gl hgl F hF h10 dec hpF z hz hz1 M α hFac hP hlam hY ?_
  intro π _ hPπ hdπ hd
  obtain ⟨t, kk, hpr, ht, _, hN⟩ := hd
  match t, hpr, ht, hN with
  | 0, _, ht, _ =>
    have e : 5 * (kk + 1) = 5 * kk + 3 + 1 + 1 := by lib_nat
    exact Nat.noConfusion (Nat.succ.inj (ht.trans e))
  | j + 1, hpr, ht, hN =>
    have hne : j + 1 + 1 + 1 ≠ k' + 1 + 1 := fun h => hcq π hdπ (by rw [hN, h])
    have hQ := Euc5Cop.cast_pow_ne (j + 1) k' hpr hq hne e
    have hp := Euc5Cop.cast_ne k' (j + 1) hpr (fun h => hne h.symm)
    obtain ⟨g, hg⟩ := PrimRoot.primitive_root (j + 1) hpr
    have hy := FinPow.pw_ne_zero (ring (j + 1 + 1)) (nozd (j + 1) hpr) _ hQ (j + 1)
    obtain ⟨k, hk⟩ := Euc5K.k_ex j kk hpr g hg ht _ hy
    have hM : (j + 1 + 1) * ((j + 1 + 1 + 1) * (j + 1 + 1 + 1) + (j + 1 + 1 + 1) + 1) + 1 = (j + 1 + 1 + 1) ^ (1 + 1 + 1) := by
      show _ = 1 * (j + 1 + 1 + 1) * (j + 1 + 1 + 1) * (j + 1 + 1 + 1)
      lib_nat
    obtain ⟨d, _, ⟨w', hw, hev, hpw⟩, hsym⟩ :=
      Euc5D1Spec.d1_spec j _ kk hM hpr g hg hℓ ht id k' hq hq2 e hQ M hqn hp s hs' k hk gl hgl hc0 F hF h10 dec hpF z hz hz1 π hN hPπ
    have h1 := hk 1 (Nat.le_refl 1) (Nat.succ_lt_succ (Nat.zero_lt_succ 3))
    have e1 : pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (kk + 1)) 1 = pw (ring (j + 1 + 1)) g (kk + 1) := (ring (j + 1 + 1)).one_mul _
    rw [e1] at h1
    refine ⟨((1 * k 1) * 4) * d.val, ⟨j, kk + 1, w', hN, ht, hw, hev, k 1 * d.val, by lib_nat, hpw.trans h1⟩, hsym⟩

end Euc5Main

#print axioms Euc5Main.main5

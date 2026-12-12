/-
  lang/RealSym — T49 (ℓ odd, symbols step 7, u3): **real elements have trivial global symbol**.
  E = R[C_ℓ]/(N), ℓ = n + 2 = 2h + 3, g a generator of 𝔽_ℓ^×, G the operator of lang/SymG, e = −1 ∈ 𝔽_ℓ.
  If Y^ℓ = 1 and τ(−1) Y = Y then G(Y) = G(Y)^(ℓ−1) (lang/SymB1.G_tau_ne), so G(Y)² = G(Y)^ℓ = 1 and, ℓ being
  odd, G(Y) = 1. For Y = φ_u(v)^M with φ_u(σ(−1) v) = φ_u(v) (v real) the computed symbols at the primes above q
  then add up to 0: ρ(u)^(Σ s_i) = 1.
    e_odd, e_ne, sq_odd, G_real, G_real_v, rho_real
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SymB1
import lang.EisRhoF
import lib.RingTac
import lib.Semi

namespace RealSym

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

theorem e_odd (n : Nat) : ∀ h, pw (ring (n + 1)) (StickBB.e (n + 1)) (h + h + 1) = StickBB.e (n + 1)
  | 0 => by
    show (ring (n + 1)).mul (ring (n + 1)).one (StickBB.e (n + 1)) = StickBB.e (n + 1)
    lib_ring
  | h + 1 => by
    rw [show h + 1 + (h + 1) + 1 = h + h + 1 + 1 + 1 by lib_nat]
    show (ring (n + 1)).mul ((ring (n + 1)).mul (pw (ring (n + 1)) (StickBB.e (n + 1)) (h + h + 1)) (StickBB.e (n + 1)))
      (StickBB.e (n + 1)) = StickBB.e (n + 1)
    rw [e_odd n h, StickBB.e_sq]
    lib_ring

theorem e_ne (n : Nat) : StickBB.e (n + 1) ≠ (ring (n + 1)).zero := fun h => by
  have h1 : (ring (n + 1)).one = (ring (n + 1)).zero :=
    calc (ring (n + 1)).one = (ring (n + 1)).neg (StickBB.e (n + 1)) := by
          show (ring (n + 1)).one = (ring (n + 1)).neg ((ring (n + 1)).neg (ring (n + 1)).one)
          lib_ring
      _ = (ring (n + 1)).neg (ring (n + 1)).zero := by rw [h]
      _ = (ring (n + 1)).zero := by lib_ring
  have h2 : md (n + 1) 1 = md (n + 1) 0 := congrArg Subtype.val h1
  rw [md_small (n + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n))] at h2
  exact Nat.noConfusion h2

theorem e_add_one (n : Nat) : (ring (n + 1)).add (StickBB.e (n + 1)) (ring (n + 1)).one = (ring (n + 1)).zero := by
  show (ring (n + 1)).add ((ring (n + 1)).neg (ring (n + 1)).one) (ring (n + 1)).one = (ring (n + 1)).zero
  lib_ring

section Gen

variable {S : Type} (E : CRing S)

theorem sq_odd (X : S) : ∀ k, pw E X (k + k + 1) = E.mul (pw E (E.mul X X) k) X
  | 0 => rfl
  | k + 1 => by
    rw [show k + 1 + (k + 1) + 1 = k + k + 1 + 1 + 1 by lib_nat]
    show E.mul (E.mul (pw E X (k + k + 1)) X) X = E.mul (E.mul (pw E (E.mul X X) k) (E.mul X X)) X
    rw [sq_odd X k]
    lib_ring

theorem one_pw (k : Nat) : pw E E.one k = E.one := SymG.one_pw E k

end Gen

variable {R : Type} (K : CRing R) (n : Nat) (g : Zp (n + 1)) (hg : OrdMul.Ord (ring (n + 1)) g (n + 1))
  (hℓ : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1)

include hg hℓ in
/-- **A τ(−1)-fixed ℓ-th root of unity has global symbol 1** (ℓ = 2h + 3). -/
theorem G_real (h : Nat) (hn : n = h + h + 1) (Y : CycRing.C K (n + 1))
    (hY : pw (CycRing.cyc K (n + 1)) Y (n + 1 + 1) = (CycRing.cyc K (n + 1)).one)
    (hτ : CycTau.tau K (n + 1) (StickBB.e (n + 1)) Y = Y) :
    SymG.G K n g Y = (CycRing.cyc K (n + 1)).one := by
  have hX : pw (CycRing.cyc K (n + 1)) (SymG.G K n g Y) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one := by
    rw [← SymB1.G_pw K n g hg Y (n + 1 + 1), hY]
    exact SymB1.G_one K n g hg
  have ht := SymB1.G_tau_ne K n g hg hℓ (StickBB.e (n + 1)) (e_ne n) Y hY
  rw [hτ] at ht
  have hpe : pw (ring (n + 1)) (StickBB.e (n + 1)) n = StickBB.e (n + 1) := by
    have h5 := e_odd n h
    rw [← hn] at h5
    exact h5
  rw [hpe] at ht
  have hsq : (CycRing.cyc K (n + 1)).mul (SymG.G K n g Y) (SymG.G K n g Y) = (CycRing.cyc K (n + 1)).one := by
    have e1 : (CycRing.cyc K (n + 1)).mul (SymG.G K n g Y) (SymG.G K n g Y)
        = pw (CycRing.cyc K (n + 1)) (SymG.G K n g Y) ((StickBB.e (n + 1)).val + 1) := by
      show _ = (CycRing.cyc K (n + 1)).mul (pw (CycRing.cyc K (n + 1)) (SymG.G K n g Y) (StickBB.e (n + 1)).val) (SymG.G K n g Y)
      rw [← ht]
    rw [e1, ← GEval.pw_md (CycRing.cyc K (n + 1)) (n + 1) _ hX ((StickBB.e (n + 1)).val + 1)]
    have e2 : md (n + 1) ((StickBB.e (n + 1)).val + 1) = 0 := by
      have h3 := congrArg Subtype.val (e_add_one n)
      have h4 : md (n + 1) ((StickBB.e (n + 1)).val + md (n + 1) 1) = md (n + 1) 0 := h3
      rw [md_small (n + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n))] at h4
      exact h4
    rw [e2]
    rfl
  have hodd : n + 1 + 1 = (h + 1) + (h + 1) + 1 := by rw [hn]; lib_nat
  rw [hodd, sq_odd, hsq, one_pw] at hX
  calc SymG.G K n g Y = (CycRing.cyc K (n + 1)).mul (CycRing.cyc K (n + 1)).one (SymG.G K n g Y) := by lib_ring
    _ = (CycRing.cyc K (n + 1)).one := hX

include hg hℓ in
/-- **Real v ⇒ G(φ_u(v)^M) = 1.** -/
theorem G_real_v (h : Nat) (hn : n = h + h + 1) (v : V Int (n + 1 + 1)) (M : Nat)
    (hY : pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) M) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one)
    (hre : CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (CycGal.gsig LibInt.intR (n + 1) (StickBB.e (n + 1)) v)
        = CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) :
    SymG.G K n g (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) M)
      = (CycRing.cyc K (n + 1)).one := by
  refine G_real K n g hg hℓ h hn _ hY ?_
  rw [SymG.tau_pw K n (StickBB.e (n + 1)) (StickBB.e (n + 1)) (StickBB.e_sq (n + 1)),
    ← SymB1.phz_gsig_tau K n hℓ (StickBB.e (n + 1)) (e_ne n) v, hre]

include hg hℓ in
/-- **The computed symbols of a real v add up to 0**: ρ(u)^(Σ_i s_i) = 1. -/
theorem rho_real (h : Nat) (hn : n = h + h + 1)
    {T : Type} (F : CRing T) (ρ : CycRing.C K (n + 1) → T)
    (hmul : ∀ x y, ρ ((CycRing.cyc K (n + 1)).mul x y) = F.mul (ρ x) (ρ y)) (hone : ρ (CycRing.cyc K (n + 1)).one = F.one)
    (hK : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T) (hu1 : ρ (CycUnit.u K (n + 1)) ≠ F.one)
    (v : V Int (n + 1 + 1)) (M : Nat)
    (hY : pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) M) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one)
    (hre : CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (CycGal.gsig LibInt.intR (n + 1) (StickBB.e (n + 1)) v)
        = CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) :
    pw F (ρ (CycUnit.u K (n + 1)))
        (SymRho.sumN (EisRhoF.syF K n g F ρ dec
          (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) v) M)) (n + 1))
      = F.one := by
  rw [← EisRhoF.rho_G_field K n g hg.1 F ρ hmul hone hK h10 dec hℓ hu1 _ hY,
    G_real_v K n g hg hℓ h hn v M hY hre, hone]

end RealSym

#print axioms RealSym.e_odd
#print axioms RealSym.e_ne
#print axioms RealSym.e_add_one
#print axioms RealSym.sq_odd
#print axioms RealSym.one_pw
#print axioms RealSym.G_real
#print axioms RealSym.G_real_v
#print axioms RealSym.rho_real

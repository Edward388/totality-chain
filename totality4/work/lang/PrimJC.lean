/-
  lang/PrimJC — T49 (general ℓ), cycle 829: **the concrete character for primarity**. In a ring Q with π² = 0 and ℓ·1 = 0
  (think Q = ℤ[ζ_ℓ]/(1 − ζ)², π = ζ − 1), p − 1 = ℓ·2h, g a primitive root mod p:
    u(a) = (1 + π)^(dlog a)  (u(0) = 0)    satisfies the hypotheses of PrimJ.prim, hence  Σ_t u(t) u(1 − t) = −1,
  i.e. the Jacobi sum J(χ, χ) of χ(a) = ζ^(dlog a) is primary: J ≡ −1 (mod (1 − ζ)²).
    tri, double_inj, tri_val, u_pow, sum_pows, sum_u, prim_conc
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.PrimJ
import lang.DLogF
import lib.RingTac
import lib.Semi
import FiniteRecChain

namespace PrimJC

open ZMod Frobenius YMChain
open FiniteRecChain (ite_pos' ite_neg')

def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + k

theorem double_inj : ∀ a b : Nat, a + a = b + b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have h2 : b + b + 1 + 1 = 0 := (show b + b + 1 + 1 = b + 1 + (b + 1) by lib_nat).trans h.symm
    nomatch h2
  | a + 1, 0, h => by
    have h2 : a + a + 1 + 1 = 0 := (show a + a + 1 + 1 = a + 1 + (a + 1) by lib_nat).trans h
    nomatch h2
  | a + 1, b + 1, h => by
    have h' : a + a = b + b := Nat.succ.inj (Nat.succ.inj ((show a + a + 1 + 1 = a + 1 + (a + 1) by lib_nat).trans
      (h.trans (show b + 1 + (b + 1) = b + b + 1 + 1 by lib_nat))))
    rw [double_inj a b h']

theorem two_tri : ∀ k : Nat, tri (k + 1) + tri (k + 1) = (k + 1) * k
  | 0 => rfl
  | k + 1 => by
    show tri (k + 1) + (k + 1) + (tri (k + 1) + (k + 1)) = (k + 1 + 1) * (k + 1)
    calc tri (k + 1) + (k + 1) + (tri (k + 1) + (k + 1)) = (tri (k + 1) + tri (k + 1)) + (k + 1) + (k + 1) := by lib_nat
      _ = (k + 1) * k + (k + 1) + (k + 1) := by rw [two_tri k]
      _ = _ := by lib_nat

/-- tri(N) = ℓ·h·(N − 1) when N = ℓ·2h. -/
theorem tri_val (l h M' : Nat) (hN : M' + 1 = l * (2 * h)) : tri (M' + 1) = l * (h * M') :=
  double_inj _ _ (by rw [two_tri, hN]; lib_nat)

variable {Q : Type} (K : DetChain.CRing Q) (π : Q) (hπ : K.mul π π = K.zero)

include hπ in
theorem u_pow (k : Nat) : pw K (K.add K.one π) k = K.add K.one (K.mul (nsm K k K.one) π) := by
  rw [Teich.sq0_pow K π hπ k, Teich.nsm_one_mul K k π]

variable (J : Nat) (g : Zp (J + 1))

/-- u(a) = (1 + π)^(dlog a), u(0) = 0. -/
def u (a : Zp (J + 1)) : Q := if a = (ring (J + 1)).zero then K.zero else pw K (K.add K.one π) (DLogF.dlog J g a)

theorem g_ne_zero (hg : OrdMul.Ord (ring (J + 1)) g (J + 1)) : g ≠ (ring (J + 1)).zero := fun h => by
  have := hg.1; rw [h, HasseCM.pw_zero_succ] at this; exact PowerSum.one_ne_zero' J this.symm

include hπ in
theorem sum_pows (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1)) :
    ∀ k, k ≤ J + 1 → sumK K (u K π J g) (DLog.pows J g k) = K.add (nsm K k K.one) (K.mul (nsm K (tri k) K.one) π)
  | 0, _ => by show K.zero = K.add K.zero (K.mul K.zero π); lib_ring
  | k + 1, hk => by
    have hne := DLog.pw_ne_zero J hpr g (g_ne_zero J g hg) k
    have hu : u K π J g (pw (ring (J + 1)) g k) = K.add K.one (K.mul (nsm K k K.one) π) := by
      unfold u
      rw [ite_neg' _ _ hne, DLogF.dlog_pw J hpr g hg (g_ne_zero J g hg) k hk, u_pow K π hπ]
    show K.add (u K π J g (pw (ring (J + 1)) g k)) (sumK K (u K π J g) (DLog.pows J g k)) =
      K.add (K.add (nsm K k K.one) K.one) (K.mul (nsm K (tri k + k) K.one) π)
    rw [hu, sum_pows hpr hg k (Nat.le_of_succ_le hk), nsm_add]
    lib_ring

include hπ in
/-- **Σ_a u(a) = 0** when ℓ·1 = 0 and p − 1 = ℓ·2h. -/
theorem sum_u (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1))
    (l h : Nat) (hl : nsm K l K.one = K.zero) (hN : J + 1 = l * (2 * h)) :
    sumK K (u K π J g) (GroupRing.L (J + 1)) = K.zero := by
  show sumK K (u K π J g) (CMInert.allZ (J + 1) (J + 1 + 1)) = K.zero
  rw [DLog.sum_split J K hpr g hg, sum_pows K π hπ J g hpr hg (J + 1) (Nat.le_refl _), tri_val l h J hN]
  have h0 : u K π J g (ring (J + 1)).zero = K.zero := by unfold u; rw [ite_pos' _ _ rfl]
  rw [h0, hN, nsm_mul_nat K l K.one (2 * h), nsm_mul_nat K l K.one (h * J), hl, Teich.nsm_zero, Teich.nsm_zero]
  lib_ring

include hπ in
/-- **J(χ, χ) ≡ −1 (mod (1 − ζ)²)** for χ = ζ^(dlog ·). -/
theorem prim_conc (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1))
    (l h : Nat) (hl : nsm K l K.one = K.zero) (hN : J + 1 = l * (2 * h)) :
    sumK K (fun t => K.mul (u K π J g t) (u K π J g ((ring (J + 1)).add (ring (J + 1)).one ((ring (J + 1)).neg t))))
      (GroupRing.L (J + 1)) = K.neg K.one := by
  apply PrimJ.prim K (J + 1) (u K π J g)
  · unfold u; rw [ite_pos' _ _ rfl]
  · have e : DLogF.dlog J g (ring (J + 1)).one = 0 := DLogF.dlog_pw J hpr g hg (g_ne_zero J g hg) 0 (Nat.zero_lt_succ J)
    unfold u; rw [ite_neg' _ _ (PowerSum.one_ne_zero' J), e]; try rfl
  · intro t s ht hs
    unfold u
    rw [ite_neg' _ _ ht, ite_neg' _ _ hs, u_pow K π hπ, u_pow K π hπ]
    calc K.mul (K.add (K.add K.one (K.mul (nsm K (DLogF.dlog J g t) K.one) π)) (K.neg K.one))
          (K.add (K.add K.one (K.mul (nsm K (DLogF.dlog J g s) K.one) π)) (K.neg K.one))
        = K.mul (K.mul (nsm K (DLogF.dlog J g t) K.one) (nsm K (DLogF.dlog J g s) K.one)) (K.mul π π) := by lib_ring
      _ = K.zero := by rw [hπ]; lib_ring
  · exact sum_u K π hπ J g hpr hg l h hl hN
  · rw [hN, nsm_mul_nat K l K.one (2 * h), hl, Teich.nsm_zero]

end PrimJC

#print axioms PrimJC.double_inj
#print axioms PrimJC.two_tri
#print axioms PrimJC.tri_val
#print axioms PrimJC.u_pow
#print axioms PrimJC.g_ne_zero
#print axioms PrimJC.sum_pows
#print axioms PrimJC.sum_u
#print axioms PrimJC.prim_conc

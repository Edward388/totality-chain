/-
  lang/CycPrim — T49 (general odd ℓ): **the primary element A in the integral group ring ℤ[C_ℓ]**.
  ℓ = m + 1 (odd). The character χ(x) = [dlog x mod ℓ] ∈ ℤ[C_ℓ] (χ(0) = 0) and the ring map
    φ₁ : ℤ[C_ℓ] → Q,   u ↦ Σ_a u(a) (1 + π)^a        (Q any ring with π² = 0, ℓ·1 = 0)
  satisfy φ₁∘χ = (1 + π)^dlog (the character of PrimA), so A = ∏_(i ≤ ℓ−2) J(χ^i, χ)·χ(−1) ∈ ℤ[C_ℓ] has φ₁(A)·p = −1:
  **A·p ≡ −1 modulo (ℓ, (σ − 1)²)**, the primary normalisation of the Gauss sum power for every odd ℓ.
    z_pow        (1 + π)^ℓ = 1
    phi_add, phi_mul, phi_zero, phi_one     φ₁ is a ring map
    phi_delta    u with integer coordinates δ_(b,a) maps to (1 + π)^a
    phi_chi      φ₁(χ x) = (1 + π)^(dlog x) (x ≠ 0), 0 (x = 0)
    cyc_primary  φ₁(A)·p = −1
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.EisBridge
import lang.GEval
import lang.IntCast
import lang.HasseDavenport
import lib.RingTac

namespace CycPrim

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob GEval
open FiniteRecChain (ite_pos' ite_neg')
open LibRing (castZ castN)

variable {Q : Type} (K : CRing Q) (π : Q) (hπ : K.mul π π = K.zero) (m : Nat)

/-- the coefficient map ℤ → Q followed by evaluation at ζ = 1 + π. -/
def phi (u : V Int (m + 1)) : Q := gev K m (K.add K.one π) (gmap LibInt.intR m (castZ K) u)

include hπ in
theorem z_pow (hl : nsm K (m + 1) K.one = K.zero) : pw K (K.add K.one π) (m + 1) = K.one := by
  rw [PrimJC.u_pow K π hπ (m + 1), hl]
  lib_ring

theorem phi_add (u v : V Int (m + 1)) :
    phi K π m ((gring LibInt.intR m).add u v) = K.add (phi K π m u) (phi K π m v) := by
  show gev K m (K.add K.one π) (gmap LibInt.intR m (castZ K) (gadd LibInt.intR m u v)) = _
  rw [gmap_add LibInt.intR m K (castZ K) (fun a b => IntCast.castZ_add K a b), gev_add]
  rfl

include hπ in
theorem phi_mul (hl : nsm K (m + 1) K.one = K.zero) (u v : V Int (m + 1)) :
    phi K π m ((gring LibInt.intR m).mul u v) = K.mul (phi K π m u) (phi K π m v) := by
  show gev K m (K.add K.one π) (gmap LibInt.intR m (castZ K) (gmul LibInt.intR m u v)) = _
  rw [gmap_mul LibInt.intR m K (castZ K) (fun a b => IntCast.castZ_add K a b) (fun a b => HasseDavenport.castZ_mul K a b) rfl,
    gev_mul K m _ (z_pow K π hπ m hl)]
  rfl

theorem phi_zero : phi K π m (gring LibInt.intR m).zero = K.zero := by
  have h := phi_add K π m (gring LibInt.intR m).zero (gring LibInt.intR m).zero
  rw [(gring LibInt.intR m).zero_add] at h
  calc phi K π m (gring LibInt.intR m).zero
      = K.add (K.add (phi K π m (gring LibInt.intR m).zero) (phi K π m (gring LibInt.intR m).zero))
          (K.neg (phi K π m (gring LibInt.intR m).zero)) := by lib_ring
    _ = K.add (phi K π m (gring LibInt.intR m).zero) (K.neg (phi K π m (gring LibInt.intR m).zero)) := by rw [← h]
    _ = K.zero := by lib_ring

/-- an integer vector with coordinates δ_(b,a) maps to (1 + π)^a. -/
theorem phi_delta (u : V Int (m + 1)) (a : Zp m) (hu : ∀ b, castZ K (gt LibInt.intR m u b) = delta K b a) :
    phi K π m u = pw K (K.add K.one π) a.val := by
  show sumK K (fun b => K.mul (gt K m (gmap LibInt.intR m (castZ K) u) b) (pw K (K.add K.one π) b.val)) (L m) = _
  rw [sumK_ext K _ (fun b => K.mul (delta K b a) (pw K (K.add K.one π) b.val)) (fun b => by
    unfold gmap; rw [gt_tb, hu]) (L m)]
  exact pick K _ (CMInert.complete_allZ m K) (fun b => pw K (K.add K.one π) b.val) a

theorem cast_delta (b a : Zp m) : castZ K (delta LibInt.intR b a) = delta K b a := by
  unfold delta
  by_cases h : b = a
  · rw [ite_pos' _ _ h, ite_pos' _ _ h]
    show castZ K 1 = K.one
    show K.add K.one K.zero = K.one
    lib_ring
  · rw [ite_neg' _ _ h, ite_neg' _ _ h]
    rfl

theorem phi_one : phi K π m (gring LibInt.intR m).one = K.one := by
  rw [phi_delta K π m _ (ring m).zero (fun b => by
    show castZ K (gt LibInt.intR m (tb m (fun x => delta LibInt.intR x (ring m).zero)) b) = _
    rw [gt_tb, cast_delta])]
  rfl

variable (j : Nat) (g : Zp (j + 1 + 1))

/-- **the character with values in ℤ[C_ℓ]**: χ(x) = [dlog x mod ℓ], χ(0) = 0. -/
def chi (x : Zp (j + 1 + 1)) : V Int (m + 1) :=
  if x = (ring (j + 1 + 1)).zero then (gring LibInt.intR m).zero else mono LibInt.intR m (mk m (DLogF.dlog (j + 1) g x)) 1

include hπ in
theorem phi_chi (hl : nsm K (m + 1) K.one = K.zero) (x : Zp (j + 1 + 1)) :
    phi K π m (chi m j g x) = PrimJC.u K π (j + 1) g x := by
  unfold chi PrimJC.u
  by_cases hx : x = (ring (j + 1 + 1)).zero
  · rw [ite_pos' _ _ hx, ite_pos' _ _ hx]
    exact phi_zero K π m
  · rw [ite_neg' _ _ hx, ite_neg' _ _ hx,
      phi_delta K π m _ (mk m (DLogF.dlog (j + 1) g x)) (fun b => by
        rw [gt_mono]
        show castZ K (Int.mul 1 (delta LibInt.intR b (mk m (DLogF.dlog (j + 1) g x)))) = _
        rw [show Int.mul 1 (delta LibInt.intR b (mk m (DLogF.dlog (j + 1) g x))) = 1 * delta LibInt.intR b (mk m (DLogF.dlog (j + 1) g x)) from rfl,
          HasseDavenport.castZ_mul, cast_delta]
        show K.mul (K.add K.one K.zero) (delta K b (mk m (DLogF.dlog (j + 1) g x))) = _
        lib_ring)]
    exact pw_md K m _ (z_pow K π hπ m hl) _

include hπ in
/-- **A ∈ ℤ[C_ℓ] is primary**: φ₁(A)·p = −1 for every odd k = 2r + 1 (in particular k = ℓ − 2), p − 1 = ℓ·2h. -/
theorem cyc_primary (r : Nat) (hl : nsm K (m + 1) K.one = K.zero)
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (h : Nat) (hN : j + 1 + 1 = (m + 1) * (2 * h)) :
    K.mul (phi K π m (EisBridge.AA (gring LibInt.intR m) j (chi m j g) (2 * r + 1))) (CharSumGen.Pp K j) = K.neg K.one :=
  EisBridge.a_primary (gring LibInt.intR m) K (phi K π m) (phi_add K π m) (phi_zero K π m) (phi_mul K π hπ m hl)
    (phi_one K π m) π hπ j g (chi m j g) (phi_chi K π hπ m j g hl) hpr hg (m + 1) h hl hN r

end CycPrim

#print axioms CycPrim.z_pow
#print axioms CycPrim.phi_add
#print axioms CycPrim.phi_mul
#print axioms CycPrim.phi_zero
#print axioms CycPrim.phi_delta
#print axioms CycPrim.cast_delta
#print axioms CycPrim.phi_one
#print axioms CycPrim.phi_chi
#print axioms CycPrim.cyc_primary

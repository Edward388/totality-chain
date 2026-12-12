/-
  lang/PrimAlpha2 — T49 (primary elements, step 3): **for primary α the root of unity in A ≡ ±σ^(j₀)B is ±1**.
  In D = 𝔽_ℓ[π]/(π²) with z = 1 + π: φ₁(A) = −1 (A primary, p ≡ 1 mod ℓ), φ₁(B) has π-part 0 when α is primary,
  and φ₁ kills N; comparing π-parts of φ₁(A) = ε·(1 + j₀π)·φ₁(B) gives j₀ = 0.
    castN_D, castZ_snd     integers map to D with π-part 0
    snd_pw                 π-part 0 is stable under powers
    B_snd                  α primary, all d ≠ 0 ⇒ φ₁(B) has π-part 0
    pp_one                 p ≡ 1 (mod ℓ) ⇒ p·1 = 1 in D
    A_val                  φ₁(A) = −1
    j0_zero                A ≡ ε σ^(j₀) B (mod N) ⇒ j₀ = 0
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.PrimAlpha1
import lang.PhzModN
import lang.SymB1
import lib.RingTac
import lib.Semi

namespace PrimAlpha2

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open LibRing (castZ castN)

variable (n : Nat)

theorem castN_D : ∀ k, castN (PrimAlpha1.D n) k = (castN (ring (n + 1)) k, (ring (n + 1)).zero)
  | 0 => rfl
  | k + 1 => by
    show (PrimAlpha1.D n).add (PrimAlpha1.D n).one (castN (PrimAlpha1.D n) k) = _
    rw [castN_D k]
    show ((ring (n + 1)).add (ring (n + 1)).one (castN (ring (n + 1)) k), (ring (n + 1)).add (ring (n + 1)).zero (ring (n + 1)).zero)
      = ((ring (n + 1)).add (ring (n + 1)).one (castN (ring (n + 1)) k), (ring (n + 1)).zero)
    exact DualL.dext rfl (by lib_ring)

theorem castZ_snd : ∀ ε : Int, (castZ (PrimAlpha1.D n) ε).2 = (ring (n + 1)).zero
  | .ofNat k => by
    show (castN (PrimAlpha1.D n) k).2 = _
    rw [castN_D]
  | .negSucc k => by
    show ((PrimAlpha1.D n).neg (castN (PrimAlpha1.D n) (k + 1))).2 = _
    rw [castN_D]
    show (ring (n + 1)).neg (ring (n + 1)).zero = (ring (n + 1)).zero
    lib_ring

theorem snd_pw (x : Zp (n + 1) × Zp (n + 1)) (hx : x.2 = (ring (n + 1)).zero) :
    ∀ e, (pw (PrimAlpha1.D n) x e).2 = (ring (n + 1)).zero
  | 0 => rfl
  | e + 1 => DualL.snd_mul_zero (ring (n + 1)) _ _ (snd_pw x hx e) hx

variable (hℓ : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1)

include hℓ in
/-- **φ₁(B) has π-part 0** for primary α. -/
theorem B_snd (α : V Int (n + 1 + 1)) (hα : PrimAlpha1.Prim n α) : ∀ qs, SymB1.NZ n qs →
    (PhzPw.evBp (PrimAlpha1.D n) (n + 1) (PrimAlpha1.z n) (StickBB.ents (n + 1) α qs)).2 = (ring (n + 1)).zero
  | [], _ => rfl
  | q :: qs, ⟨hq, hqs⟩ => by
    have h1 := (PrimAlpha1.prim_gsig n _ q.1 (SymB1.inv_ne n hℓ q.1 hq) α hα).1
    have h2 := (PrimAlpha1.prim_gsig n _ _ (SymB1.inv_ne n hℓ _ (SymB1.ed_ne n q.1 hq)) α hα).1
    exact DualL.snd_mul_zero (ring (n + 1)) _ _
      (DualL.snd_mul_zero (ring (n + 1)) _ _ (snd_pw n _ h1 q.2.1) (snd_pw n _ h2 q.2.2)) (B_snd α hα qs hqs)

/-- **p·1 = 1 in D** when p = ℓ·(2h) + 1. -/
theorem pp_one (j h : Nat) (hN : j + 1 + 1 = (n + 1 + 1) * (2 * h)) :
    CharSumGen.Pp (PrimAlpha1.D n) j = (PrimAlpha1.D n).one := by
  rw [NthEis.pp_nsm, PrimAlpha1.nsm_D]
  show (nsm (ring (n + 1)) (j + 1 + 1 + 1) (ring (n + 1)).one, (ring (n + 1)).zero) = ((ring (n + 1)).one, (ring (n + 1)).zero)
  rw [show j + 1 + 1 + 1 = (n + 1 + 1) * (2 * h) + 1 by rw [← hN]]
  show ((ring (n + 1)).add (nsm (ring (n + 1)) ((n + 1 + 1) * (2 * h)) (ring (n + 1)).one) (ring (n + 1)).one, (ring (n + 1)).zero) = _
  rw [PrimAlpha1.nu_mul, ZMod.char_p (n + 1)]
  exact DualL.dext (by lib_ring) rfl

/-- **φ₁(A) = −1** (A of odd degree k = 2r + 1, p − 1 = ℓ·2h). -/
theorem A_val (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (h : Nat) (hN : j + 1 + 1 = (n + 1 + 1) * (2 * h))
    (k r : Nat) (hk : k = 2 * r + 1) :
    CycEis.phz (PrimAlpha1.D n) (n + 1) (PrimAlpha1.z n)
        (EisBridge.AA (gring LibInt.intR (n + 1)) j (CycPrim.chi (n + 1) j g) k) = (PrimAlpha1.D n).neg (PrimAlpha1.D n).one := by
  subst hk
  have e := CycPrim.cyc_primary (PrimAlpha1.D n) (DualL.pi (ring (n + 1))) (DualL.pi_sq (ring (n + 1))) (n + 1) j g r
    (PrimAlpha1.hl_D n) hpr hg h hN
  rw [pp_one n j h hN] at e
  rw [← e]
  show _ = (PrimAlpha1.D n).mul _ (PrimAlpha1.D n).one
  exact (((PrimAlpha1.D n).mul_comm _ _).trans ((PrimAlpha1.D n).one_mul _)).symm

/-- **j₀ = 0 for primary α**: φ₁(A) = −1, A ≡ ε σ^(j₀) B (mod N), φ₁(B) with π-part 0 ⇒ j₀ = 0. -/
theorem j0_zero (h : Nat) (hh : n + 1 = h + h) (A B : V Int (n + 1 + 1))
    (hA : CycEis.phz (PrimAlpha1.D n) (n + 1) (PrimAlpha1.z n) A = (PrimAlpha1.D n).neg (PrimAlpha1.D n).one)
    (hB : (CycEis.phz (PrimAlpha1.D n) (n + 1) (PrimAlpha1.z n) B).2 = (ring (n + 1)).zero)
    (jj : Zp (n + 1)) (ε : Int)
    (hmod : ModN.ModN (n + 1) A (gmul LibInt.intR (n + 1) (mono LibInt.intR (n + 1) jj ε) B)) :
    jj = (ring (n + 1)).zero := by
  have e := PhzModN.phz_modn (PrimAlpha1.D n) (n + 1) (PrimAlpha1.z n) (PrimAlpha1.sum_z n h hh) _ _ hmod
  rw [hA] at e
  have e2 : CycEis.phz (PrimAlpha1.D n) (n + 1) (PrimAlpha1.z n) (gmul LibInt.intR (n + 1) (mono LibInt.intR (n + 1) jj ε) B)
      = (PrimAlpha1.D n).mul ((PrimAlpha1.D n).mul (castZ (PrimAlpha1.D n) ε) ((ring (n + 1)).one, jj))
          (CycEis.phz (PrimAlpha1.D n) (n + 1) (PrimAlpha1.z n) B) := by
    show CycEis.phz (PrimAlpha1.D n) (n + 1) (PrimAlpha1.z n) ((gring LibInt.intR (n + 1)).mul (mono LibInt.intR (n + 1) jj ε) B) = _
    rw [CycEis.phz_mul (PrimAlpha1.D n) (n + 1) _ (PrimAlpha1.z_ell n), PhzModN.phz_mono, PrimAlpha1.z_pw, ZMod.every_elem]
  rw [e2] at e
  have hX := castZ_snd n ε
  generalize castZ (PrimAlpha1.D n) ε = X at e hX
  generalize CycEis.phz (PrimAlpha1.D n) (n + 1) (PrimAlpha1.z n) B = Y at e hB
  have hf := congrArg Prod.fst e
  have hs := congrArg Prod.snd e
  change (ring (n + 1)).neg (ring (n + 1)).one
      = (ring (n + 1)).mul ((ring (n + 1)).mul X.1 (ring (n + 1)).one) Y.1 at hf
  change (ring (n + 1)).neg (ring (n + 1)).zero
      = (ring (n + 1)).add ((ring (n + 1)).mul ((ring (n + 1)).mul X.1 (ring (n + 1)).one) Y.2)
          ((ring (n + 1)).mul ((ring (n + 1)).add ((ring (n + 1)).mul X.1 jj) ((ring (n + 1)).mul X.2 (ring (n + 1)).one)) Y.1) at hs
  rw [hX, hB] at hs
  calc jj = (ring (n + 1)).neg ((ring (n + 1)).mul jj ((ring (n + 1)).neg (ring (n + 1)).one)) := by lib_ring
    _ = (ring (n + 1)).neg ((ring (n + 1)).mul jj ((ring (n + 1)).mul ((ring (n + 1)).mul X.1 (ring (n + 1)).one) Y.1)) := by
        rw [← hf]
    _ = (ring (n + 1)).neg ((ring (n + 1)).add ((ring (n + 1)).mul ((ring (n + 1)).mul X.1 (ring (n + 1)).one) (ring (n + 1)).zero)
          ((ring (n + 1)).mul ((ring (n + 1)).add ((ring (n + 1)).mul X.1 jj) ((ring (n + 1)).mul (ring (n + 1)).zero (ring (n + 1)).one)) Y.1)) := by
        lib_ring
    _ = (ring (n + 1)).neg ((ring (n + 1)).neg (ring (n + 1)).zero) := by rw [← hs]
    _ = (ring (n + 1)).zero := by lib_ring

end PrimAlpha2

#print axioms PrimAlpha2.castN_D
#print axioms PrimAlpha2.castZ_snd
#print axioms PrimAlpha2.snd_pw
#print axioms PrimAlpha2.B_snd
#print axioms PrimAlpha2.pp_one
#print axioms PrimAlpha2.A_val
#print axioms PrimAlpha2.j0_zero

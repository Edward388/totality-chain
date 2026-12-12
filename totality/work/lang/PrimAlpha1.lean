/-
  lang/PrimAlpha1 — T49 (primary elements, step 2): **evaluation at ζ = 1 + π in D = 𝔽_ℓ[π]/(π²)**.
  ℓ = n + 2 prime, F = 𝔽_ℓ, D = F[π]/(π²), z = 1 + π, φ₁ = φ_z : ℤ[C_ℓ] → D.
    nsm_D        k·1 = (k·1, 0) in D
    hl_D         ℓ·1 = 0 in D
    z_ell        z^ℓ = 1
    z_pw         z^k = (1, k·1)
    sum_rng      Σ_(i<k) z^i = (k·1, tri(k)·1)
    sum_z        Σ_b z^b = 0 (ℓ odd)
    psi_z        z^c = ψ_c(z)
    phz_psi      φ₁(σ(d) v) = ψ_c(φ₁(v))      (c·d = 1)
    Prim         v is primary :⟺ the π-part of φ₁(v) is 0  (Σ_i i·v(i) ≡ 0 mod ℓ)
    prim_gsig    v primary ⇒ σ(d) v primary with the same constant part
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.DualL
import lang.CycTau
import lang.CycGalEv
import lang.PrimJC
import lib.RingTac
import lib.Semi

namespace PrimAlpha1

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable (n : Nat)

/-- D = 𝔽_ℓ[π]/(π²). -/
abbrev D := DualL.dring (ring (n + 1))
/-- z = 1 + π. -/
def z : Zp (n + 1) × Zp (n + 1) := (D n).add (D n).one (DualL.pi (ring (n + 1)))

theorem nsm_D : ∀ k, nsm (D n) k (D n).one = (nsm (ring (n + 1)) k (ring (n + 1)).one, (ring (n + 1)).zero)
  | 0 => rfl
  | k + 1 => by
    rw [show nsm (D n) (k + 1) (D n).one = (D n).add (nsm (D n) k (D n).one) (D n).one from rfl, nsm_D k]
    show ((ring (n + 1)).add (nsm (ring (n + 1)) k (ring (n + 1)).one) (ring (n + 1)).one,
        (ring (n + 1)).add (ring (n + 1)).zero (ring (n + 1)).zero)
      = ((ring (n + 1)).add (nsm (ring (n + 1)) k (ring (n + 1)).one) (ring (n + 1)).one, (ring (n + 1)).zero)
    exact DualL.dext rfl (by lib_ring)

theorem hl_D : nsm (D n) (n + 1 + 1) (D n).one = (D n).zero := by
  rw [nsm_D, ZMod.char_p (n + 1)]
  rfl

theorem z_ell : pw (D n) (z n) (n + 1 + 1) = (D n).one :=
  CycPrim.z_pow (D n) (DualL.pi (ring (n + 1))) (DualL.pi_sq (ring (n + 1))) (n + 1) (hl_D n)

theorem z_pw : ∀ k, pw (D n) (z n) k = ((ring (n + 1)).one, nsm (ring (n + 1)) k (ring (n + 1)).one)
  | 0 => rfl
  | k + 1 => by
    show (D n).mul (pw (D n) (z n) k) (z n) = _
    rw [z_pw k]
    show ((ring (n + 1)).mul (ring (n + 1)).one ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).zero),
        (ring (n + 1)).add ((ring (n + 1)).mul (ring (n + 1)).one ((ring (n + 1)).add (ring (n + 1)).zero (ring (n + 1)).one))
          ((ring (n + 1)).mul (nsm (ring (n + 1)) k (ring (n + 1)).one) ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).zero)))
      = ((ring (n + 1)).one, (ring (n + 1)).add (nsm (ring (n + 1)) k (ring (n + 1)).one) (ring (n + 1)).one)
    exact DualL.dext (by lib_ring) (by lib_ring)

theorem nu_add (a : Nat) : ∀ b, nsm (ring (n + 1)) (a + b) (ring (n + 1)).one
    = (ring (n + 1)).add (nsm (ring (n + 1)) a (ring (n + 1)).one) (nsm (ring (n + 1)) b (ring (n + 1)).one)
  | 0 => by
    show nsm (ring (n + 1)) a (ring (n + 1)).one = (ring (n + 1)).add (nsm (ring (n + 1)) a (ring (n + 1)).one) (ring (n + 1)).zero
    lib_ring
  | b + 1 => by
    show (ring (n + 1)).add (nsm (ring (n + 1)) (a + b) (ring (n + 1)).one) (ring (n + 1)).one
      = (ring (n + 1)).add (nsm (ring (n + 1)) a (ring (n + 1)).one)
          ((ring (n + 1)).add (nsm (ring (n + 1)) b (ring (n + 1)).one) (ring (n + 1)).one)
    rw [nu_add a b]
    lib_ring

theorem nu_mul (a : Nat) : ∀ b, nsm (ring (n + 1)) (a * b) (ring (n + 1)).one
    = (ring (n + 1)).mul (nsm (ring (n + 1)) a (ring (n + 1)).one) (nsm (ring (n + 1)) b (ring (n + 1)).one)
  | 0 => by
    show (ring (n + 1)).zero = (ring (n + 1)).mul (nsm (ring (n + 1)) a (ring (n + 1)).one) (ring (n + 1)).zero
    lib_ring
  | b + 1 => by
    show nsm (ring (n + 1)) (a * b + a) (ring (n + 1)).one
      = (ring (n + 1)).mul (nsm (ring (n + 1)) a (ring (n + 1)).one)
          ((ring (n + 1)).add (nsm (ring (n + 1)) b (ring (n + 1)).one) (ring (n + 1)).one)
    rw [nu_add n (a * b) a, nu_mul a b]
    lib_ring

theorem sum_rng : ∀ k, sumK (D n) (fun i => pw (D n) (z n) i) (CycUnit.rng k)
    = (nsm (ring (n + 1)) k (ring (n + 1)).one, nsm (ring (n + 1)) (PrimJC.tri k) (ring (n + 1)).one)
  | 0 => rfl
  | k + 1 => by
    show sumK (D n) (fun i => pw (D n) (z n) i) (CycUnit.rng k ++ [k]) = _
    rw [sumK_append, sum_rng k]
    show (D n).add _ ((D n).add (pw (D n) (z n) k) (D n).zero) = _
    rw [z_pw]
    show ((ring (n + 1)).add (nsm (ring (n + 1)) k (ring (n + 1)).one) ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).zero),
        (ring (n + 1)).add (nsm (ring (n + 1)) (PrimJC.tri k) (ring (n + 1)).one)
          ((ring (n + 1)).add (nsm (ring (n + 1)) k (ring (n + 1)).one) (ring (n + 1)).zero))
      = ((ring (n + 1)).add (nsm (ring (n + 1)) k (ring (n + 1)).one) (ring (n + 1)).one,
          nsm (ring (n + 1)) (PrimJC.tri k + k) (ring (n + 1)).one)
    rw [nu_add n (PrimJC.tri k) k]
    exact DualL.dext (by lib_ring) (by lib_ring)

/-- **Σ_b z^b = 0** in D (ℓ = 2h + 1). -/
theorem sum_z (h : Nat) (hh : n + 1 = h + h) :
    sumK (D n) (fun b : Zp (n + 1) => pw (D n) (z n) b.val) (L (n + 1)) = (D n).zero := by
  show sumK (D n) (fun b : Zp (n + 1) => pw (D n) (z n) b.val) (CMInert.allZ (n + 1) (n + 1 + 1)) = _
  rw [CycUnit.sum_allZ (n + 1) (D n) _ (n + 1 + 1)]
  have e1 : sumK (D n) (fun i => pw (D n) (z n) (md (n + 1) i)) (CycUnit.rng (n + 1 + 1))
      = sumK (D n) (fun i => pw (D n) (z n) i) (CycUnit.rng (n + 1 + 1)) :=
    sumK_ext (D n) _ _ (fun i => GEval.pw_md (D n) (n + 1) _ (z_ell n) i) _
  refine Eq.trans e1 ?_
  rw [sum_rng]
  have ht : PrimJC.tri (n + 1 + 1) = (n + 1 + 1) * h :=
    PrimJC.double_inj _ _ ((PrimJC.two_tri (n + 1)).trans (by rw [hh]; lib_nat))
  rw [ht, nu_mul, ZMod.char_p (n + 1)]
  exact DualL.dext rfl (by lib_ring)

/-- **z^c = ψ_c(z)**. -/
theorem psi_z (c : Zp (n + 1)) : pw (D n) (z n) c.val = DualL.psi (ring (n + 1)) c (z n) := by
  rw [z_pw, ZMod.every_elem]
  show _ = ((ring (n + 1)).add (ring (n + 1)).one (ring (n + 1)).zero,
      (ring (n + 1)).mul c ((ring (n + 1)).add (ring (n + 1)).zero (ring (n + 1)).one))
  exact DualL.dext (by lib_ring) (by lib_ring)

/-- **φ₁(σ(d) v) = ψ_c(φ₁(v))** for c·d = 1. -/
theorem phz_psi (c d : Zp (n + 1)) (hcd : (ring (n + 1)).mul c d = (ring (n + 1)).one) (v : V Int (n + 1 + 1)) :
    CycEis.phz (D n) (n + 1) (z n) (CycGal.gsig LibInt.intR (n + 1) d v)
      = DualL.psi (ring (n + 1)) c (CycEis.phz (D n) (n + 1) (z n) v) := by
  rw [CycGalEv.phz_gsig (D n) (n + 1) (z n) (z_ell n) c d hcd v, psi_z]
  exact (CycTau.hom_phz (D n) (D n) (DualL.psi (ring (n + 1)) c) (DualL.psi_add (ring (n + 1)) c)
    (DualL.psi_mul (ring (n + 1)) c) (DualL.psi_one (ring (n + 1)) c) (n + 1) (z n) v).symm

/-- v is primary: the π-part of φ₁(v) vanishes. -/
def Prim (v : V Int (n + 1 + 1)) : Prop := (CycEis.phz (D n) (n + 1) (z n) v).2 = (ring (n + 1)).zero

theorem prim_gsig (c d : Zp (n + 1)) (hcd : (ring (n + 1)).mul c d = (ring (n + 1)).one) (v : V Int (n + 1 + 1))
    (hv : Prim n v) :
    Prim n (CycGal.gsig LibInt.intR (n + 1) d v) ∧
      (CycEis.phz (D n) (n + 1) (z n) (CycGal.gsig LibInt.intR (n + 1) d v)).1 = (CycEis.phz (D n) (n + 1) (z n) v).1 := by
  unfold Prim at hv ⊢
  rw [phz_psi n c d hcd v]
  refine ⟨?_, rfl⟩
  show (ring (n + 1)).mul c (CycEis.phz (D n) (n + 1) (z n) v).2 = _
  rw [hv]
  lib_ring

end PrimAlpha1

#print axioms PrimAlpha1.nsm_D
#print axioms PrimAlpha1.hl_D
#print axioms PrimAlpha1.z_ell
#print axioms PrimAlpha1.z_pw
#print axioms PrimAlpha1.nu_add
#print axioms PrimAlpha1.nu_mul
#print axioms PrimAlpha1.sum_rng
#print axioms PrimAlpha1.sum_z
#print axioms PrimAlpha1.psi_z
#print axioms PrimAlpha1.phz_psi
#print axioms PrimAlpha1.prim_gsig

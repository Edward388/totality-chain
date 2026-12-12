/-
  lang/CycFq — T49 (every prime ℓ = k + 2, every prime q ≠ ℓ, p): **Eisenstein's relation for the primary element
  A ∈ ℤ[C_ℓ] over E = 𝔽_q[C_ℓ]/(N) = 𝔽_q[x]/(Φ_ℓ)**, with no field extension and no hypothesis on u:
    small_ne     c + 1 < ℓ ⇒ (c + 1)·1 ≠ 0 in 𝔽_ℓ
    cyc_eis_fq   ψ_u(q^(−e)) = φ_u(A)^M in 𝔽_q[C_ℓ]/(N), u = [σ], when q^e = ℓM + 1, (q − 1) | M, p ≢ 0 (mod q)
  where A = ∏_(i ≤ ℓ−2) J(χ^i, χ)·χ(−1) ∈ ℤ[C_ℓ] is primary by CycPrim (A·p ≡ −1 modulo (ℓ, (σ − 1)²)).
  This is χ_p(q)^(−e) ≡ A^((q^e−1)/ℓ) (mod q) — Eisenstein's relation for every odd prime ℓ (ℓ = 5: Quint19).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.CycEis
import lang.CycUnit

namespace CycFq

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

/-- (c + 1)·1 ≠ 0 in 𝔽_ℓ for c + 1 < ℓ. -/
theorem small_ne (k c : Nat) (hc : c + 1 < k + 1 + 1) :
    nsm (ring (k + 1)) (c + 1) (ring (k + 1)).one ≠ (ring (k + 1)).zero := fun h => by
  have e : c + 1 = 0 :=
    (md_small (k + 1) (c + 1) hc).symm.trans ((nsm_one_val (k + 1) (c + 1)).symm.trans (congrArg Subtype.val h))
  exact Nat.noConfusion e

/-- **Eisenstein's relation over 𝔽_q[C_ℓ]/(N)**. -/
theorem cyc_eis_fq (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (k t : Nat) (hℓ : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hN : j + 1 + 1 = (k + 2) * (t + 1))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ e = (k + 2) * M + 1)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs : M = (k' + 1) * s) :
    CycChar.psi (j + 1) g (CycRing.cyc (ring (k' + 1)) (k + 1)) (CycUnit.u (ring (k' + 1)) (k + 1))
        (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) =
      pw (CycRing.cyc (ring (k' + 1)) (k + 1))
        (CycEis.phz (CycRing.cyc (ring (k' + 1)) (k + 1)) (k + 1) (CycUnit.u (ring (k' + 1)) (k + 1))
          (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k)) M :=
  CycEis.cyc_eis (CycRing.cyc (ring (k' + 1)) (k + 1)) j g hpr hg k t hN (CycUnit.u (ring (k' + 1)) (k + 1))
    (CycUnit.u_ell (ring (k' + 1)) (k + 1))
    (fun c hc => CycUnit.gs_u (ring (k' + 1)) k hℓ (c + 1) (small_ne k c (Nat.succ_lt_succ hc)))
    k' hq (CycUnit.cyc_char (ring (k' + 1)) (k + 1) (k' + 1 + 1) (ZMod.char_p (k' + 1))) e hQ M hqn
    (CycUnit.iota (ring (k' + 1)) (k + 1)) (CycUnit.iota_add (ring (k' + 1)) (k + 1)) (CycUnit.iota_mul (ring (k' + 1)) (k + 1))
    (CycUnit.iota_one (ring (k' + 1)) (k + 1)) (CycUnit.iota_zero (ring (k' + 1)) (k + 1)) hp s hs

end CycFq

#print axioms CycFq.small_ne
#print axioms CycFq.cyc_eis_fq

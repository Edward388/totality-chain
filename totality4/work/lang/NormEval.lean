/-
  lang/NormEval — T49 (general primary α, step (O1')): **the evaluations of α at the primes above p multiply to
  the evaluation of its norm**, and a norm-p element is divisible by exactly one P_c, once.
  ℓ = m + 1, V = ℤ[C_ℓ], σ_d = CycGal.gsig d, ps = list of pairs (c, d) with c·d = 1 in 𝔽_ℓ.
    nrm ps v        Π_((c,d) ∈ ps) σ_d(v)                     (the norm when ps runs over all of 𝔽_ℓ^×)
    evs ps v        the list (φ_(z^c)(v))_((c,d) ∈ ps)
    eval_norm       φ_z(nrm ps v) = Π evs ps v                 (CycGalEv.phz_gsig, CycEis.phz_mul)
    phz_nsm         φ_z(n·1) = n·1
    norm_p_one      in ℤ/p² at a root z with z^ℓ = 1: nrm ps α = p·1 ⇒ exactly one φ_(z^c)(α) is ≡ 0 (mod p)
                    (lang/ExactP2; test work/data/t49/normp_test.py)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycGalEv
import lang.ExactP2

namespace NormEval

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

def AllInv (m : Nat) : List (Zp m × Zp m) → Prop
  | [] => True
  | p :: ps => (ring m).mul p.1 p.2 = (ring m).one ∧ AllInv m ps

def nrm (m : Nat) (v : V Int (m + 1)) : List (Zp m × Zp m) → V Int (m + 1)
  | [] => (gring LibInt.intR m).one
  | p :: ps => (gring LibInt.intR m).mul (CycGal.gsig LibInt.intR m p.2 v) (nrm m v ps)

def evs {S : Type} (E : CRing S) (m : Nat) (z : S) (v : V Int (m + 1)) (ps : List (Zp m × Zp m)) : List S :=
  ps.map (fun p => CycEis.phz E m (pw E z p.1.val) v)

/-- **φ_z(Π σ_d v) = Π φ_(z^c)(v)**. -/
theorem eval_norm {S : Type} (E : CRing S) (m : Nat) (z : S) (hz : pw E z (m + 1) = E.one) (v : V Int (m + 1)) :
    ∀ ps, AllInv m ps → CycEis.phz E m z (nrm m v ps) = ExactOne.pr E (evs E m z v ps)
  | [], _ => CycEis.phz_one E m z
  | p :: ps, ⟨h1, h2⟩ => by
    show CycEis.phz E m z ((gring LibInt.intR m).mul (CycGal.gsig LibInt.intR m p.2 v) (nrm m v ps))
      = E.mul (CycEis.phz E m (pw E z p.1.val) v) (ExactOne.pr E (evs E m z v ps))
    rw [CycEis.phz_mul E m z hz, CycGalEv.phz_gsig E m z hz p.1 p.2 h1 v, eval_norm E m z hz v ps h2]

theorem phz_nsm {S : Type} (E : CRing S) (m : Nat) (z : S) :
    ∀ n, CycEis.phz E m z (nsm (gring LibInt.intR m) n (gring LibInt.intR m).one) = nsm E n E.one
  | 0 => CycEis.phz_zero E m z
  | n + 1 => by
    show CycEis.phz E m z ((gring LibInt.intR m).add (nsm (gring LibInt.intR m) n (gring LibInt.intR m).one)
        (gring LibInt.intR m).one) = E.add (nsm E n E.one) E.one
    rw [CycEis.phz_add, phz_nsm E m z n, CycEis.phz_one]

/-- **a norm-p element is divisible by exactly one P_c**: in ℤ/p² (M + 1 = p², p = J + 2), z^ℓ = 1,
  nrm ps α = p·1 ⇒ exactly one evaluation φ_(z^c)(α), (c, d) ∈ ps, reduces to 0 mod p. -/
theorem norm_p_one (J M : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
    (hM : M + 1 = (J + 1 + 1) * (J + 1 + 1)) (m : Nat) (z : Zp M) (hz : pw (ring M) z (m + 1) = (ring M).one)
    (α : V Int (m + 1)) (ps : List (Zp m × Zp m)) (hps : AllInv m ps)
    (hN : nrm m α ps = nsm (gring LibInt.intR m) (J + 1 + 1) (gring LibInt.intR m).one) :
    ExactOne.cnt (ExactP2.d J M) (evs (ring M) m z α ps) = 1 := by
  apply ExactP2.exact_one_p2 J M hpr hM
  rw [← eval_norm (ring M) m z hz α ps hps, hN, phz_nsm]
  rfl

end NormEval

#print axioms NormEval.eval_norm
#print axioms NormEval.phz_nsm
#print axioms NormEval.norm_p_one

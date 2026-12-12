/-
  lang/ChiBridge — T51 / G4 (b1) at all n, (w3) input: **the Legendre symbol χ_q(−11) of lang/CountP equals the
  residue character chi11(q) of lang/RgPPAll** for every odd prime q ≠ 11 (quadratic reciprocity at p = 11):
    nsm_ne'      q ≢ 0 (mod 11) ⇒ q·1 ≠ 0 in 𝔽₁₁
    pstar_ne'    q ≠ 11 ⇒ p* = −11 ≠ 0 in 𝔽_q
    chi11_inert  χ₁₁(q) = −1 for q ≡ 2, 6, 7, 8, 10 (mod 11)
    eleven_eq    CountP.eleven = 11 in 𝔽_q
    chi_bridge   χ_q(−11) = chi11 q
  Lean 4 core only, proofs by hand (lib_ring), concrete residues by rfl, no axioms.
-/
import lang.RgPPAll
import lang.CountP

namespace ChiBridge

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QChar

theorem nsm_ne' (q : Nat) (h11 : md 10 q ≠ 0) :
    nsm (ring (2 * 4 + 1 + 1)) q (ring (2 * 4 + 1 + 1)).one ≠ (ring (2 * 4 + 1 + 1)).zero := by
  intro e
  exact h11 ((nsm_one_val 10 q).symm.trans (congrArg Subtype.val e))

theorem pstar_ne' (r : Nat) (_hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1)
    (h11 : md 10 (2 * r + 1 + 1 + 1) ≠ 0) : GaussQR.P 4 r ≠ (ring (2 * r + 1 + 1)).zero := by
  intro e
  rw [Sq11.pstar11] at e
  have e2 : mk (2 * r + 1 + 1) 11 = (ring (2 * r + 1 + 1)).zero := by
    rw [← neg_neg' (ring (2 * r + 1 + 1)) (mk (2 * r + 1 + 1) 11), e]
    exact (neg_unique (ring (2 * r + 1 + 1)) _ _ ((ring (2 * r + 1 + 1)).zero_add (ring (2 * r + 1 + 1)).zero)).symm
  have hv := congrArg Subtype.val e2
  rw [Sq11.mk_v, Sq11.zero_v] at hv
  have hd : Dv (2 * r + 1 + 1 + 1) 11 := md_zero_dv (2 * r + 1 + 1) 11 hv
  rcases Sq11.prime11 (2 * r + 1 + 1 + 1) hd with e1 | e11
  · exact Nat.noConfusion (Nat.succ.inj e1)
  · rw [e11] at h11
    exact h11 rfl

theorem chi11_inert (q : Nat) (h : Dich11.Inert q) :
    chi 4 (nsm (ring (2 * 4 + 1 + 1)) q (ring (2 * 4 + 1 + 1)).one) = -1 := by
  rw [Sq11.nsm_q, Sq11.mk_md]
  rcases h with e | e | e | e | e <;> rw [e] <;> exact rfl

set_option maxHeartbeats 0 in
theorem eleven_eq (m : Nat) : CountP.eleven m = mk (2 * m + 1 + 1) 11 := by
  have e : CountP.eleven m = nsm (ring (2 * m + 1 + 1)) 11 (ring (2 * m + 1 + 1)).one := by
    show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul
        ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)
          ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))
        ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one
          ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))
        ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)
      = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add
        ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add
        ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero
        (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one)
        (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one)
        (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one
    lib_ring
  rw [e]
  exact Subtype.ext (show (nsm (ring (2 * m + 1 + 1)) 11 (ring (2 * m + 1 + 1)).one).val = (mk (2 * m + 1 + 1) 11).val
    from nsm_one_val (2 * m + 1 + 1) 11)

theorem chi_bridge (r : Nat) (hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1)
    (h11 : md 10 (2 * r + 1 + 1 + 1) ≠ 0) :
    chi r ((ring (2 * r + 1 + 1)).neg (CountP.eleven r)) = RgPPAll.chi11 (2 * r + 1 + 1 + 1) := by
  have hqr := GaussQR.qr_gauss 4 r Sq11.prime11 hq (nsm_ne' _ h11) (pstar_ne' r hq h11)
  rw [Sq11.pstar11] at hqr
  rw [eleven_eq, ← hqr]
  rcases Dich11.dichotomy _ h11 with hres | hin
  · rw [Sq11.chi11_res _ hres]
    exact (ite_pos' 1 (-1) hres).symm
  · rw [chi11_inert _ hin]
    exact (ite_neg' 1 (-1) (fun hr => Dich11.not_res _ hin hr)).symm

end ChiBridge

#print axioms ChiBridge.nsm_ne'
#print axioms ChiBridge.pstar_ne'
#print axioms ChiBridge.chi11_inert
#print axioms ChiBridge.eleven_eq
#print axioms ChiBridge.chi_bridge

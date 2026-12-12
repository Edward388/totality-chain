/-
  lang/CycAPall — T49/T53 (prime ℓ = k + 2): **the primary element A ∈ ℤ[C_ℓ] lies in P_c for every 1 ≤ c ≤ ℓ − 2**
  (CycAPt with the inverse index of CycInv; c = (c' + 1)·1, z = (g^n)^1):
    cyc_A_Pc_all   ι_(z^c)(A) = 0
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycAPt
import lang.CycInv

namespace CycAPall

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

theorem cyc_A_Pc_all (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (k n c' : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hn : 1 ≤ n)
    (hℓ : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hc : c' + 1 + 1 + 1 ≤ k + 2) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1)
        (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
          (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one).val)
        (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k) = (ring (j + 1 + 1)).zero := by
  obtain ⟨i, q, hi, hik⟩ := CycInv.inv_index k c' hℓ hc
  have hc0 := CycFq.small_ne k c' (Nat.le_trans (Nat.le_succ (c' + 1 + 1)) hc)
  have hinv := ZMod.inv_exists k hℓ (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one) hc0
  exact CycAPt.cyc_A_Pc j g hpr hg k n c' i q hN hn hc hi hik (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one)
    (pw (ring (k + 1)) (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one) k)
    ((show (ring (k + 1)).mul (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one) (pw (ring (k + 1)) (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one) k) =
      (ring (k + 1)).mul (pw (ring (k + 1)) (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one) k) (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one) by lib_ring).trans hinv)
    rfl

end CycAPall

#print axioms CycAPall.cyc_A_Pc_all

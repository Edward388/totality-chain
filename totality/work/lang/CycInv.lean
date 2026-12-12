/-
  lang/CycInv — T49 (prime ℓ = k + 2): **inverses of 1 ≤ c ≤ ℓ − 2 modulo ℓ stay in 1 … ℓ − 2**:
    inv_index    ∃ i q, c·(i + 1) = 1 + ℓq and i + 1 ≤ ℓ − 2
  (the index hypothesis of CycAPt.cyc_A_Pc; the inverse ℓ − 1 would force c ≡ −1).
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycFq
import lang.PowerSum
import lib.Semi

namespace CycInv

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

theorem inv_index (k c' : Nat) (hℓ : ∀ d, Dv d (k + 1 + 1) → d = 1 ∨ d = k + 1 + 1) (hc : c' + 1 + 1 + 1 ≤ k + 2) :
    ∃ i q, (c' + 1) * (i + 1) = 0 + 1 + (k + 1 + 1) * q ∧ i + 1 ≤ k := by
  have hlt : c' + 1 < k + 1 + 1 := Nat.le_trans (Nat.le_succ (c' + 1 + 1)) hc
  have hc0 := CycFq.small_ne k c' hlt
  have hi := ZMod.inv_exists k hℓ (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one) hc0
  have hcv : (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one).val = c' + 1 :=
    (nsm_one_val (k + 1) (c' + 1)).trans (md_small (k + 1) (c' + 1) hlt)
  generalize pw (ring (k + 1)) (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one) k = d at hi
  have hd0 : d.val ≠ 0 := fun h => by
    have e : d = (ring (k + 1)).zero := Subtype.ext h
    rw [e] at hi
    exact PowerSum.one_ne_zero' k (hi.symm.trans (by lib_ring))
  have h1 : md (k + 1) (d.val * (c' + 1)) = 1 := by
    have e := congrArg Subtype.val hi
    rw [show ((ring (k + 1)).mul d (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one)).val =
      md (k + 1) (d.val * (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one).val) from rfl, hcv] at e
    exact e.trans (md_small (k + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ k)))
  cases hv : d.val with
  | zero => exact absurd hv hd0
  | succ i =>
    rw [hv] at h1
    obtain ⟨q, hq⟩ := md_spec (k + 1) ((i + 1) * (c' + 1))
    rw [h1] at hq
    refine ⟨i, q, ?_, ?_⟩
    · rw [show (c' + 1) * (i + 1) = (i + 1) * (c' + 1) by lib_nat, hq]
      lib_nat
    · have hp : i + 1 < k + 1 + 1 := by rw [← hv]; exact d.property
      have hle : i ≤ k := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hp)
      refine Nat.lt_of_le_of_ne hle (fun hik => ?_)
      have hd1 : (ring (k + 1)).add d (ring (k + 1)).one = (ring (k + 1)).zero := Subtype.ext (by
        show md (k + 1) (d.val + md (k + 1) 1) = md (k + 1) 0
        rw [hv, hik, md_small (k + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ k)), md_self]
        rfl)
      apply CycFq.small_ne k (c' + 1) (Nat.le_trans (Nat.le_of_eq rfl) hc)
      calc nsm (ring (k + 1)) (c' + 1 + 1) (ring (k + 1)).one
          = (ring (k + 1)).add (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one)
              ((ring (k + 1)).mul d (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one)) := by rw [hi]; rfl
        _ = (ring (k + 1)).mul (nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one) ((ring (k + 1)).add d (ring (k + 1)).one) := by lib_ring
        _ = (ring (k + 1)).zero := by rw [hd1]; lib_ring

end CycInv

#print axioms CycInv.inv_index

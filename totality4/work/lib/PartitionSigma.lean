/-
  lib/PartitionSigma.lean — T46 shared library (G971–G972): σ₁ form of the partition recurrence.

    s_sigma        1 ≤ k ≤ n, k ≤ N:  s_k = σ₁(k) = Σ_{e ∣ k} e
    partition_sigma d ≤ n, d ≤ N:  d·p_d = Σ_{k<d} p_k·σ₁(d − k)        (Euler)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PartitionRec

namespace LibPartitionSigma
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibTPLambert LibTPLambert2 LibPartitionRec LibNatSub

variable {R : Type} (K : CRing R) (N n : Nat)

def sigma1 (k : Nat) : R := sum (toSemi K) (fun e => castN K e) (LibDivs.divs k)

theorem s_sigma (k : Nat) (h1 : 1 ≤ k) (hkn : k ≤ n) (hk : k ≤ N) : coeff K N (mS K N n) k = sigma1 K k := by
  rw [s_lambert K N n k h1 hk]
  obtain ⟨t, rfl⟩ := le_ex hkn
  rw [sum_rng_add (toSemi K)]
  have hz : sum (toSemi K) (fun j => K.mul (castN K (k + j + 1)) (gm K (k + j + 1) k)) (rng t) = K.zero := by
    rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by
      rw [gm_low K (Nat.succ_pos _) h1 (Nat.lt_succ_of_le (Nat.le_add_right k j))]; lib_ring)]
    exact sum_zero (toSemi K) _
  rw [hz]
  show K.add _ K.zero = _
  unfold sigma1
  rw [show LibDivs.divs k = LibDivs.divsUpTo k k from rfl, divs_sum K k (fun e => castN K e) k]
  lib_ring

theorem partition_sigma (d : Nat) (hdn : d ≤ n) (hd : d ≤ N) :
    K.mul (castN K d) (coeff K N (P K N n) d)
      = sum (toSemi K) (fun k => K.mul (coeff K N (P K N n) k) (sigma1 K (d - k))) (rng d) := by
  rw [partition_rec K N n d hd, sum_rng_succ, Nat.sub_self, s_zero]
  show K.add _ (K.mul _ K.zero) = _
  rw [show ∀ z : R, K.add z (K.mul (coeff K N (P K N n) d) K.zero) = z from fun z => by lib_ring]
  refine sum_ext_mem (toSemi K) _ _ _ (fun k hk => ?_)
  have hkd : k < d := LibBinom.mem_rng hk
  obtain ⟨e, he⟩ := le_ex (Nat.le_of_lt hkd)
  have hdk : d - k = e := by rw [he, LibMacMahon.sub_left']
  have he1 : 1 ≤ e := by
    rw [he] at hkd
    exact Nat.lt_of_add_lt_add_left (n := k) (by rw [Nat.add_zero]; exact hkd)
  rw [s_sigma K N n (d - k) (hdk ▸ he1) (Nat.le_trans (hdk ▸ (by rw [he]; exact Nat.le_add_left e k)) hdn)
    (Nat.le_trans (hdk ▸ (by rw [he]; exact Nat.le_add_left e k)) hd)]

end LibPartitionSigma

#print axioms LibPartitionSigma.s_sigma
#print axioms LibPartitionSigma.partition_sigma

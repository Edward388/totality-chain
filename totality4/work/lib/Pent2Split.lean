/-
  lib/Pent2Split.lean — T46 shared library (G1098b): the square of the pentagonal sum, regrouped.

  Y^e = 0 for e > r, r < n:
    pent2   Σ_{|j|,|k|≤n} (−1)^{j+k} Y^{p(j)+p(k)} = Σ_σ Y^{σ(3σ+1)} · Σ_δ Y^{3δ²} − Σ_σ Y^{3σ²+4σ+2} · Σ_δ Y^{3δ(δ+1)}
            (σ over [−2n, 2n], δ over [−n, n]); with Y = x³: (x³;x³)² = φ(x⁹)·Σ x^{3σ(3σ+1)} − 2x²ψ(x¹⁸)·Σ x^{(3σ+2)²}.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pent2Term

namespace LibPent2Split
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibZMod2 LibQuintTerm LibQuintRegroup LibQuintSplit LibCl6Term LibPent2Term

variable {R : Type} (K : CRing R) (Y : R) (r : Nat) (hP : ∀ e, r < e → pw K Y e = K.zero)

include hP in
theorem step1 (n : Nat) (hn : r < n) :
    zs K (fun j => zs K (fun k => H K Y j k) n) n = zs K (fun m => zs K (fun j => H K Y j (m + j)) n) (n + n) := by
  rw [← zs_swap K (fun j m => H K Y j (m + j)) n (n + n)]
  unfold zs
  refine sum_ext_mem (toSemi K) _ _ _ (fun i hi => ?_)
  have h := shift_t K (fun k => H K Y (Int.ofNat i - Int.ofNat n) k) n (fun i' => H_zero_k K Y r hP n hn i' _) i (Nat.le_of_lt_succ (LibBinom.mem_rng hi))
  unfold zs at h
  exact h

include hP in
theorem suppM (n : Nat) (hn : r < n) : Supp K (fun m => zs K (fun j => H K Y j (m + j)) n) (2 * n) := fun i =>
  ⟨by
    show zs K (fun j => H K Y j (Int.ofNat (2 * n + 1 + i) + j)) n = K.zero
    unfold zs
    apply LibZSum.sum_zero_of K _ _
    intro i' _
    show H K Y (Int.ofNat i' - Int.ofNat n) (Int.ofNat (2 * n + 1 + i) + (Int.ofNat i' - Int.ofNat n)) = K.zero
    rw [show Int.ofNat (2 * n + 1 + i) + (Int.ofNat i' - Int.ofNat n) = Int.ofNat (n + 1 + (i + i')) by
      show 2 * Int.ofNat n + 1 + Int.ofNat i + (Int.ofNat i' - Int.ofNat n) = Int.ofNat n + 1 + (Int.ofNat i + Int.ofNat i'); lib_int]
    exact (H_zero_k K Y r hP n hn (i + i') _).1,
   by
    show zs K (fun j => H K Y j (- Int.ofNat (2 * n + 1 + i) + j)) n = K.zero
    unfold zs
    apply LibZSum.sum_zero_of K _ _
    intro i' hi'
    obtain ⟨e, he⟩ := LibMacMahon.exists_add (Nat.le_of_lt_succ hi')
    have he' : Int.ofNat i' = Int.ofNat n + Int.ofNat n - Int.ofNat e := by
      have : Int.ofNat (n + n) = Int.ofNat i' + Int.ofNat e := by rw [he]; rfl
      calc Int.ofNat i' = (Int.ofNat i' + Int.ofNat e) - Int.ofNat e := by lib_int
        _ = Int.ofNat (n + n) - Int.ofNat e := by rw [this]
        _ = _ := by show Int.ofNat n + Int.ofNat n - Int.ofNat e = _; rfl
    show H K Y (Int.ofNat i' - Int.ofNat n) (- Int.ofNat (2 * n + 1 + i) + (Int.ofNat i' - Int.ofNat n)) = K.zero
    rw [show - Int.ofNat (2 * n + 1 + i) + (Int.ofNat i' - Int.ofNat n) = - Int.ofNat (n + 1 + (i + e)) by
      rw [he']; show -(2 * Int.ofNat n + 1 + Int.ofNat i) + (Int.ofNat n + Int.ofNat n - Int.ofNat e - Int.ofNat n) = -(Int.ofNat n + 1 + (Int.ofNat i + Int.ofNat e)); lib_int]
    exact (H_zero_k K Y r hP n hn (i + e) _).2⟩

include hP in
theorem step3 (n : Nat) (hn : r < n) (e : Int) (i : Nat) (hi : i ≤ n + n) :
    zs K (fun j => H K Y j (2 * (Int.ofNat i - Int.ofNat n) + e + j)) n
      = zs K (fun s => H K Y (s - (Int.ofNat i - Int.ofNat n)) (s + (Int.ofNat i - Int.ofNat n) + e)) (n + n) := by
  have hi2 : n + n - i ≤ n + n := by
    obtain ⟨e', he'⟩ := LibMacMahon.exists_add hi
    rw [he', LibNatSub.add_sub_l]; exact Nat.le_add_left _ _
  have h := shift_t K (fun j => H K Y j (2 * (Int.ofNat i - Int.ofNat n) + e + j)) n (fun i' => ⟨(H_zero_j K Y r hP n hn i' (2 * (Int.ofNat i - Int.ofNat n) + e + Int.ofNat (n + 1 + i'))).1, (H_zero_j K Y r hP n hn i' (2 * (Int.ofNat i - Int.ofNat n) + e + - Int.ofNat (n + 1 + i'))).2⟩) (n + n - i) hi2
  rw [h]
  unfold zs
  refine sum_ext (toSemi K) _ _ (fun x => ?_) _
  have ht : Int.ofNat (n + n - i) - Int.ofNat n = -(Int.ofNat i - Int.ofNat n) := by
    rw [LibZSum.ofNat_sub (n + n) i hi]; show Int.ofNat n + Int.ofNat n - Int.ofNat i - Int.ofNat n = _; lib_int
  show H K Y (Int.ofNat x - Int.ofNat (n + n) + (Int.ofNat (n + n - i) - Int.ofNat n))
      (2 * (Int.ofNat i - Int.ofNat n) + e + (Int.ofNat x - Int.ofNat (n + n) + (Int.ofNat (n + n - i) - Int.ofNat n))) = _
  rw [ht]
  exact congr (congrArg (H K Y) (by lib_int)) (by lib_int)

include hP in
/-- **(Σ (−1)ʲ Y^{p(j)})², regrouped.** -/
theorem pent2 (n : Nat) (hn : r < n) :
    zs K (fun j => zs K (fun k => H K Y j k) n) n
      = K.add (K.mul (zs K (fun d => pw K Y (3 * sqN d)) n) (zs K (fun s => pw K Y (D0 s)) (n + n)))
          (K.neg (K.mul (zs K (fun d => pw K Y (3 * prN d)) n) (zs K (fun s => pw K Y (E1p s)) (n + n)))) := by
  rw [step1 K Y r hP n hn, show n + n = 2 * n by lib_nat, zs_mod2 K _ n (suppM K Y r hP n hn), show 2 * n = n + n by lib_nat]
  have ev : zs K (fun t => zs K (fun j => H K Y j (2 * t + j)) n) n
      = K.mul (zs K (fun d => pw K Y (3 * sqN d)) n) (zs K (fun s => pw K Y (D0 s)) (n + n)) := by
    unfold zs
    refine Eq.trans (sum_ext_mem (toSemi K) _ _ _ (fun i hi => ?_)) (sum_mul_sum (toSemi K) _ _ _ _).symm
    have h := step3 K Y r hP n hn 0 i (Nat.le_of_lt_succ (LibBinom.mem_rng hi))
    unfold zs at h
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun x => congrArg (H K Y _) (by lib_int)) _) (h.trans ?_)
    refine sum_ext (toSemi K) _ _ (fun x => ?_) _
    show H K Y _ (Int.ofNat x - Int.ofNat (n + n) + (Int.ofNat i - Int.ofNat n) + 0) = _
    rw [show Int.ofNat x - Int.ofNat (n + n) + (Int.ofNat i - Int.ofNat n) + 0 = Int.ofNat x - Int.ofNat (n + n) + (Int.ofNat i - Int.ofNat n) by lib_int,
      hfac_even]
    show _ = K.mul (pw K Y (3 * sqN (Int.ofNat i - Int.ofNat n))) (pw K Y (D0 (Int.ofNat x - Int.ofNat (n + n))))
    exact K.mul_comm _ _
  have od : zs K (fun t => zs K (fun j => H K Y j (2 * t + 1 + j)) n) n
      = K.neg (K.mul (zs K (fun d => pw K Y (3 * prN d)) n) (zs K (fun s => pw K Y (E1p s)) (n + n))) := by
    unfold zs
    refine Eq.trans (sum_ext_mem (toSemi K) _ _ _ (fun i hi => ?_))
      (Eq.trans (sum_neg K _ _) (congrArg K.neg (sum_mul_sum (toSemi K) _ _ _ _).symm))
    have h := step3 K Y r hP n hn 1 i (Nat.le_of_lt_succ (LibBinom.mem_rng hi))
    unfold zs at h
    refine Eq.trans h (Eq.trans (sum_ext (toSemi K) _ _ (fun x => ?_) _) (sum_neg K _ _))
    show H K Y _ (Int.ofNat x - Int.ofNat (n + n) + (Int.ofNat i - Int.ofNat n) + 1) = _
    rw [hfac_odd]
    show K.neg (K.mul (pw K Y (E1p (Int.ofNat x - Int.ofNat (n + n)))) (pw K Y (3 * prN (Int.ofNat i - Int.ofNat n))))
      = K.neg (K.mul (pw K Y (3 * prN (Int.ofNat i - Int.ofNat n))) (pw K Y (E1p (Int.ofNat x - Int.ofNat (n + n)))))
    rw [K.mul_comm]
  rw [ev, od]

end LibPent2Split

#print axioms LibPent2Split.step1
#print axioms LibPent2Split.suppM
#print axioms LibPent2Split.step3
#print axioms LibPent2Split.pent2

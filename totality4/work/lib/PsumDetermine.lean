/-
  lib/PsumDetermine.lean — T46 shared library, cycle 417 (G83): power sums determine the coefficients.

  C = comp c n, C' = comp c' n, p_k = tr C^k (PowSumRec.ptr):
    coeff_unique   if p_k(c) = p_k(c') for 1 ≤ k ≤ n+1 and k is cancellable (k x = k y ⇒ x = y), then c_d = c'_d (d ≤ n)
  (NewtonGen.newton for d = n, n−1, …, 0 in turn: k c_d = −(p_k + Σ c_{d+r+1} p_{r+1}), earlier coefficients by induction.)
  (In characteristic 0 or > n+1, the characteristic polynomial is determined by the traces tr C, …, tr C^{n+1}.)
  Lean 4 core only, no axioms.
-/
import lib.ContCassini

namespace LibPsumDetermine
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPowSumRec

variable {R : Type} (K : CRing R)

theorem coeff_aux (c c' : Nat → R) (n : Nat)
    (hp : ∀ k, 1 ≤ k → k ≤ n + 1 → ptr K c n k = ptr K c' n k)
    (hinv : ∀ k, 1 ≤ k → k ≤ n + 1 → ∀ x y, K.mul (castN K k) x = K.mul (castN K k) y → x = y) :
    ∀ e, ∀ e', e' ≤ e → ∀ d, d + e' = n → c d = c' d
  | 0, e', he', d, hd => by
    have h0 : e' = 0 := Nat.le_antisymm he' (Nat.zero_le _)
    subst h0
    have hA := LibNewtonGen.newton K c d 0
    have hB := LibNewtonGen.newton K c' d 0
    have hd' : d + 0 = n := hd
    rw [hd'] at hA hB
    have hp1 := hp 1 (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le n))
    apply hinv 1 (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le n))
    have hs : ∀ (f : Nat → R), sum (toSemi K) f (rng 0) = K.zero := fun _ => rfl
    rw [hs, hp1] at hA; rw [hs] at hB
    generalize ptr K c' n (0 + 1) = P at hA hB
    rw [show K.mul (castN K 1) (c d) = K.add (K.add (K.add P K.zero) (K.mul (castN K (0 + 1)) (c d))) (K.neg (K.add P K.zero)) by
      show _ = K.add (K.add (K.add P K.zero) (K.mul (castN K 1) (c d))) _; lib_ring, hA,
      show K.mul (castN K 1) (c' d) = K.add (K.add (K.add P K.zero) (K.mul (castN K (0 + 1)) (c' d))) (K.neg (K.add P K.zero)) by
      show _ = K.add (K.add (K.add P K.zero) (K.mul (castN K 1) (c' d))) _; lib_ring, hB]
  | e + 1, e', he', d, hd => by
    cases Nat.decLe e' e with
    | isTrue h => exact coeff_aux c c' n hp hinv e e' h d hd
    | isFalse h =>
      have h1 : e' = e + 1 := Nat.le_antisymm he' (Nat.succ_le_of_lt (Nat.lt_of_not_le h))
      subst h1
      have hA := LibNewtonGen.newton K c d (e + 1)
      have hB := LibNewtonGen.newton K c' d (e + 1)
      rw [hd] at hA hB
      have hk1 : 1 ≤ e + 1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hkn : e + 1 + 1 ≤ n + 1 := by rw [← hd]; exact Nat.succ_le_succ (Nat.le_add_left _ _)
      rw [hp (e + 1 + 1) hk1 hkn] at hA
      have hS : sum (toSemi K) (fun r => K.mul (c (d + (r + 1))) (ptr K c n (r + 1))) (rng (e + 1))
          = sum (toSemi K) (fun r => K.mul (c' (d + (r + 1))) (ptr K c' n (r + 1))) (rng (e + 1)) := by
        apply sum_ext_mem (toSemi K); intro r hr
        have hr' := LibBinom.mem_rng hr
        obtain ⟨f, hf⟩ := LibNatSub.le_ex (Nat.le_of_lt_succ hr')
        have hc : c (d + (r + 1)) = c' (d + (r + 1)) :=
          coeff_aux c c' n hp hinv e f (by rw [hf]; exact Nat.le_add_left f r) (d + (r + 1))
            (by rw [← hd, hf]; lib_nat)
        rw [hc, hp (r + 1) (Nat.succ_le_succ (Nat.zero_le r))
          (by rw [← hd]; exact Nat.succ_le_succ (Nat.le_trans (Nat.le_of_lt hr') (Nat.le_add_left _ _)))]
      rw [hS] at hA
      apply hinv (e + 1 + 1) hk1 hkn
      generalize ptr K c' n (e + 1 + 1) = P at hA hB
      generalize sum (toSemi K) (fun r => K.mul (c' (d + (r + 1))) (ptr K c' n (r + 1))) (rng (e + 1)) = S at hA hB
      rw [show K.mul (castN K (e + 1 + 1)) (c d) = K.add (K.add (K.add P S) (K.mul (castN K (e + 1 + 1)) (c d))) (K.neg (K.add P S)) by
        lib_ring, hA,
        show K.mul (castN K (e + 1 + 1)) (c' d) = K.add (K.add (K.add P S) (K.mul (castN K (e + 1 + 1)) (c' d))) (K.neg (K.add P S)) by
        lib_ring, hB]

/-- **If the power sums p_1, …, p_{n+1} agree (1, …, n+1 cancellable), the coefficients agree.** -/
theorem coeff_unique (c c' : Nat → R) (n : Nat)
    (hp : ∀ k, 1 ≤ k → k ≤ n + 1 → ptr K c n k = ptr K c' n k)
    (hinv : ∀ k, 1 ≤ k → k ≤ n + 1 → ∀ x y, K.mul (castN K k) x = K.mul (castN K k) y → x = y)
    (d : Nat) (hd : d ≤ n) : c d = c' d := by
  obtain ⟨e, he⟩ := LibNatSub.le_ex hd
  exact coeff_aux K c c' n hp hinv e e (Nat.le_refl e) d he.symm

end LibPsumDetermine

#print axioms LibPsumDetermine.coeff_unique

#print axioms LibPsumDetermine.coeff_aux

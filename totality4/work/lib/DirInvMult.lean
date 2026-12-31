/-
  lib/DirInvMult.lean — T46 shared library, cycle 843 (G849): the Dirichlet inverse of a multiplicative f (f(1) = 1) is multiplicative.

    split_last     Σ_{d ∣ m+1} F(d) = Σ_{d ∣ m+1, d ≤ m} F(d) + F(m+1)
    finv_one       f⁻¹(1) = 1
    finv_mult      f multiplicative, f(1) = 1 ⇒ f⁻¹ multiplicative   (strong induction on mn: compare (f⁻¹ ⋆ f)(mn) = δ(mn) = δ(m)δ(n) as sums over divisor pairs)
  Lean 4 core only, no axioms.
-/
import lib.DirInvCons

namespace LibDirInvMult
open DetChain LibRing LibSum LibDirConv LibDirInvCons

variable {R : Type} (K : CRing R)

theorem split_last (F : Nat → R) (m : Nat) :
    sum (toSemi K) F (LibDivs.divs (m + 1)) = K.add (sum (toSemi K) F (LibDivs.divsUpTo (m + 1) m)) (F (m + 1)) := by
  have hq : (LibVal.qr (m + 1) (m + 1)).2 = 0 := by
    rw [(LibVal.qr_spec (Nat.zero_lt_succ m) (m + 1)).2]
    exact LibMod.md_zero_of_dvd (Nat.zero_lt_succ m) (⟨1, (Nat.mul_one _).symm⟩ : m + 1 ∣ m + 1)
  show sum (toSemi K) F (LibDivs.divsUpTo (m + 1) m ++ cond (Nat.beq (LibVal.qr (m + 1) (m + 1)).2 0) [m + 1] []) = _
  rw [hq, sum_append]
  show K.add _ (K.add (F (m + 1)) K.zero) = _
  generalize sum (toSemi K) F (LibDivs.divsUpTo (m + 1) m) = S; generalize F (m + 1) = x; lib_ring

theorem finv_one (f : Nat → R) : finv K f 1 = K.one := rfl

theorem add_cancel_l (A x y : R) (h : K.add A x = K.add A y) : x = y := by
  have ex : x = K.add (K.add A x) (K.neg A) := by lib_ring
  have ey : y = K.add (K.add A y) (K.neg A) := by lib_ring
  rw [ex, ey, h]

theorem bound {a b m n N : Nat} (ha : a ≤ m) (hb : b ≤ n) (hn : 1 ≤ n) (h : (m + 1) * n ≤ N + 1) : a * b ≤ N := by
  have e1 : a * b ≤ m * n := Nat.mul_le_mul ha hb
  have e2 : m * n + 1 ≤ m * n + n := Nat.add_le_add_left hn _
  have e3 : m * n + n ≤ N + 1 := by rw [← Nat.succ_mul]; exact h
  exact Nat.le_trans e1 (Nat.le_of_succ_le_succ (Nat.le_trans e2 e3))

theorem bound' {a b m n N : Nat} (ha : a ≤ m) (hb : b ≤ n) (hm : 1 ≤ m) (h : m * (n + 1) ≤ N + 1) : a * b ≤ N := by
  have e1 : a * b ≤ m * n := Nat.mul_le_mul ha hb
  have e2 : m * n + 1 ≤ m * n + m := Nat.add_le_add_left hm _
  exact Nat.le_trans e1 (Nat.le_of_succ_le_succ (Nat.le_trans e2 h))

theorem finv_mult_aux (f : Nat → R) (hf : Mult K f) (hf1 : f 1 = K.one) : ∀ N m n, 0 < m → 0 < n → LibCRTList.cop m n →
    m * n ≤ N → finv K f (m * n) = K.mul (finv K f m) (finv K f n)
  | 0, _, _, hm, hn, _, h => absurd (Nat.lt_of_lt_of_le (Nat.mul_pos hm hn) h) (Nat.lt_irrefl 0)
  | N + 1, m, n, hm, hn, hc, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
    let T : Nat → Nat → R := fun a b => K.mul (K.mul (finv K f (a * b)) (f (LibDivSum.cof (m' + 1) a))) (f (LibDivSum.cof (n' + 1) b))
    let U : Nat → Nat → R := fun a b => K.mul (K.mul (finv K f a) (f (LibDivSum.cof (m' + 1) a))) (K.mul (finv K f b) (f (LibDivSum.cof (n' + 1) b)))
    -- Σ Σ T = δ(mn)
    have E1 : sum (toSemi K) (fun a => sum (toSemi K) (fun b => T a b) (LibDivs.divs (n' + 1))) (LibDivs.divs (m' + 1))
        = LibDirInverse.ed K ((m' + 1) * (n' + 1)) := by
      rw [← finv_left K f hf1 _ (Nat.mul_pos hm hn)]
      show _ = sum (toSemi K) (fun d => K.mul (finv K f d) (f (LibDivSum.cof ((m' + 1) * (n' + 1)) d))) (LibDivs.divs ((m' + 1) * (n' + 1)))
      rw [LibCopDivSum.divsum_mul K _ hm hn hc]
      apply sum_ext_mem (toSemi K); intro a ha
      apply sum_ext_mem (toSemi K); intro b hb
      have ⟨ha1, ha2⟩ := LibDivs.mem_divs ha
      have ⟨hb1, hb2⟩ := LibDivs.mem_divs hb
      show _ = K.mul (finv K f (a * b)) (f (LibDivSum.cof ((m' + 1) * (n' + 1)) (a * b)))
      rw [cof_mul ha1 hb1 ha2 hb2, hf _ _ (LibDivSum.cof_pos hm ha1 ha2) (LibDivSum.cof_pos hn hb1 hb2)
        (cop_dvd hc (LibDivSum.cof_dvd ha1 ha2) (LibDivSum.cof_dvd hb1 hb2))]
      show K.mul (K.mul (finv K f (a * b)) (f (LibDivSum.cof (m' + 1) a))) (f (LibDivSum.cof (n' + 1) b)) = _
      generalize finv K f (a * b) = x; generalize f (LibDivSum.cof (m' + 1) a) = u; generalize f (LibDivSum.cof (n' + 1) b) = v; lib_ring
    -- Σ Σ U = δ(m)δ(n)
    have E2 : sum (toSemi K) (fun a => sum (toSemi K) (fun b => U a b) (LibDivs.divs (n' + 1))) (LibDivs.divs (m' + 1))
        = LibDirInverse.ed K ((m' + 1) * (n' + 1)) := by
      rw [LibDirInverse.ed_mult K _ _ hm hn hc, ← finv_left K f hf1 _ hm, ← finv_left K f hf1 _ hn]
      exact (sum_mul_sum (toSemi K) _ _ _ _).symm
    -- rows with a < m are equal
    have Erow : ∀ a, a ∈ LibDivs.divsUpTo (m' + 1) m' → ∀ b, b ∈ LibDivs.divs (n' + 1) → T a b = U a b := by
      intro a ha b hb
      have ⟨a1, a2, a3⟩ := LibDivs.mem_divsUpTo ha
      have ⟨b1, b2, b3⟩ := LibDivs.mem_divsUpTo hb
      show K.mul (K.mul (finv K f (a * b)) _) _ = _
      rw [finv_mult_aux f hf hf1 N a b a1 b1 (cop_dvd hc a3 b3) (bound a2 b2 hn h)]
      show K.mul (K.mul (K.mul (finv K f a) (finv K f b)) (f (LibDivSum.cof (m' + 1) a))) (f (LibDivSum.cof (n' + 1) b))
        = K.mul (K.mul (finv K f a) (f (LibDivSum.cof (m' + 1) a))) (K.mul (finv K f b) (f (LibDivSum.cof (n' + 1) b)))
      generalize finv K f a = x; generalize finv K f b = y; generalize f (LibDivSum.cof (m' + 1) a) = u; generalize f (LibDivSum.cof (n' + 1) b) = v; lib_ring
    have Ecol : ∀ b, b ∈ LibDivs.divsUpTo (n' + 1) n' → T (m' + 1) b = U (m' + 1) b := by
      intro b hb
      have ⟨b1, b2, b3⟩ := LibDivs.mem_divsUpTo hb
      show K.mul (K.mul (finv K f ((m' + 1) * b)) _) _ = _
      rw [finv_mult_aux f hf hf1 N (m' + 1) b hm b1 (cop_dvd hc ⟨1, (Nat.mul_one _).symm⟩ b3) (bound' (Nat.le_refl _) b2 hm h)]
      show K.mul (K.mul (K.mul (finv K f (m' + 1)) (finv K f b)) (f (LibDivSum.cof (m' + 1) (m' + 1)))) (f (LibDivSum.cof (n' + 1) b))
        = K.mul (K.mul (finv K f (m' + 1)) (f (LibDivSum.cof (m' + 1) (m' + 1)))) (K.mul (finv K f b) (f (LibDivSum.cof (n' + 1) b)))
      generalize finv K f (m' + 1) = x; generalize finv K f b = y; generalize f (LibDivSum.cof (m' + 1) (m' + 1)) = u; generalize f (LibDivSum.cof (n' + 1) b) = v; lib_ring
    -- split off the outer sum
    have S1 := E1.trans E2.symm
    rw [split_last K _ m', split_last K _ m'] at S1
    have hrows : sum (toSemi K) (fun a => sum (toSemi K) (fun b => T a b) (LibDivs.divs (n' + 1))) (LibDivs.divsUpTo (m' + 1) m')
        = sum (toSemi K) (fun a => sum (toSemi K) (fun b => U a b) (LibDivs.divs (n' + 1))) (LibDivs.divsUpTo (m' + 1) m') :=
      sum_ext_mem (toSemi K) _ _ _ (fun a ha => sum_ext_mem (toSemi K) _ _ _ (fun b hb => Erow a ha b hb))
    rw [hrows] at S1
    have S2 := add_cancel_l K _ _ _ S1
    rw [split_last K _ n', split_last K _ n'] at S2
    have hcol : sum (toSemi K) (fun b => T (m' + 1) b) (LibDivs.divsUpTo (n' + 1) n')
        = sum (toSemi K) (fun b => U (m' + 1) b) (LibDivs.divsUpTo (n' + 1) n') :=
      sum_ext_mem (toSemi K) _ _ _ (fun b hb => Ecol b hb)
    rw [hcol] at S2
    have S3 : T (m' + 1) (n' + 1) = U (m' + 1) (n' + 1) := add_cancel_l K _ _ _ S2
    have c1 : LibDivSum.cof (m' + 1) (m' + 1) = 1 := LibDirBilin.cof_self m'
    have c2 : LibDivSum.cof (n' + 1) (n' + 1) = 1 := LibDirBilin.cof_self n'
    have S4 : K.mul (K.mul (finv K f ((m' + 1) * (n' + 1))) (f (LibDivSum.cof (m' + 1) (m' + 1)))) (f (LibDivSum.cof (n' + 1) (n' + 1)))
        = K.mul (K.mul (finv K f (m' + 1)) (f (LibDivSum.cof (m' + 1) (m' + 1)))) (K.mul (finv K f (n' + 1)) (f (LibDivSum.cof (n' + 1) (n' + 1)))) := S3
    rw [c1, c2, hf1] at S4
    have l : finv K f ((m' + 1) * (n' + 1)) = K.mul (K.mul (finv K f ((m' + 1) * (n' + 1))) K.one) K.one := by
      generalize finv K f ((m' + 1) * (n' + 1)) = x; lib_ring
    have r : K.mul (K.mul (finv K f (m' + 1)) K.one) (K.mul (finv K f (n' + 1)) K.one) = K.mul (finv K f (m' + 1)) (finv K f (n' + 1)) := by
      generalize finv K f (m' + 1) = x; generalize finv K f (n' + 1) = y; lib_ring
    exact l.trans (S4.trans r)

/-- **f⁻¹ is multiplicative.** -/
theorem finv_mult (f : Nat → R) (hf : Mult K f) (hf1 : f 1 = K.one) : Mult K (finv K f) :=
  fun a b ha hb hc => finv_mult_aux K f hf hf1 (a * b) a b ha hb hc (Nat.le_refl _)

end LibDirInvMult

#print axioms LibDirInvMult.split_last
#print axioms LibDirInvMult.finv_mult

#print axioms LibDirInvMult.finv_one
#print axioms LibDirInvMult.add_cancel_l
#print axioms LibDirInvMult.bound
#print axioms LibDirInvMult.bound'
#print axioms LibDirInvMult.finv_mult_aux

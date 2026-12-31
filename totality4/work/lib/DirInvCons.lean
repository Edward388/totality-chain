/-
  lib/DirInvCons.lean — T46 shared library, cycle 842 (G848): construction of the Dirichlet inverse of an arithmetic function with f(1) = 1 (no multiplicativity hypothesis).

    G f k n        fuel recursion: G (k+1) n = [n = 1] − Σ_{d ∣ n, d < n} f(n/d) G k d
    G_stab         1 ≤ d ≤ k ⇒ G (k + j) d = G k d
    finv f n       G f n n
    finv_left      f(1) = 1 ⇒ finv ⋆ f = δ
    finv_right     f(1) = 1 ⇒ f ⋆ finv = δ
  Lean 4 core only, no axioms.
-/
import lib.DirCommGen

namespace LibDirInvCons
open DetChain LibRing LibSum LibDirConv

variable {R : Type} (K : CRing R)

def G (f : Nat → R) : Nat → Nat → R
  | 0, _ => K.zero
  | k + 1, n => cond (Nat.beq n 1) K.one
      (K.neg (sum (toSemi K) (fun d => K.mul (f (LibDivSum.cof n d)) (G f k d)) (LibDivs.divsUpTo n (n - 1))))

theorem G_stab (f : Nat → R) : ∀ k j d, 1 ≤ d → d ≤ k → G K f (k + j) d = G K f k d
  | 0, _, _, h1, h2 => absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl 0)
  | k + 1, j, d, h1, h2 => by
    rw [show k + 1 + j = k + j + 1 from by lib_nat]
    show cond (Nat.beq d 1) K.one (K.neg (sum (toSemi K) (fun e => K.mul (f (LibDivSum.cof d e)) (G K f (k + j) e)) (LibDivs.divsUpTo d (d - 1))))
      = cond (Nat.beq d 1) K.one (K.neg (sum (toSemi K) (fun e => K.mul (f (LibDivSum.cof d e)) (G K f k e)) (LibDivs.divsUpTo d (d - 1))))
    cases d with
    | zero => exact absurd h1 (Nat.lt_irrefl 0)
    | succ d' =>
      have hs : sum (toSemi K) (fun e => K.mul (f (LibDivSum.cof (d' + 1) e)) (G K f (k + j) e)) (LibDivs.divsUpTo (d' + 1) d')
          = sum (toSemi K) (fun e => K.mul (f (LibDivSum.cof (d' + 1) e)) (G K f k e)) (LibDivs.divsUpTo (d' + 1) d') := by
        apply sum_ext_mem (toSemi K); intro e he
        have ⟨e1, e2, _⟩ := LibDivs.mem_divsUpTo he
        show K.mul _ (G K f (k + j) e) = K.mul _ (G K f k e)
        rw [G_stab f k j e e1 (Nat.le_trans e2 (Nat.le_of_succ_le_succ h2))]
      show cond _ K.one (K.neg (sum (toSemi K) _ (LibDivs.divsUpTo (d' + 1) d'))) = cond _ K.one (K.neg (sum (toSemi K) _ (LibDivs.divsUpTo (d' + 1) d')))
      rw [hs]

def finv (f : Nat → R) (n : Nat) : R := G K f n n

theorem G_finv (f : Nat → R) {d m : Nat} (h1 : 1 ≤ d) (h2 : d ≤ m) : G K f m d = finv K f d := by
  obtain ⟨j, hj⟩ := Nat.le.dest h2
  rw [← hj]; exact G_stab K f d j d h1 (Nat.le_refl d)

/-- **finv ⋆ f = δ.** -/
theorem finv_left (f : Nat → R) (hf1 : f 1 = K.one) : ∀ n, 0 < n → dconv K (finv K f) f n = LibDirInverse.ed K n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
    rw [LibDirCommGen.dconv_at_one, hf1]
    show K.mul K.one K.one = K.one; lib_ring
  | m + 2, _ => by
    have hq : (LibVal.qr (m + 2) (m + 2)).2 = 0 := by
      rw [(LibVal.qr_spec (Nat.zero_lt_succ (m + 1)) (m + 2)).2]
      exact LibMod.md_zero_of_dvd (Nat.zero_lt_succ (m + 1)) (⟨1, (Nat.mul_one _).symm⟩ : m + 2 ∣ m + 2)
    show sum (toSemi K) (fun d => K.mul (finv K f d) (f (LibDivSum.cof (m + 2) d)))
        (LibDivs.divsUpTo (m + 2) (m + 1) ++ cond (Nat.beq (LibVal.qr (m + 2) (m + 2)).2 0) [m + 2] []) = _
    rw [hq, sum_append, LibDirInverse.ed_big K (m + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)))]
    have hc : LibDivSum.cof (m + 2) (m + 2) = 1 := LibDirBilin.cof_self (m + 1)
    show K.add _ (K.add (K.mul (finv K f (m + 2)) (f (LibDivSum.cof (m + 2) (m + 2)))) K.zero) = K.zero
    rw [hc, hf1]
    have hfi : finv K f (m + 2) = K.neg (sum (toSemi K) (fun d => K.mul (f (LibDivSum.cof (m + 2) d)) (G K f (m + 1) d))
        (LibDivs.divsUpTo (m + 2) (m + 1))) := rfl
    have hs : sum (toSemi K) (fun d => K.mul (f (LibDivSum.cof (m + 2) d)) (G K f (m + 1) d)) (LibDivs.divsUpTo (m + 2) (m + 1))
        = sum (toSemi K) (fun d => K.mul (finv K f d) (f (LibDivSum.cof (m + 2) d))) (LibDivs.divsUpTo (m + 2) (m + 1)) := by
      apply sum_ext_mem (toSemi K); intro d hd
      have ⟨d1, d2, _⟩ := LibDivs.mem_divsUpTo hd
      show K.mul (f _) (G K f (m + 1) d) = K.mul (finv K f d) (f _)
      rw [G_finv K f d1 d2, K.mul_comm]
    rw [hfi, hs]
    generalize sum (toSemi K) (fun d => K.mul (finv K f d) (f (LibDivSum.cof (m + 2) d))) (LibDivs.divsUpTo (m + 2) (m + 1)) = S
    lib_ring

/-- **f ⋆ finv = δ.** -/
theorem finv_right (f : Nat → R) (hf1 : f 1 = K.one) (n : Nat) (hn : 0 < n) :
    dconv K f (finv K f) n = LibDirInverse.ed K n :=
  (LibDirCommGen.dconv_comm_gen K f _ n hn).trans (finv_left K f hf1 n hn)

end LibDirInvCons

#print axioms LibDirInvCons.G_stab
#print axioms LibDirInvCons.finv_left
#print axioms LibDirInvCons.finv_right

#print axioms LibDirInvCons.G_finv

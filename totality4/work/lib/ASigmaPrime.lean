/-
  lib/ASigmaPrime.lean — T46 shared library (for agent1/agent2 (divisor functions: primality criterion)):
    nn_sum_ge_two   f ≥ 0, x ≠ y both in l  ⇒  Σ_l f = f x + f y + R, R ≥ 0
    sig_prime_of   n ≥ 2:  σ(n) = n + 1  ⇒  n prime        (converse of σ(p) = p + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.APerfectEx

namespace LibASigmaPrime
open DetChain LibInt LibSum LibARSPos LibADconvGe LibDivs

theorem nn_sum_ge_two (f : Nat → Int) (h : ∀ x, NN (f x)) :
    ∀ (l : List Nat) (x y : Nat), x ≠ y → x ∈ l → y ∈ l → ∃ R, NN R ∧ sum (toSemi intR) f l = f x + f y + R
  | [], _, _, _, hx, _ => nomatch hx
  | a :: l, x, y, hxy, hx, hy => by
    show ∃ R, NN R ∧ f a + sum (toSemi intR) f l = f x + f y + R
    cases hx with
    | head =>
      cases hy with
      | head => exact absurd rfl hxy
      | tail _ hy' =>
        obtain ⟨R, hR, e⟩ := nn_sum_ge f h l y hy'
        exact ⟨R, hR, by rw [e]; generalize f a = A; generalize f y = B; generalize R = C; lib_int⟩
    | tail _ hx' =>
      cases hy with
      | head =>
        obtain ⟨R, hR, e⟩ := nn_sum_ge f h l x hx'
        exact ⟨R, hR, by rw [e]; generalize f x = A; generalize f a = B; generalize R = C; lib_int⟩
      | tail _ hy' =>
        obtain ⟨R, hR, e⟩ := nn_sum_ge_two f h l x y hxy hx' hy'
        exact ⟨f a + R, nn_add (h a) hR, by rw [e]; generalize f x = A; generalize f y = B; generalize R = C; generalize f a = D; lib_int⟩

theorem ne_zero_sum {d N : Nat} (hd : 1 ≤ d) : d + N ≠ 0 := by
  cases d with
  | zero => exact absurd hd (Nat.not_succ_le_zero 0)
  | succ k => rw [Nat.succ_add]; exact fun h => Nat.noConfusion h

/-- **σ(n) = n + 1 forces n prime.** -/
theorem sig_prime_of (m : Nat) (hs : LibDivFun.sig intR 1 (m + 2) = (((m + 2) : Nat) : Int) + 1) :
    LibPrimePow.Prime (m + 2) := by
  refine ⟨Nat.succ_lt_succ (Nat.succ_pos m), fun d hd => ?_⟩
  cases Nat.decEq d 1 with
  | isTrue h1 => exact Or.inl h1
  | isFalse h1 =>
    cases Nat.decEq d (m + 2) with
    | isTrue h2 => exact Or.inr h2
    | isFalse h2 =>
      exfalso
      have hd1 : 1 ≤ d := by
        cases d with
        | zero => obtain ⟨c, hc⟩ := hd; rw [Nat.zero_mul] at hc; exact Nat.noConfusion hc
        | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
      have hle : d ≤ m + 2 := LibOrd.le_of_dvd' (Nat.zero_lt_succ _) hd
      have hlt : d ≤ m + 1 := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle h2)
      have hdm : d ∈ divsUpTo (m + 2) (m + 1) := divsUpTo_of hd1 hlt hd
      have h1m : 1 ∈ divsUpTo (m + 2) (m + 1) :=
        divsUpTo_of (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le m)) ⟨m + 2, (Nat.one_mul _).symm⟩
      let F := fun t => intR.mul (LibDivFun.idk intR 1 t) (LibDivFun.one1 intR (LibDivSum.cof (m + 2) t))
      have hF : ∀ t, F t = ((t : Nat) : Int) := fun t => by
        show LibRing.pw intR (LibRing.castN intR t) 1 * 1 = _
        rw [LibCyclicFF.castN_int, LibDegBound.pw_intR, LibASym2Prime.pow_one']
        show Int.ofNat t * 1 = Int.ofNat t; generalize Int.ofNat t = X; lib_int
      have hnn : ∀ t, NN (F t) := fun t => ⟨t, hF t⟩
      obtain ⟨R, ⟨N, hN⟩, e⟩ := nn_sum_ge_two F hnn _ 1 d (fun h => h1 h.symm) h1m hdm
      have hs2 : LibDivFun.sig intR 1 (m + 2) = F 1 + F d + R + F (m + 2) := by
        show LibDirConv.dconv intR (LibDivFun.idk intR 1) (LibDivFun.one1 intR) (m + 2) = _
        unfold LibDirConv.dconv
        rw [LibASigmaGe2.divs_split (m + 1), sum_append, e]
        show F 1 + F d + R + (F (m + 2) + 0) = _
        generalize F 1 + F d + R = A; generalize F (m + 2) = B; lib_int
      rw [hs2, hF, hF, hF, hN] at hs
      have h3 : (((d + N : Nat)) : Int) = 0 := by
        show (d : Int) + (N : Int) = 0
        generalize (d : Int) = D at hs ⊢; generalize (N : Int) = M at hs ⊢
        generalize (((m + 2) : Nat) : Int) = P at hs ⊢
        have : D + M = (((1 : Nat) : Int) + D + M + P) - (P + 1) := by
          show D + M = 1 + D + M + P - (P + 1); lib_int
        rw [this, hs]; lib_int
      exact ne_zero_sum hd1 (Int.ofNat.inj h3)

end LibASigmaPrime

#print axioms LibASigmaPrime.nn_sum_ge_two
#print axioms LibASigmaPrime.ne_zero_sum
#print axioms LibASigmaPrime.sig_prime_of

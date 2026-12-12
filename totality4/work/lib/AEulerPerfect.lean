/-
  lib/AEulerPerfect.lean — T46 shared library (for agent1/agent2 (Euclid–Euler theorem)):
    cop_succ           gcd(D, D + 1) = 1
    sig_three          c ∣ n, 1 ≠ c < n  ⇒  σ(n) = 1 + c + R + n with R ≥ 0
    euler_even_perfect m odd, σ(2^(a+1) m) = 2 · 2^(a+1) m  ⇒  m prime ∧ m + 1 = 2^(a+2)
                       (every even perfect number is Euclid's 2^(a+1)(2^(a+2) − 1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ATwoPrimes

namespace LibAEulerPerfect
open DetChain LibInt LibSum LibARSPos LibADconvGe LibDivs LibAFusionCount

theorem cop_succ (D : Nat) : ∀ d, d ∣ D → d ∣ D + 1 → d = 1 := fun d h1 h2 => by
  have i := LibGcd.idv_lin (LibGcd.idv_of_nat h2) (LibGcd.idv_of_nat h1) 1 (-1)
  have e : (1 : Int) * Int.ofNat (D + 1) + (-1) * Int.ofNat D = Int.ofNat 1 := by
    show (1 : Int) * ((D : Int) + 1) + (-1) * (D : Int) = 1
    generalize (D : Int) = X; lib_int
  rw [e] at i
  exact LibGcd.dvd_one' (LibGcd.idv_nat i)

theorem sig_three (M c : Nat) (hc1 : c ≠ 1) (hcd : c ∣ M + 2) (hcl : c ≤ M + 1) :
    ∃ R, NN R ∧ LibDivFun.sig intR 1 (M + 2) = 1 + (c : Int) + R + (((M + 2) : Nat) : Int) := by
  have hc0 : 1 ≤ c := by
    cases c with
    | zero => obtain ⟨u, hu⟩ := hcd; rw [Nat.zero_mul] at hu; exact Nat.noConfusion hu
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have hcm : c ∈ divsUpTo (M + 2) (M + 1) := divsUpTo_of hc0 hcl hcd
  have h1m : 1 ∈ divsUpTo (M + 2) (M + 1) :=
    divsUpTo_of (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le M)) ⟨M + 2, (Nat.one_mul _).symm⟩
  let F := fun t => intR.mul (LibDivFun.idk intR 1 t) (LibDivFun.one1 intR (LibDivSum.cof (M + 2) t))
  have hF : ∀ t, F t = ((t : Nat) : Int) := fun t => by
    show LibRing.pw intR (LibRing.castN intR t) 1 * 1 = _
    rw [LibCyclicFF.castN_int, LibDegBound.pw_intR, LibASym2Prime.pow_one']
    show Int.ofNat t * 1 = Int.ofNat t; generalize Int.ofNat t = X; lib_int
  obtain ⟨R, hR, e⟩ := LibASigmaPrime.nn_sum_ge_two F (fun t => ⟨t, hF t⟩) _ 1 c (fun h => hc1 h.symm) h1m hcm
  refine ⟨R, hR, ?_⟩
  show LibDirConv.dconv intR (LibDivFun.idk intR 1) (LibDivFun.one1 intR) (M + 2) = _
  unfold LibDirConv.dconv
  rw [LibASigmaGe2.divs_split (M + 1), sum_append, e]
  show F 1 + F c + R + (F (M + 2) + 0) = _
  rw [hF, hF, hF]
  show (1 : Int) + (c : Int) + R + ((((M + 2) : Nat) : Int) + 0) = _
  generalize (c : Int) = X; generalize R = Y; generalize (((M + 2) : Nat) : Int) = Z; lib_int

/-- **Euler: every even perfect number is of Euclid's form.** -/
theorem euler_even_perfect (a m : Nat) (hm0 : 0 < m) (hodd : ¬ 2 ∣ m)
    (hperf : LibDivFun.sig intR 1 (2 ^ (a + 1) * m) = 2 * ((2 ^ (a + 1) * m : Nat) : Int)) :
    LibPrimePow.Prime m ∧ m + 1 = 2 ^ (a + 2) := by
  have hc := LibPrimePow.cop_pow LibMultUnique.prime2 hodd (a + 1)
  rw [LibASigmaHecke.sig_mul_cop 1 (LibMobiusPow.pw_pos (Nat.zero_lt_succ 1) _) hm0 hc,
    LibAFusionSigmaK.sigk_geo LibMultUnique.prime2] at hperf
  obtain ⟨T, hT⟩ := Nat.le.dest (LibMobiusPow.pw_pos (Nat.zero_lt_succ 1) a)
  have hX : 2 ^ (a + 2) = (4 * T + 3) + 1 := by
    show 2 ^ a * 2 * 2 = _
    rw [← hT]; show (Nat.succ 0 + T) * 2 * 2 = _
    generalize T = U; lib_nat
  have hg := LibAPerfect.geo2 (a + 1)
  rw [hX] at hg
  have hG : geo ((2 ^ 1 : Nat) : Int) (a + 1) = ((4 * T + 3 : Nat) : Int) := by
    have h' : geo ((2 ^ 1 : Nat) : Int) (a + 1) + 1 = ((4 * T + 3 : Nat) : Int) + 1 := hg
    generalize geo ((2 ^ 1 : Nat) : Int) (a + 1) = G at h' ⊢
    generalize ((4 * T + 3 : Nat) : Int) = Y at h' ⊢
    have : G = G + 1 - 1 := by lib_int
    rw [this, h']; lib_int
  obtain ⟨s, hs⟩ := LibASigmaSub.sig_nn 1 m
  rw [hG, hs] at hperf
  -- Nat equation D * s = (D + 1) * m with D = 4T + 3
  have h2m : 2 * ((2 ^ (a + 1) * m : Nat) : Int) = (((4 * T + 3 + 1) * m : Nat) : Int) := by
    rw [← hX]
    show 2 * (((2 ^ (a + 1) : Nat) : Int) * (m : Int)) = (((2 ^ (a + 1) : Nat) : Int) * 2) * (m : Int)
    generalize ((2 ^ (a + 1) : Nat) : Int) = A; generalize (m : Int) = B; lib_int
  rw [h2m] at hperf
  have hN : (4 * T + 3) * s = (4 * T + 3 + 1) * m := Int.ofNat.inj hperf
  -- D ∣ m
  have hDm : 4 * T + 3 ∣ m :=
    LibGcd.gauss (cop_succ (4 * T + 3)) ⟨s, by rw [Nat.mul_comm m, hN]⟩
  obtain ⟨c, hcm⟩ := hDm
  have hD0 : 0 < 4 * T + 3 := Nat.zero_lt_succ _
  have hsc : s = (4 * T + 3 + 1) * c := by
    apply Nat.eq_of_mul_eq_mul_left hD0
    rw [hN, hcm]; generalize 4 * T + 3 = D; generalize c = C; lib_nat
  cases Nat.decEq c 1 with
  | isTrue h1 =>
    rw [h1, Nat.mul_one] at hcm
    rw [hcm]
    refine ⟨?_, hX.symm⟩
    have hp := LibASigmaPrime.sig_prime_of (4 * T + 1)
    apply hp
    show LibDivFun.sig intR 1 (4 * T + 3) = (((4 * T + 3) : Nat) : Int) + 1
    rw [← hcm, hs, hsc, h1, Nat.mul_one, hcm]; rfl
  | isFalse h1 =>
    exfalso
    obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := by
      cases c with
      | zero => rw [Nat.mul_zero] at hcm; rw [hcm] at hm0; exact absurd hm0 (Nat.lt_irrefl 0)
      | succ k => exact ⟨k, rfl⟩
    have hmM : m = ((4 * T + 3) * c' + 4 * T + 1) + 2 := by
      rw [hcm, hc']; generalize T = U; generalize c' = C; lib_nat
    have hcd : c ∣ m := ⟨4 * T + 3, by rw [hcm, Nat.mul_comm]⟩
    have hcne : c ≠ m := fun h => by
      have h2 : (4 * T + 3) * m = 1 * m := by rw [Nat.one_mul]; exact (h ▸ hcm).symm
      have h3 := Nat.eq_of_mul_eq_mul_right hm0 h2
      have h4 : Nat.succ (4 * T + 2) = Nat.succ 0 := h3
      exact Nat.noConfusion (Nat.succ.inj h4)
    have hcle : c ≤ m := LibOrd.le_of_dvd' hm0 hcd
    rw [hmM] at hcd hcle hcne
    have hcl := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hcle hcne)
    obtain ⟨R, ⟨N, hRN⟩, e⟩ := sig_three _ c h1 hcd hcl
    rw [← hmM, hs, hsc] at e
    -- (D+1) c = 1 + c + R + m, m = D c
    have e2 : (((4 * T + 3 + 1) * c : Nat) : Int) = 1 + (c : Int) + (N : Int) + (((4 * T + 3) * c : Nat) : Int) := by
      rw [← hRN, ← hcm]; exact e
    have e3 : ((1 + N : Nat) : Int) = 0 := by
      show (1 : Int) + (N : Int) = 0
      have e4 : ((4 * T + 3 : Nat) : Int) * (c : Int) + (c : Int) = 1 + (c : Int) + (N : Int) + ((4 * T + 3 : Nat) : Int) * (c : Int) := by
        have : (((4 * T + 3 + 1) * c : Nat) : Int) = ((4 * T + 3 : Nat) : Int) * (c : Int) + (c : Int) := by
          show (((4 * T + 3 : Nat) : Int) + 1) * (c : Int) = _
          generalize ((4 * T + 3 : Nat) : Int) = D; generalize (c : Int) = C; lib_int
        rw [← this]; exact e2
      generalize ((4 * T + 3 : Nat) : Int) = D at e4; generalize (c : Int) = C at e4; generalize (N : Int) = K at e4 ⊢
      have : 1 + K = (1 + C + K + D * C) - (D * C + C) := by lib_int
      rw [this, ← e4]; lib_int
    exact LibASigmaPrime.ne_zero_sum (Nat.le_refl 1) (Int.ofNat.inj e3)

end LibAEulerPerfect

#print axioms LibAEulerPerfect.cop_succ
#print axioms LibAEulerPerfect.sig_three
#print axioms LibAEulerPerfect.euler_even_perfect

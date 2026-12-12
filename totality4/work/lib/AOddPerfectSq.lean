/-
  lib/AOddPerfectSq.lean — T46 shared library (for agent1/agent2 (odd perfect numbers)):
    odd_mul           (1 + 2a)(1 + 2b) = 1 + 2(a + b + 2ab)
    pow_add', sq_split  q^(a+b) = q^a q^b (axiom-free), (q^(e+1) m)² = q^(2e+2) m²
    sig_sq_odd        n odd, 0 < n:  σ_k(n²) is odd
    odd_perfect_not_sq  n odd, 0 < n:  σ(n²) ≠ 2 n²    (no odd perfect number is a square)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaMod4

namespace LibAOddPerfectSq
open DetChain LibInt LibARSPos LibADconvGe

theorem odd_mul {a b : Int} (ha : NN a) (hb : NN b) :
    ∃ c, NN c ∧ (1 + 2 * a) * (1 + 2 * b) = 1 + 2 * c :=
  ⟨a + b + 2 * (a * b), nn_add (nn_add ha hb) (LibASym2PosAll.nn_mul ⟨2, rfl⟩ (LibASym2PosAll.nn_mul ha hb)), by
    generalize a = X; generalize b = Y; lib_int⟩

theorem pow_add' (q a : Nat) : ∀ b, q ^ (a + b) = q ^ a * q ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show q ^ (a + b) * q = q ^ a * (q ^ b * q)
    rw [pow_add' q a b]; generalize q ^ a = A; generalize q ^ b = B; generalize q = Q; lib_nat

theorem sq_split (q e m : Nat) : (q ^ (e + 1) * m) * (q ^ (e + 1) * m) = q ^ ((e + 1) + (e + 1)) * (m * m) := by
  rw [pow_add' q (e + 1) (e + 1)]; generalize q ^ (e + 1) = A; generalize m = M; lib_nat

theorem sig_sq_odd (k : Nat) : ∀ N n, n ≤ N → 0 < n → ¬ 2 ∣ n →
    ∃ Z, NN Z ∧ LibDivFun.sig intR k (n * n) = 1 + 2 * Z
  | 0, n, hN, hn, _ => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn, hodd => by
    cases Nat.lt_or_ge n 2 with
    | inl h2 =>
      have h1 : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h2) hn
      rw [h1]
      refine ⟨0, ⟨0, rfl⟩, ?_⟩
      have := LibAFusionSigmaK.sigk_geo LibMultUnique.prime2 k 0
      rw [Nat.pow_zero] at this; exact this
    | inr h2 =>
      obtain ⟨q, e, m, hq, he, hm, hm0, hlt⟩ := LibMultUnique.split_one h2
      have hqodd : ¬ 2 ∣ q := fun h => hodd (by rw [he]; exact LibGcd.dvd_mul_right' (LibGcd.dvd_trans' h ⟨q ^ e, by
        show q ^ e * q = q * q ^ e; exact Nat.mul_comm _ _⟩) m)
      have hmodd : ¬ 2 ∣ m := fun h => hodd (by rw [he]; obtain ⟨c, hc⟩ := h; exact ⟨q ^ (e + 1) * c, by
        rw [hc]; generalize q ^ (e + 1) = A; generalize c = C; lib_nat⟩)
      have hmm : ¬ q ∣ m * m := fun h => by
        cases LibGcd.euclid_prime hq.2 h with
        | inl h' => exact hm h'
        | inr h' => exact hm h'
      have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq.1
      rw [he, sq_split, LibASigmaHecke.sig_mul_cop k (LibMobiusPow.pw_pos hq0 _) (Nat.mul_pos hm0 hm0)
        (LibPrimePow.cop_pow hq hmm _)]
      obtain ⟨Z1, hZ1, e1⟩ := LibASigmaParity.sig_odd_pp hq hqodd k ((e + 1) + (e + 1))
      obtain ⟨Z2, hZ2, e2⟩ := sig_sq_odd k N m (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) hm0 hmodd
      rw [e1, e2]
      have e3 : (((e + 1 + (e + 1) + 1 : Nat)) : Int) + 2 * Z1 = 1 + 2 * ((e + 1 : Nat) + Z1) := by
        show ((e + 1 : Nat) : Int) + ((e + 1 : Nat) : Int) + 1 + 2 * Z1 = 1 + 2 * (((e + 1 : Nat) : Int) + Z1)
        generalize ((e + 1 : Nat) : Int) = E; generalize Z1 = Y; lib_int
      rw [e3]
      exact odd_mul (nn_add ⟨e + 1, rfl⟩ hZ1) hZ2

/-- **No odd perfect number is a perfect square.** -/
theorem odd_perfect_not_sq {n : Nat} (hn : 0 < n) (hodd : ¬ 2 ∣ n) :
    LibDivFun.sig intR 1 (n * n) ≠ 2 * ((n * n : Nat) : Int) := fun h => by
  obtain ⟨Z, ⟨N, hN⟩, e⟩ := sig_sq_odd 1 n n (Nat.le_refl n) hn hodd
  rw [h, hN] at e
  have e2 : ((2 * N + 1 : Nat) : Int) = ((2 * (n * n) : Nat) : Int) := by
    show 2 * (N : Int) + 1 = 2 * ((n * n : Nat) : Int)
    rw [e]; generalize (N : Int) = X; lib_int
  exact LibAPerfect.odd_ne_even N (n * n) (Int.ofNat.inj e2)

end LibAOddPerfectSq

#print axioms LibAOddPerfectSq.odd_mul
#print axioms LibAOddPerfectSq.pow_add'
#print axioms LibAOddPerfectSq.sq_split
#print axioms LibAOddPerfectSq.sig_sq_odd
#print axioms LibAOddPerfectSq.odd_perfect_not_sq

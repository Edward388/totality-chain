/-
  lib/acc/AccFpRS.lean — T46 shared library, P vs NP cell 5' (round 256, route (ii) for a general prime p):
  **Razborov–Smolensky modulo a prime p = k + 1 = 2h − 1 for AF formulas whose MOD gates have modulus p** (the
  p-analogue of AccF3RS.rs_f3). For every such formula f with OR/AND fan-in ≤ K and every t ≥ 1, a search over the
  seed list tupL p K t finds τ with |τ| = t such that i3 ∘ apAp p τ f is a ±1-polynomial of degree ≤ (t·k)^(depth f)
  modulo p and p^t · errCntp ell f τ ≤ 2^ell · szA f (rs_fp), where errCntp counts the ell-bit inputs on which the
  approximation is wrong. τ is found by "some element is at most the average" (AccEwAF5.ex_le_avg).
    errCntp, err_le_badp, allq_tupP, rs_fp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpCnt
import lib.acc.AccF3RS

namespace LibAccFpRS
open Found.Pnp815 LibAccF3Deg LibAccF3RS LibAccEwAF2 LibAccEwAF3 LibAccEwAF5 LibAccSmallBias LibAccUnionL LibAccRSCount
  LibAccEwMulti LibAccEwSplit LibAccFpDeg LibAccFpAp LibAccFpCnt

/-- the number of ell-bit inputs on which the approximation modulo P is wrong. -/
def errCntp (P ell : Nat) (f : AF) (τ : List (List Nat)) : Nat :=
  sumS (fun y => ib (xor (apAp P τ f y) (evA (asgB y) f))) (cube ell)

theorem err_le_badp (P : Nat) (hP : 0 < P) (f : AF) (hm : ModPp P f) (τ : List (List Nat)) (y : List Bool) :
    ib (xor (apAp P τ f y) (evA (asgB y) f)) ≤ ib (badAp P τ y f) := by
  cases hb : badAp P τ y f with
  | true => cases xor (apAp P τ f y) (evA (asgB y) f) <;> decide
  | false =>
    rw [ap_ok P hP τ y f hm hb]
    cases evA (asgB y) f <;> decide

theorem allq_tupP (P K : Nat) : ∀ t, AllQ (fun τ : List (List Nat) => τ.length = t) (LibAccListed.tupL P K t)
  | 0 => ⟨rfl, trivial⟩
  | t + 1 => allQ_consL t _ (allq_tupP P K t) _

/-- **Razborov–Smolensky modulo p.** -/
theorem rs_fp (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (ell K t : Nat) (ht : 1 ≤ t) (f : AF) (hm : ModPp (k + 1) f) (hK : FanK K f) :
    ∃ τ : List (List Nat), τ.length = t ∧
      DegTp ((k + 1 : Nat) : Int) ell ((t * k) ^ dpA f) (fun y => i3 (apAp (k + 1) τ f y)) ∧
      (k + 1) ^ t * errCntp (k + 1) ell f τ ≤ 2 ^ ell * szA f := by
  have hP : 0 < k + 1 := Nat.succ_pos k
  have hsum : sumS (fun τ => (k + 1) ^ t * errCntp (k + 1) ell f τ) (LibAccListed.tupL (k + 1) K t) ≤
      (LibAccListed.tupL (k + 1) K t).length * (2 ^ ell * szA f) := by
    have s1 : sumS (fun τ => errCntp (k + 1) ell f τ) (LibAccListed.tupL (k + 1) K t) ≤
        sumS (fun y => sumS (fun τ => ib (badAp (k + 1) τ y f)) (LibAccListed.tupL (k + 1) K t)) (cube ell) := by
      rw [LibAccEwProb.swap_sum (fun y τ => ib (badAp (k + 1) τ y f))]
      exact sumS_le (fun τ => sumS_le (fun y => err_le_badp (k + 1) hP f hm τ y) _) _
    have s2 : sumS (fun y => sumS (fun τ => ib (badAp (k + 1) τ y f)) (LibAccListed.tupL (k + 1) K t) * (k + 1) ^ t) (cube ell) ≤
        sumS (fun _ => gcA f * (k + 1) ^ (K * t)) (cube ell) :=
      sumS_le (fun y => by rw [Nat.mul_comm]; exact bad_cntp (k + 1) hP K t y f hK) _
    rw [LibAccFqRounds.sumS_mul, sumS_const, len_sum, LibAccEwAvg.len_cube] at s2
    have s3 : sumS (fun τ => (k + 1) ^ t * errCntp (k + 1) ell f τ) (LibAccListed.tupL (k + 1) K t) =
        sumS (fun τ => errCntp (k + 1) ell f τ) (LibAccListed.tupL (k + 1) K t) * (k + 1) ^ t := by
      rw [← LibAccFqRounds.sumS_mul]; exact LibAccFqRounds.sumS_congr (fun τ => Nat.mul_comm _ _) _
    rw [s3, LibAccConvClosed.len_tupL, pow_mul']
    refine Nat.le_trans (Nat.mul_le_mul_right _ s1) (Nat.le_trans s2 ?_)
    have hg := gc_le_sz f
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2 ^ ell) hg))
    generalize gcA f = G; generalize (k + 1) ^ (K * t) = N; generalize 2 ^ ell = Q; lib_nat
  have hpos : 0 < (LibAccListed.tupL (k + 1) K t).length := by
    rw [LibAccConvClosed.len_tupL]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one
      (LibAccEwParam.one_le_pow _ (LibAccEwParam.one_le_pow (k + 1) (Nat.le_add_left 1 k) K) t)
  have ⟨τ, hτt, hτ⟩ := ex_le_avg _ _ _ _ (allq_tupP (k + 1) K t) hpos hsum
  obtain ⟨n, hn⟩ := Nat.le.dest (dgp_pow k t hk ht f)
  exact ⟨τ, hτt, hn ▸ degTp_mono (deg_app k hk hq hO hh ell t τ hτt f) n, hτ⟩

end LibAccFpRS

#print axioms LibAccFpRS.err_le_badp
#print axioms LibAccFpRS.allq_tupP
#print axioms LibAccFpRS.rs_fp

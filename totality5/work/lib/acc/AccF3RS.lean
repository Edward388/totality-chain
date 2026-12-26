/-
  lib/acc/AccF3RS.lean — T46 shared library, P vs NP cell 5' (round 235, route (ii)): **Razborov–Smolensky over F_3
  for AF formulas whose MOD gates have modulus 3**. For every such formula f with OR/AND fan-in ≤ K and every t ≥ 1, a
  search over the seed list tupL 3 K t finds τ with |τ| = t such that
      i3 ∘ apA3 τ f is a ±1-polynomial of degree ≤ (t + t)^(depth f) modulo 3   and
      3^t · errCnt3 ell f τ ≤ 2^ell · szA f,
  where errCnt3 counts the ell-bit inputs y with apA3 τ f y ≠ evA (asgB y) f (rs_f3). τ is found by "some element is
  at most the average" (AccEwAF5.ex_le_avg), no random choice.
    errCnt3, err_le_bad3, pow_mul', allQ_app, allQ_map, allQ_consL, allq_tup, rs_f3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF3Cnt
import lib.acc.AccEwAF5
import lib.acc.AccConvClosed

namespace LibAccF3RS
open Found.Pnp815 LibAccF3Deg LibAccF3Gate LibAccF3Ap LibAccF3Cnt LibAccEwAF2 LibAccEwAF3 LibAccEwAF5 LibAccSmallBias
  LibAccUnionL LibAccRSCount LibAccEwMulti LibAccEwSplit

/-- the number of ell-bit inputs on which the F_3 approximation is wrong. -/
def errCnt3 (ell : Nat) (f : AF) (τ : List (List Nat)) : Nat :=
  sumS (fun y => ib (xor (apA3 τ f y) (evA (asgB y) f))) (cube ell)

theorem err_le_bad3 (f : AF) (hm : ModP3 f) (τ : List (List Nat)) (y : List Bool) :
    ib (xor (apA3 τ f y) (evA (asgB y) f)) ≤ ib (badA3 τ y f) := by
  cases hb : badA3 τ y f with
  | true => cases xor (apA3 τ f y) (evA (asgB y) f) <;> decide
  | false =>
    rw [ap3_ok τ y f hm hb]
    cases evA (asgB y) f <;> decide

theorem pow_mul' (a n : Nat) : ∀ t, (a ^ n) ^ t = a ^ (n * t)
  | 0 => rfl
  | t + 1 => by
    show (a ^ n) ^ t * a ^ n = a ^ (n * t + n)
    rw [pow_mul' a n t, LibAccRSRounds.pow_add']

theorem allQ_app {X : Type} (Q : X → Prop) : ∀ (a b : List X), AllQ Q a → AllQ Q b → AllQ Q (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, allQ_app Q a b ha.2 hb⟩

theorem allQ_map {X : Type} (x : X) (t : Nat) : ∀ l : List (List X), AllQ (fun τ : List X => τ.length = t) l →
    AllQ (fun τ : List X => τ.length = t + 1) (l.map (fun as => x :: as))
  | [], _ => trivial
  | _ :: l, h => ⟨congrArg (· + 1) h.1, allQ_map x t l h.2⟩

theorem allQ_consL {X : Type} (t : Nat) (l2 : List (List X)) (h : AllQ (fun τ : List X => τ.length = t) l2) :
    ∀ l1 : List X, AllQ (fun τ : List X => τ.length = t + 1) (LibAccListed.consL l1 l2)
  | [] => trivial
  | a :: l => allQ_app _ _ _ (allQ_map a t l2 h) (allQ_consL t l2 h l)

theorem allq_tup (K : Nat) : ∀ t, AllQ (fun τ : List (List Nat) => τ.length = t) (LibAccListed.tupL 3 K t)
  | 0 => ⟨rfl, trivial⟩
  | t + 1 => allQ_consL t _ (allq_tup K t) _

/-- **Razborov–Smolensky over F_3.** -/
theorem rs_f3 (ell K t : Nat) (ht : 1 ≤ t) (f : AF) (hm : ModP3 f) (hK : FanK K f) :
    ∃ τ : List (List Nat), τ.length = t ∧ DegT ell ((t + t) ^ dpA f) (fun y => i3 (apA3 τ f y)) ∧
      3 ^ t * errCnt3 ell f τ ≤ 2 ^ ell * szA f := by
  have hsum : sumS (fun τ => 3 ^ t * errCnt3 ell f τ) (LibAccListed.tupL 3 K t) ≤
      (LibAccListed.tupL 3 K t).length * (2 ^ ell * szA f) := by
    have s1 : sumS (fun τ => errCnt3 ell f τ) (LibAccListed.tupL 3 K t) ≤
        sumS (fun y => sumS (fun τ => ib (badA3 τ y f)) (LibAccListed.tupL 3 K t)) (cube ell) := by
      rw [LibAccEwProb.swap_sum (fun y τ => ib (badA3 τ y f))]
      exact sumS_le (fun τ => sumS_le (fun y => err_le_bad3 f hm τ y) _) _
    have s2 : sumS (fun y => sumS (fun τ => ib (badA3 τ y f)) (LibAccListed.tupL 3 K t) * 3 ^ t) (cube ell) ≤
        sumS (fun _ => gcA f * 3 ^ (K * t)) (cube ell) :=
      sumS_le (fun y => by rw [Nat.mul_comm]; exact bad_cnt3 K t y f hK) _
    rw [LibAccFqRounds.sumS_mul, sumS_const, len_sum, LibAccEwAvg.len_cube] at s2
    have s3 : sumS (fun τ => 3 ^ t * errCnt3 ell f τ) (LibAccListed.tupL 3 K t) =
        sumS (fun τ => errCnt3 ell f τ) (LibAccListed.tupL 3 K t) * 3 ^ t := by
      rw [← LibAccFqRounds.sumS_mul]; exact LibAccFqRounds.sumS_congr (fun τ => Nat.mul_comm _ _) _
    rw [s3, LibAccConvClosed.len_tupL, pow_mul']
    refine Nat.le_trans (Nat.mul_le_mul_right _ s1) (Nat.le_trans s2 ?_)
    have hg := gc_le_sz f
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2 ^ ell) hg))
    generalize gcA f = G; generalize 3 ^ (K * t) = N; generalize 2 ^ ell = P; lib_nat
  have hpos : 0 < (LibAccListed.tupL 3 K t).length := by
    rw [LibAccConvClosed.len_tupL]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one
      (LibAccEwParam.one_le_pow _ (LibAccEwParam.one_le_pow 3 (Nat.le_add_left 1 2) K) t)
  have ⟨τ, hτt, hτ⟩ := ex_le_avg _ _ _ _ (allq_tup K t) hpos hsum
  obtain ⟨n, hn⟩ := Nat.le.dest (dg3_pow t ht f)
  exact ⟨τ, hτt, hn ▸ degT_mono (deg_ap3 ell t τ hτt f) n, hτ⟩

end LibAccF3RS

#print axioms LibAccF3RS.err_le_bad3
#print axioms LibAccF3RS.pow_mul'
#print axioms LibAccF3RS.allQ_app
#print axioms LibAccF3RS.allQ_map
#print axioms LibAccF3RS.allQ_consL
#print axioms LibAccF3RS.allq_tup
#print axioms LibAccF3RS.rs_f3

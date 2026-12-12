/-
  lib/APerfect.lean — T46 shared library (for agent1/agent2 (divisor functions; Euclid's perfect numbers)):
    odd_ne_even    2c + 1 ≠ 2d
    geo2           geo(2, a) + 1 = 2^(a+1)              (σ(2^a) = 2^(a+1) − 1)
    euclid_perfect q = 2^(a+1) − 1 prime  ⇒  σ(2^a q) = 2 · 2^a q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigmaGe2

namespace LibAPerfect
open DetChain LibInt LibAFusionCount

theorem odd_ne_even : ∀ c d : Nat, 2 * c + 1 ≠ 2 * d
  | 0, 0, h => Nat.noConfusion h
  | 0, d + 1, h => by
    have h' : Nat.succ 0 = Nat.succ (Nat.succ (2 * d)) := h
    exact Nat.noConfusion (Nat.succ.inj h')
  | c + 1, 0, h => Nat.noConfusion h
  | c + 1, d + 1, h => by
    have h' : Nat.succ (Nat.succ (Nat.succ (2 * c))) = Nat.succ (Nat.succ (2 * d)) := h
    exact odd_ne_even c d (Nat.succ.inj (Nat.succ.inj h'))

theorem geo2 : ∀ a, geo ((2 ^ 1 : Nat) : Int) a + 1 = ((2 ^ (a + 1) : Nat) : Int)
  | 0 => rfl
  | a + 1 => by
    have ih := geo2 a
    show 1 + ((2 ^ 1 : Nat) : Int) * geo ((2 ^ 1 : Nat) : Int) a + 1 = ((2 ^ (a + 1) * 2 : Nat) : Int)
    rw [show ((2 ^ (a + 1) * 2 : Nat) : Int) = ((2 ^ (a + 1) : Nat) : Int) * 2 from rfl, ← ih]
    show 1 + 2 * geo ((2 ^ 1 : Nat) : Int) a + 1 = (geo ((2 ^ 1 : Nat) : Int) a + 1) * 2
    generalize geo ((2 ^ 1 : Nat) : Int) a = G; lib_int

/-- **Euclid: 2^a (2^(a+1) − 1) is perfect when 2^(a+1) − 1 is prime.** -/
theorem euclid_perfect {a q : Nat} (hq : LibPrimePow.Prime q) (he : q + 1 = 2 ^ (a + 1)) :
    LibDivFun.sig intR 1 (2 ^ a * q) = 2 * ((2 ^ a * q : Nat) : Int) := by
  have h2 : ¬ 2 ∣ q := fun ⟨c, hc⟩ => by
    rw [hc] at he
    exact odd_ne_even c (2 ^ a) (he.trans (Nat.mul_comm _ _))
  have hc := LibPrimePow.cop_pow LibMultUnique.prime2 h2 a
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq.1
  rw [LibASigmaHecke.sig_mul_cop 1 (LibMobiusPow.pw_pos (Nat.zero_lt_succ 1) a) hq0 hc,
    LibAFusionSigmaK.sigk_geo LibMultUnique.prime2, LibASigmaRec.sigk_p hq]
  have hg := geo2 a
  have heI : ((q : Nat) : Int) + 1 = ((2 ^ (a + 1) : Nat) : Int) := congrArg (fun n : Nat => (n : Int)) he
  have hG : geo ((2 ^ 1 : Nat) : Int) a = (q : Int) := by
    have := hg.trans heI.symm
    generalize geo ((2 ^ 1 : Nat) : Int) a = G at this ⊢; generalize (q : Int) = Q at this ⊢
    have h3 : G = G + 1 - 1 := by lib_int
    rw [h3, this]; lib_int
  rw [hG]
  show (q : Int) * (1 + ((q ^ 1 : Nat) : Int) * 1) = 2 * (((2 ^ a : Nat) : Int) * (q : Int))
  rw [LibASym2Prime.pow_one']
  have h4 : (1 : Int) + (q : Int) * 1 = ((2 ^ a : Nat) : Int) * 2 := by
    rw [show ((2 ^ a : Nat) : Int) * 2 = ((2 ^ (a + 1) : Nat) : Int) from rfl, ← heI]
    generalize (q : Int) = Q; lib_int
  rw [h4]; generalize (q : Int) = Q; generalize ((2 ^ a : Nat) : Int) = T; lib_int

end LibAPerfect

#print axioms LibAPerfect.odd_ne_even
#print axioms LibAPerfect.geo2
#print axioms LibAPerfect.euclid_perfect

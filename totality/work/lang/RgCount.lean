/-
  lang/RgCount — T51 / G4 (b1) at all n, (sw4 s1) counting tool: **a < m ⇒ a occurs exactly once in rg m = [0, …, m−1]**
  (count_rg), and not at all when m ≤ a (count_rg0).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.RangeSplit
import lang.CMInert
import lang.ConvMult
import lib.RingTac

namespace RgCount

open DetChain YMChain FiniteRecChain RangeSplit

local notation "Z" => LibInt.intR

theorem lt_ne (a n : Nat) (h : a < n) : ¬ n = a := fun e => Nat.lt_irrefl a (by rw [e] at h; exact h)

theorem count_rg0 (a : Nat) : ∀ m, m ≤ a → sumK Z (fun x => delta Z x a) (rg m) = (Z).zero
  | 0, _ => rfl
  | m + 1, h => by
    show sumK Z (fun x => delta Z x a) (rg m ++ [m]) = (Z).zero
    rw [CMInert.sumK_app', count_rg0 a m (Nat.le_trans (Nat.le_succ m) h)]
    show (Z).add (Z).zero ((Z).add (delta Z m a) (Z).zero) = (Z).zero
    rw [ConvMult.dneg (fun e => lt_ne m a h e.symm)]
    lib_ring

theorem count_rg (a : Nat) : ∀ m, a < m → sumK Z (fun x => delta Z x a) (rg m) = (Z).one
  | 0, h => absurd h (Nat.not_lt_zero a)
  | m + 1, h => by
    show sumK Z (fun x => delta Z x a) (rg m ++ [m]) = (Z).one
    rw [CMInert.sumK_app']
    show (Z).add (sumK Z (fun x => delta Z x a) (rg m)) ((Z).add (delta Z m a) (Z).zero) = (Z).one
    cases Nat.lt_or_ge a m with
    | inl hl =>
      rw [count_rg a m hl, ConvMult.dneg (lt_ne a m hl)]
      lib_ring
    | inr hg =>
      have e : m = a := Nat.le_antisymm hg (Nat.le_of_lt_succ h)
      rw [count_rg0 a m hg, ConvMult.dpos e]
      lib_ring

end RgCount

#print axioms RgCount.lt_ne
#print axioms RgCount.count_rg0
#print axioms RgCount.count_rg

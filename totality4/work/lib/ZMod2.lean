/-
  lib/ZMod2.lean — T46 shared library (G1093a): integer-window sums split by parity.

    sum_two    Σ_{i<2N} g i = Σ_{t<N} (g(2t) + g(2t+1))
    zs_mod2    Supp G (2n) ⇒ zs G (2n) = zs (t ↦ G(2t)) n + zs (t ↦ G(2t+1)) n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ZSplit

namespace LibZMod2
open DetChain LibRing LibSum LibSemi LibInt LibMacMahon LibZSum LibZSplit LibQBinom

variable {R : Type} (K : CRing R)

theorem sum_two (g : Nat → R) : ∀ N, sum (toSemi K) g (rng (2 * N))
    = sum (toSemi K) (fun t => K.add (g (2 * t)) (g (2 * t + 1))) (rng N)
  | 0 => rfl
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by lib_nat, sum_rng_succ (toSemi K) g (2 * N + 1), sum_rng_succ (toSemi K) g (2 * N),
      sum_two g N, sum_rng_succ (toSemi K) (fun t => K.add (g (2 * t)) (g (2 * t + 1))) N]
    show K.add (K.add (sum (toSemi K) (fun t => K.add (g (2 * t)) (g (2 * t + 1))) (rng N)) (g (2 * N))) (g (2 * N + 1))
      = K.add (sum (toSemi K) (fun t => K.add (g (2 * t)) (g (2 * t + 1))) (rng N)) (K.add (g (2 * N)) (g (2 * N + 1)))
    lib_ring

theorem zs_mod2 (G : Int → R) (n : Nat) (hS : Supp K G (2 * n)) :
    zs K G (2 * n) = K.add (zs K (fun t => G (2 * t)) n) (zs K (fun t => G (2 * t + 1)) n) := by
  have hw := zs_window K G (2 * n) hS 0 1
  rw [← hw]
  rw [show 0 + (2 * n + 2 * n + 1) + 1 = 2 * (n + n + 1) by lib_nat, sum_two K _ (n + n + 1)]
  unfold zs
  refine Eq.trans (sum_ext (toSemi K) _ _ (fun t => ?_) _) (sum_add (toSemi K) _ _ _)
  have e : ∀ s : Nat, Int.ofNat (2 * t + s) - Int.ofNat (2 * n + 0) = 2 * (Int.ofNat t - Int.ofNat n) + Int.ofNat s := fun s => by
    show 2 * Int.ofNat t + Int.ofNat s - (2 * Int.ofNat n + 0) = _; lib_int
  show K.add (G (Int.ofNat (2 * t + 0) - Int.ofNat (2 * n + 0))) (G (Int.ofNat (2 * t + 1) - Int.ofNat (2 * n + 0))) = _
  rw [e 0, e 1, show 2 * (Int.ofNat t - Int.ofNat n) + Int.ofNat 0 = 2 * (Int.ofNat t - Int.ofNat n) by lib_int]
  rfl

end LibZMod2

#print axioms LibZMod2.zs_mod2

#print axioms LibZMod2.sum_two

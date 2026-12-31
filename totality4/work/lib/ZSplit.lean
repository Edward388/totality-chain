/-
  lib/ZSplit.lean — T46 shared library (G1087g): integer-window sums — halves and residues mod 3.

    zs_succ     zs F (n+1) = F(−(n+1)) + zs F n + F(n+1)
    zs_halves   zs F n = Σ_{i≤n} F i + Σ_{i<n} F(−(i+1))       (the two-half form used by the triple-product files)
    sum_three   Σ_{i<3N} g i = Σ_{t<N} (g(3t) + g(3t+1) + g(3t+2))
    zs_mod3     Supp G (3n) ⇒ zs G (3n) = Σ_{s<3} zs (t ↦ G(3t + s)) n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ZSum

namespace LibZSplit
open DetChain LibRing LibSum LibSemi LibInt LibMacMahon LibZSum LibQBinom

variable {R : Type} (K : CRing R)

theorem zs_succ (F : Int → R) (n : Nat) :
    zs K F (n + 1) = K.add (K.add (F (- Int.ofNat (n + 1))) (zs K F n)) (F (Int.ofNat (n + 1))) := by
  unfold zs
  rw [show n + 1 + (n + 1) + 1 = (n + n + 1 + 1) + 1 by lib_nat, sum_rng_succ (toSemi K), sum_head K _ (n + n + 1)]
  rw [show Int.ofNat 0 - Int.ofNat (n + 1) = - Int.ofNat (n + 1) by show 0 - Int.ofNat (n + 1) = _; lib_int,
    show Int.ofNat (n + n + 1 + 1) - Int.ofNat (n + 1) = Int.ofNat (n + 1) by
      show Int.ofNat n + Int.ofNat n + 1 + 1 - (Int.ofNat n + 1) = Int.ofNat n + 1; lib_int]
  rw [sum_ext (toSemi K) (fun j => F (Int.ofNat (j + 1) - Int.ofNat (n + 1))) (fun i => F (Int.ofNat i - Int.ofNat n))
    (fun j => congrArg F (show Int.ofNat (j + 1) - Int.ofNat (n + 1) = Int.ofNat j - Int.ofNat n by
      show Int.ofNat j + 1 - (Int.ofNat n + 1) = _; lib_int)) _]
  rfl

theorem zs_halves (F : Int → R) : ∀ n : Nat,
    zs K F n = K.add (sum (toSemi K) (fun i => F (Int.ofNat i)) (rng (n + 1))) (sum (toSemi K) (fun i => F (- Int.ofNat (i + 1))) (rng n))
  | 0 => by
    show K.add (F (Int.ofNat 0 - Int.ofNat 0)) K.zero = K.add (K.add (F (Int.ofNat 0)) K.zero) K.zero
    rw [show Int.ofNat 0 - Int.ofNat 0 = Int.ofNat 0 from rfl]
    lib_ring
  | n + 1 => by
    rw [zs_succ, zs_halves F n, sum_rng_succ (toSemi K) (fun i => F (Int.ofNat i)) (n + 1),
      sum_rng_succ (toSemi K) (fun i => F (- Int.ofNat (i + 1))) n]
    show _ = K.add (K.add (sum (toSemi K) (fun i => F (Int.ofNat i)) (rng (n + 1))) (F (Int.ofNat (n + 1))))
      (K.add (sum (toSemi K) (fun i => F (- Int.ofNat (i + 1))) (rng n)) (F (- Int.ofNat (n + 1))))
    lib_ring

theorem sum_three (g : Nat → R) : ∀ N, sum (toSemi K) g (rng (3 * N))
    = sum (toSemi K) (fun t => K.add (K.add (g (3 * t)) (g (3 * t + 1))) (g (3 * t + 2))) (rng N)
  | 0 => rfl
  | N + 1 => by
    rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by lib_nat, sum_rng_succ (toSemi K) g (3 * N + 1 + 1), sum_rng_succ (toSemi K) g (3 * N + 1),
      sum_rng_succ (toSemi K) g (3 * N), sum_three g N,
      sum_rng_succ (toSemi K) (fun t => K.add (K.add (g (3 * t)) (g (3 * t + 1))) (g (3 * t + 2))) N]
    show K.add (K.add (K.add (sum (toSemi K) (fun t => K.add (K.add (g (3 * t)) (g (3 * t + 1))) (g (3 * t + 2))) (rng N)) (g (3 * N)))
        (g (3 * N + 1))) (g (3 * N + 1 + 1))
      = K.add (sum (toSemi K) (fun t => K.add (K.add (g (3 * t)) (g (3 * t + 1))) (g (3 * t + 2))) (rng N))
          (K.add (K.add (g (3 * N)) (g (3 * N + 1))) (g (3 * N + 1 + 1)))
    lib_ring

theorem zs_mod3 (G : Int → R) (n : Nat) (hS : Supp K G (3 * n)) :
    zs K G (3 * n) = K.add (K.add (zs K (fun t => G (3 * t)) n) (zs K (fun t => G (3 * t + 1)) n)) (zs K (fun t => G (3 * t + 2)) n) := by
  have hw := zs_window K G (3 * n) hS 0 2
  rw [← hw]
  rw [show 0 + (3 * n + 3 * n + 1) + 2 = 3 * (n + n + 1) by lib_nat, sum_three K _ (n + n + 1)]
  unfold zs
  refine Eq.trans (sum_ext (toSemi K) _ _ (fun t => ?_) _)
    (Eq.trans (sum_add (toSemi K) _ _ _) (congrArg (fun x => K.add x _) (sum_add (toSemi K) _ _ _)))
  have e : ∀ s : Nat, Int.ofNat (3 * t + s) - Int.ofNat (3 * n + 0) = 3 * (Int.ofNat t - Int.ofNat n) + Int.ofNat s := fun s => by
    show 3 * Int.ofNat t + Int.ofNat s - (3 * Int.ofNat n + 0) = _; lib_int
  show K.add (K.add (G (Int.ofNat (3 * t + 0) - Int.ofNat (3 * n + 0))) (G (Int.ofNat (3 * t + 1) - Int.ofNat (3 * n + 0))))
      (G (Int.ofNat (3 * t + 2) - Int.ofNat (3 * n + 0))) = _
  rw [e 0, e 1, e 2, show 3 * (Int.ofNat t - Int.ofNat n) + Int.ofNat 0 = 3 * (Int.ofNat t - Int.ofNat n) by lib_int]
  rfl

end LibZSplit

#print axioms LibZSplit.zs_halves
#print axioms LibZSplit.zs_mod3

#print axioms LibZSplit.zs_succ
#print axioms LibZSplit.sum_three

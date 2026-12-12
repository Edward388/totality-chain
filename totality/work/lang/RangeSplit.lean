/-
  lang/RangeSplit — T51 / G4 (b1) at all n, (pp2) step (r1) of the Hensel count: **a sum over [0, M p) is a double sum
  over a₀ < M and s < p of a₀ + M s**, and a sum over the residues of ℤ/(k+1) is a sum over [0, k + 1):
    sum_add   Σ_{x < a + b} f x = Σ_{x < a} f x + Σ_{x < b} f (x + a)
    sum_mul   Σ_{x < M p} f x = Σ_{s < p} Σ_{x < M} f (x + M s)
    allZ_rg   Σ_{z ∈ allZ k n} f z.val = Σ_{x < n} f x   (n ≤ k + 1)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CMInert
import lib.IntRing
import lib.RingTac

namespace RangeSplit

open FTAChain DetChain YMChain ZMod CMInert

local notation "Z" => LibInt.intR

def rg : Nat → List Nat
  | 0 => []
  | n + 1 => rg n ++ [n]

theorem sum_add (f : Nat → Int) (a : Nat) : ∀ b,
    sumK Z f (rg (a + b)) = (Z).add (sumK Z f (rg a)) (sumK Z (fun x => f (x + a)) (rg b))
  | 0 => by
    show sumK Z f (rg a) = (Z).add (sumK Z f (rg a)) (Z).zero
    lib_ring
  | b + 1 => by
    show sumK Z f (rg (a + b) ++ [a + b]) = (Z).add (sumK Z f (rg a)) (sumK Z (fun x => f (x + a)) (rg b ++ [b]))
    rw [sumK_append, sumK_append, sum_add f a b]
    show (Z).add ((Z).add (sumK Z f (rg a)) (sumK Z (fun x => f (x + a)) (rg b))) ((Z).add (f (a + b)) (Z).zero)
      = (Z).add (sumK Z f (rg a)) ((Z).add (sumK Z (fun x => f (x + a)) (rg b)) ((Z).add (f (b + a)) (Z).zero))
    rw [nadd_comm b a]
    lib_ring

theorem sum_mul (f : Nat → Int) (M : Nat) : ∀ p,
    sumK Z f (rg (M * p)) = sumK Z (fun s => sumK Z (fun x => f (x + M * s)) (rg M)) (rg p)
  | 0 => rfl
  | p + 1 => by
    show sumK Z f (rg (M * p + M)) = sumK Z (fun s => sumK Z (fun x => f (x + M * s)) (rg M)) (rg p ++ [p])
    rw [sum_add f (M * p) M, sum_mul f M p, sumK_append]
    show (Z).add (sumK Z (fun s => sumK Z (fun x => f (x + M * s)) (rg M)) (rg p)) (sumK Z (fun x => f (x + M * p)) (rg M))
      = (Z).add (sumK Z (fun s => sumK Z (fun x => f (x + M * s)) (rg M)) (rg p))
          ((Z).add (sumK Z (fun x => f (x + M * p)) (rg M)) (Z).zero)
    lib_ring

theorem allZ_rg (k : Nat) (f : Nat → Int) : ∀ n, n ≤ k + 1 → sumK Z (fun z : Zp k => f z.val) (allZ k n) = sumK Z f (rg n)
  | 0, _ => rfl
  | n + 1, h => by
    show sumK Z (fun z : Zp k => f z.val) (allZ k n ++ [mk k n]) = sumK Z f (rg n ++ [n])
    rw [sumK_append, sumK_append, allZ_rg k f n (Nat.le_of_succ_le h)]
    show (Z).add (sumK Z f (rg n)) ((Z).add (f (md k n)) (Z).zero) = (Z).add (sumK Z f (rg n)) ((Z).add (f n) (Z).zero)
    rw [md_small k n h]

end RangeSplit

#print axioms RangeSplit.sum_add
#print axioms RangeSplit.sum_mul
#print axioms RangeSplit.allZ_rg

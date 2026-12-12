/-
  lib/NormOneMinus.lean — T46 shared library (G1627): in ℤ[ζ_ℓ] = ℤ[x]/(Φ_ℓ) (ℓ = n + 2, n ≥ 1),
  N(1 − ζ) = Φ_ℓ(1) = ℓ, and 1 − ζ divides ℓ.

    sum_one          Σ_{i<m} 1 = m in ℤ
    nP_one_sub_t     N(1 − t) = ℓ
    one_sub_t_dvd    ∃ β, (1 − t)·β = ℓ
    nP_x_sub_t       N(x − t) = x^ℓ + Σ_{i<ℓ−1} x^i   (any x ∈ ℤ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormChar
import lib.NormAdj
import lib.NormPhi

namespace LibNormOneMinus
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibQMono LibSum LibSemi LibPhiRed LibQNorm LibNormPhi

/-- 1 − t in ℤ[ζ_ℓ] -/
def oneSubT (n : Nat) : TP Int n := (phiR n).add (mono LibInt.intR n 0 1) ((phiR n).neg (tt LibInt.intR n))

theorem sum_one : ∀ m : Nat, sum (toSemi LibInt.intR) (fun _ => (1 : Int)) (rng m) = Int.ofNat m
  | 0 => rfl
  | m + 1 => by
    rw [sum_rng_succ (toSemi LibInt.intR), sum_one m]; rfl

/-- **N(x − t) = Φ_ℓ(x).** -/
theorem nP_x_sub_t (n : Nat) (hn : 1 ≤ n) (x : Int) :
    nP n ((phiR n).add (mono LibInt.intR n 0 x) ((phiR n).neg (tt LibInt.intR n)))
      = LibInt.intR.add (pw LibInt.intR x (n + 1)) (sum (toSemi LibInt.intR) (fun i => pw LibInt.intR x i) (rng (n + 1))) := by
  show normQ LibInt.intR n (phig n) (phig_supp n) _ = _
  refine (LibNormChar.norm_char LibInt.intR n (phig n) (phig_supp n) hn x).trans ?_
  exact congrArg (LibInt.intR.add (pw LibInt.intR x (n + 1))) (sum_ext_mem (toSemi LibInt.intR) _ _ (rng (n + 1)) (fun i hi => by
    show LibInt.intR.mul (phig n i) (pw LibInt.intR x i) = pw LibInt.intR x i
    rw [phig_one n i (Nat.le_of_lt_succ (LibBinom.mem_rng hi))]
    generalize pw LibInt.intR x i = a; show LibInt.intR.mul LibInt.intR.one a = a; lib_ring))

/-- **N(1 − ζ) = ℓ.** -/
theorem nP_one_sub_t (n : Nat) (hn : 1 ≤ n) : nP n (oneSubT n) = Int.ofNat (n + 2) := by
  show nP n ((phiR n).add (mono LibInt.intR n 0 1) ((phiR n).neg (tt LibInt.intR n))) = _
  rw [nP_x_sub_t n hn 1]
  show LibInt.intR.add (pw LibInt.intR LibInt.intR.one (n + 1))
    (sum (toSemi LibInt.intR) (fun i => pw LibInt.intR LibInt.intR.one i) (rng (n + 1))) = _
  rw [LibFermat.pw_one LibInt.intR (n + 1),
    sum_ext (toSemi LibInt.intR) _ (fun _ => (1 : Int)) (fun i => LibFermat.pw_one LibInt.intR i), sum_one]
  show Int.ofNat (1 + (n + 1)) = Int.ofNat (n + 2)
  rw [Nat.add_comm 1 (n + 1)]

/-- **1 − ζ divides ℓ in ℤ[ζ_ℓ].** -/
theorem one_sub_t_dvd (n : Nat) (hn : 1 ≤ n) :
    ∃ β : TP Int n, (phiR n).mul (oneSubT n) β = mono LibInt.intR n 0 (Int.ofNat (n + 2)) := by
  obtain ⟨β, hβ⟩ := LibNormAdj.norm_adj LibInt.intR n (phig n) (phig_supp n) hn (oneSubT n)
  refine ⟨β, hβ.trans ?_⟩
  show mono LibInt.intR n 0 (nP n (oneSubT n)) = _
  rw [nP_one_sub_t n hn]

end LibNormOneMinus

#print axioms LibNormOneMinus.sum_one
#print axioms LibNormOneMinus.nP_x_sub_t
#print axioms LibNormOneMinus.nP_one_sub_t
#print axioms LibNormOneMinus.one_sub_t_dvd

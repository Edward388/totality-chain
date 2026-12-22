import lib.acc.AccOrAmp
import lib.acc.AccDegCirc
/-
  lib/acc/AccOrDeg.lean — T46 shared library, P vs NP cell 5' (round 436, approximating OR mod 3, part 3: degree). With
  the seed fixed, the subset sum S x = lsum s x n is a weighted sum of input bits (degree ≤ 1, lsum_deg), each factor
  1 + 2 (S x)^2 has degree ≤ 2, the product over t subsets has degree ≤ 2t (pq_deg), and the OR approximator orA has
  degree ≤ 2t mod 3 (orA_deg).
    lsum_eq, resp_lsum, lsum_deg, resp_pq, pq_deg, orA_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccOrDeg
open LibMod (md md_md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDeg3 (Deg Resp deg_congr deg_add deg_smul deg_const)
open LibAccDegMul (resp_mul deg_mul)
open LibAccDegGate (resp_gsum sum_deg var var_deg deg_up)
open LibAccDegCirc (resp_var)
open LibAccOrApprox (lsum)
open LibAccOrAmp (pq orA)

theorem lsum_eq (s x : Nat → Bool) (n : Nat) : lsum s x n = gsum (fun i => cond (s i) 1 0 * var i x) n :=
  gsum_congr _ _ n (fun i _ => by
    show cond (s i && x i) 1 0 = cond (s i) 1 0 * cond (x i) 1 0
    cases s i <;> cases x i <;> rfl)

theorem resp_lsum (s : Nat → Bool) (n : Nat) : Resp (fun x => lsum s x n) := fun x y e => by
  show lsum s x n = lsum s y n
  rw [lsum_eq, lsum_eq]
  exact resp_gsum (fun i => cond (s i) 1 0) var resp_var n x y e

theorem lsum_deg (s : Nat → Bool) (n : Nat) : Deg 1 (fun x => lsum s x n) :=
  deg_congr 1 _ _ (fun x => by rw [lsum_eq]) (sum_deg 1 (fun i => cond (s i) 1 0) var var_deg n)

theorem resp_pq (n : Nat) : ∀ ss : List (Nat → Bool), Resp (fun x => pq x n ss)
  | [] => fun _ _ _ => rfl
  | s :: ss => fun x y e => by
    show (1 + 2 * (lsum s x n * lsum s x n)) * pq x n ss = (1 + 2 * (lsum s y n * lsum s y n)) * pq y n ss
    have a : lsum s x n = lsum s y n := resp_lsum s n x y e
    have b : pq x n ss = pq y n ss := resp_pq n ss x y e
    rw [a, b]

/-- **The product over t subsets has degree ≤ 2t.** -/
theorem pq_deg (n : Nat) : ∀ ss : List (Nat → Bool), Deg (2 * ss.length) (fun x => pq x n ss)
  | [] => deg_const 1 0
  | s :: ss => by
    have hL := resp_lsum s n
    have sq : Deg 2 (fun x => lsum s x n * lsum s x n) := deg_mul 2 1 1 _ _ rfl hL hL (lsum_deg s n) (lsum_deg s n)
    have fac : Deg 2 (fun x => 1 + 2 * (lsum s x n * lsum s x n)) := deg_add 2 _ _ (deg_const 1 2) (deg_smul 2 2 _ sq)
    have rf : Resp (fun x => 1 + 2 * (lsum s x n * lsum s x n)) := fun x y e => by
      show 1 + 2 * (lsum s x n * lsum s x n) = 1 + 2 * (lsum s y n * lsum s y n)
      have a : lsum s x n = lsum s y n := hL x y e
      rw [a]
    have := deg_mul (2 * ss.length + 2) 2 (2 * ss.length) _ _ (Nat.add_comm 2 _) rf (resp_pq n ss) fac (pq_deg n ss)
    exact this

/-- **The OR approximator has degree ≤ 2t mod 3.** -/
theorem orA_deg (n : Nat) (ss : List (Nat → Bool)) : Deg (2 * ss.length) (fun x => orA x n ss) :=
  deg_congr _ (fun x => 1 + 2 * pq x n ss) _ (fun x => (md_md (by decide : 0 < 3) _).symm)
    (deg_add _ _ _ (deg_const 1 _) (deg_smul _ 2 _ (pq_deg n ss)))

end LibAccOrDeg

#print axioms LibAccOrDeg.lsum_eq
#print axioms LibAccOrDeg.resp_lsum
#print axioms LibAccOrDeg.lsum_deg
#print axioms LibAccOrDeg.resp_pq
#print axioms LibAccOrDeg.pq_deg
#print axioms LibAccOrDeg.orA_deg

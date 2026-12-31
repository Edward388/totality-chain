/-
  lib/PentRothe.lean — T46 shared library (G1082a): the two halves of the finite pentagonal product by the q-binomial theorem.

  Any commutative ring, x = t³:
    od_split      od t N = Π_{k<N}(1 − t^{3k+2}) · Π_{k<N}(1 − t^{3k+1})
    half2         Π_{k<N}(1 − t^{3k+2}) = Σ_{i≤N} x^{tri i}[N;i]_x (−t²)ⁱ
    half1         Π_{k<N}(1 − t^{3k+1}) = Σ_{j≤N} x^{tri j}[N;j]_x (−t)ʲ
  (LibQBinom.rothe with t := −t², −t.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PentSplit

namespace LibPentRothe
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibQPoch LibMacMahon LibPentSplit

variable {R : Type} (K : CRing R)

theorem od_split (t : R) (N : Nat) :
    od K t N = K.mul (prodF K (fun k => sub K K.one (pw K t (k + k + k + 2))) N) (prodF K (fun k => sub K K.one (pw K t (k + k + k + 1))) N) := by
  unfold od
  rw [prodF_ext K _ (fun k => K.mul (sub K K.one (pw K t (k + k + k + 2))) (sub K K.one (pw K t (k + k + k + 1))))
    (fun k => K.mul_comm _ _) N]
  exact prodF_mul K _ _ N

theorem pw3 (t : R) (k : Nat) : K.mul (pw K (pw K t 3) k) (K.mul t t) = pw K t (k + k + k + 2) := by
  rw [pw_pw, show 3 * k = k + k + k by lib_nat]
  show _ = K.mul (K.mul (pw K t (k + k + k)) t) t; lib_ring

theorem half2 (t : R) (N : Nat) :
    prodF K (fun k => sub K K.one (pw K t (k + k + k + 2))) N
      = sum (toSemi K) (fun i => K.mul (K.mul (pw K (pw K t 3) (tri i)) (gb K (pw K t 3) N i)) (pw K (K.neg (K.mul t t)) i)) (rng (N + 1)) := by
  rw [← rothe, P_eq_prodF]
  refine prodF_ext K _ _ (fun k => ?_) N
  show sub K K.one (pw K t (k + k + k + 2)) = K.add K.one (K.mul (pw K (pw K t 3) k) (K.neg (K.mul t t)))
  rw [← pw3]; unfold sub; lib_ring

theorem half1 (t : R) (N : Nat) :
    prodF K (fun k => sub K K.one (pw K t (k + k + k + 1))) N
      = sum (toSemi K) (fun j => K.mul (K.mul (pw K (pw K t 3) (tri j)) (gb K (pw K t 3) N j)) (pw K (K.neg t) j)) (rng (N + 1)) := by
  rw [← rothe, P_eq_prodF]
  refine prodF_ext K _ _ (fun k => ?_) N
  show sub K K.one (pw K t (k + k + k + 1)) = K.add K.one (K.mul (pw K (pw K t 3) k) (K.neg t))
  rw [pw_pw, show 3 * k = k + k + k by lib_nat]
  show sub K K.one (K.mul (pw K t (k + k + k)) t) = _
  unfold sub; lib_ring

end LibPentRothe

#print axioms LibPentRothe.od_split
#print axioms LibPentRothe.half2
#print axioms LibPentRothe.half1

#print axioms LibPentRothe.pw3

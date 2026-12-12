/-
  lib/ExpMono.lean — T46 shared library: elementary facts on the exponential partial sums (ExpCauchy.es), 1 ≠ 0.
    et_nn                   x ≥ 0 ⇒ x^k / k! ≥ 0
    es_mono                 x ≥ 0 ⇒ es x n ≤ es x (n + j)
    inv_cast_one            (castN 1)⁻¹ = 1
    es_two                  es x 2 = 1 + x
    es_ge                   x ≥ 0, n ≥ 2 ⇒ 1 + x ≤ es x n
    et_zero, es_zero        0^(k+1) / (k+1)! = 0, es 0 (n + 1) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpCauchy

namespace LibExpMono
open DetChain LibRing LibCS LibGron LibCauchy LibExpCauchy

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
theorem et_nn {x : R} (hx : P.nn x) : ∀ k, P.nn (et K P F x k)
  | 0 => LibOF.nn_one K P
  | k + 1 => by
    have hc := cast_succ_pos K P F h10 k
    exact P.nn_mul _ _ (P.nn_mul _ _ (et_nn hx k) hx) (LibOF.nn_inv K P F _ hc.1 hc.2)

include h10 in
theorem es_mono {x : R} (hx : P.nn x) (n : Nat) : ∀ j, le K P (es K P F x n) (es K P F x (n + j))
  | 0 => le_refl K P _
  | j + 1 => by
    refine le_trans K P (es_mono hx n j) ?_
    show P.nn (sub K (K.add (es K P F x (n + j)) (et K P F x (n + j))) (es K P F x (n + j)))
    have q : sub K (K.add (es K P F x (n + j)) (et K P F x (n + j))) (es K P F x (n + j)) = et K P F x (n + j) := by
      unfold sub; lib_ring
    rw [q]; exact et_nn K P F h10 hx (n + j)

include h10 in
theorem inv_cast_one : F.inv (castN K 1) = K.one := by
  have hc := cast_succ_pos K P F h10 0
  have hi := F.mul_inv (castN K 1) hc.2
  have hi' : K.mul (K.add K.one K.zero) (F.inv (castN K 1)) = K.one := hi
  show F.inv (castN K 1) = K.one
  lib_lc K [hi'] [K.one]

include h10 in
theorem es_two (x : R) : es K P F x 2 = K.add K.one x := by
  show K.add (K.add K.zero K.one) (K.mul (K.mul K.one x) (F.inv (castN K 1))) = K.add K.one x
  rw [inv_cast_one K P F h10]; lib_ring

include h10 in
/-- **1 + x ≤ Σ_{k<n} x^k/k!** for x ≥ 0 and n ≥ 2. -/
theorem es_ge {x : R} (hx : P.nn x) {n : Nat} (hn : 2 ≤ n) : le K P (K.add K.one x) (es K P F x n) := by
  obtain ⟨j, hj⟩ := Nat.le.dest hn
  have m := es_mono K P F h10 hx 2 j
  rw [es_two K P F h10, hj] at m
  exact m

theorem et_zero (k : Nat) : et K P F K.zero (k + 1) = K.zero := by
  show K.mul (K.mul (et K P F K.zero k) K.zero) (F.inv (castN K (k + 1))) = K.zero
  lib_ring

theorem es_zero : ∀ n, es K P F K.zero (n + 1) = K.one
  | 0 => by show K.add K.zero K.one = K.one; lib_ring
  | n + 1 => by
    show K.add (es K P F K.zero (n + 1)) (et K P F K.zero (n + 1)) = K.one
    rw [es_zero n, et_zero]; lib_ring

end LibExpMono

#print axioms LibExpMono.et_nn
#print axioms LibExpMono.es_mono
#print axioms LibExpMono.inv_cast_one
#print axioms LibExpMono.es_two
#print axioms LibExpMono.es_ge
#print axioms LibExpMono.et_zero
#print axioms LibExpMono.es_zero

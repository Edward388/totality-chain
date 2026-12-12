/-
  lib/ExpCauchy.lean — T46 shared library: the exponential series in an Archimedean ordered field (K, P, F), 1 ≠ 0.
    et x k                  x^k / k!   (et x 0 = 1, et x (k+1) = et x k · x · (k+1)⁻¹)
    es x n                  Σ_{k<n} x^k / k!
    cast_succ_pos           k + 1 > 0 in K;  cast_mono: castN a ≤ castN (a + j)
    ratio_half              2M ≤ c, c > 0 ⇒ M c⁻¹ ≤ 1/2
    et_tail                 |x| ≤ M, 2M ≤ castN K0, |et x K0| ≤ T ⇒ |et x (K0 + j)| ≤ T (1/2)^j
    cauchy_shift            a shifted sequence is Cauchy ⇒ the sequence is Cauchy
    exp_cauchy              the partial sums Σ_{k<n} x^k / k! are Cauchy; expR x: their Cauchy real
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IVTRoot

namespace LibExpCauchy
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibIVTRoot

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- x^k / k!. -/
def et (x : R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (K.mul (et x k) x) (F.inv (castN K (k + 1)))

/-- Σ_{k<n} x^k / k!. -/
def es (x : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (es x n) (et K P F x n)

include F h10 in
theorem cast_succ_pos (k : Nat) : PosE K P (castN K (k + 1)) := by
  have hn : P.nn (castN K (k + 1)) := LibOF.nn_castN K P (k + 1)
  refine ⟨hn, fun h => h10 (F.antisymm _ (LibOF.nn_one K P) ?_)⟩
  have q : K.neg K.one = castN K k := by
    have t : K.neg K.one = K.add (castN K k) (K.neg (castN K (k + 1))) := by
      show _ = K.add (castN K k) (K.neg (K.add K.one (castN K k))); lib_ring
    rw [t, h]; lib_ring
  rw [q]; exact LibOF.nn_castN K P k

theorem cast_mono (a : Nat) : ∀ j, le K P (castN K a) (castN K (a + j))
  | 0 => le_refl K P _
  | j + 1 => by
    refine le_trans K P (cast_mono a j) ?_
    show P.nn (sub K (K.add K.one (castN K (a + j))) (castN K (a + j)))
    have q : sub K (K.add K.one (castN K (a + j))) (castN K (a + j)) = K.one := by unfold sub; lib_ring
    rw [q]; exact LibOF.nn_one K P

include h10 in
theorem ratio_half {M c : R} (hc : PosE K P c) (h2 : le K P (K.mul (two K) M) c) :
    le K P (K.mul M (F.inv c)) (hv K P F) := by
  have hi := F.mul_inv c hc.2
  have hh := hv_two K P F h10
  show P.nn (sub K (hv K P F) (K.mul M (F.inv c)))
  have q : sub K (hv K P F) (K.mul M (F.inv c)) = K.mul (K.mul (hv K P F) (F.inv c)) (sub K c (K.mul (two K) M)) := by
    unfold sub two at *
    lib_lc K [hi, hh] [K.neg (hv K P F), K.mul M (F.inv c)]
  rw [q]
  exact P.nn_mul _ _ (P.nn_mul _ _ (hv_nn K P F h10) (LibOF.nn_inv K P F _ hc.1 hc.2)) h2

include h10 in
theorem et_tail {x M T : R} (hM : P.nn M) (hx : Close K P M x K.zero) (K0 : Nat) (h2 : le K P (K.mul (two K) M) (castN K K0))
    (hT : P.nn T) (ht : Close K P T (et K P F x K0) K.zero) :
    ∀ j, Close K P (K.mul T (LibGeomCauchy.pw K (hv K P F) j)) (et K P F x (K0 + j)) K.zero
  | 0 => by
    have q : K.mul T (LibGeomCauchy.pw K (hv K P F) 0) = T := by show K.mul T K.one = T; lib_ring
    rw [q]; exact ht
  | j + 1 => by
    have ih := et_tail hM hx K0 h2 hT ht j
    have hc := cast_succ_pos K P F h10 (K0 + j)
    have hic : P.nn (F.inv (castN K (K0 + j + 1))) := LibOF.nn_inv K P F _ hc.1 hc.2
    have ci : Close K P (F.inv (castN K (K0 + j + 1))) (F.inv (castN K (K0 + j + 1))) K.zero := by
      constructor
      · show P.nn (sub K _ (sub K _ K.zero))
        have q : sub K (F.inv (castN K (K0 + j + 1))) (sub K (F.inv (castN K (K0 + j + 1))) K.zero) = K.zero := by
          unfold sub; lib_ring
        rw [q]; exact P.nn_zero
      · show P.nn (sub K _ (sub K K.zero _))
        have q : sub K (F.inv (castN K (K0 + j + 1))) (sub K K.zero (F.inv (castN K (K0 + j + 1))))
            = K.add (F.inv (castN K (K0 + j + 1))) (F.inv (castN K (K0 + j + 1))) := by unfold sub; lib_ring
        rw [q]; exact P.nn_add _ _ hic hic
    have m := close_mul K P F h10 (close_mul K P F h10 ih hx) ci
    show Close K P _ (K.mul (K.mul (et K P F x (K0 + j)) x) (F.inv (castN K (K0 + j + 1)))) K.zero
    apply close_mono K P _ m
    have h2' : le K P (K.mul (two K) M) (castN K (K0 + j + 1)) :=
      le_trans K P h2 (cast_mono K P K0 (j + 1))
    have r := ratio_half K P F h10 hc h2'
    have r2 := le_mul_left K P (P.nn_mul _ _ hT (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) j)) r
    have e1 : K.mul (K.mul T (LibGeomCauchy.pw K (hv K P F) j)) (K.mul M (F.inv (castN K (K0 + j + 1))))
        = K.mul (K.mul (K.mul T (LibGeomCauchy.pw K (hv K P F) j)) M) (F.inv (castN K (K0 + j + 1))) := by lib_ring
    have e2 : K.mul (K.mul T (LibGeomCauchy.pw K (hv K P F) j)) (hv K P F)
        = K.mul T (LibGeomCauchy.pw K (hv K P F) (j + 1)) := by
      show _ = K.mul T (K.mul (LibGeomCauchy.pw K (hv K P F) j) (hv K P F)); lib_ring
    rw [e1, e2] at r2
    exact r2

/-- A sequence whose shift by K0 is Cauchy is Cauchy. -/
theorem cauchy_shift (s : Nat → R) (K0 : Nat) (h : Cauchy K P (fun j => s (K0 + j))) : Cauchy K P s := fun e he => by
  obtain ⟨N, hN⟩ := h e he
  refine ⟨K0 + N, fun m n hm hn => ?_⟩
  obtain ⟨a, ha⟩ := Nat.le.dest hm
  obtain ⟨b, hb⟩ := Nat.le.dest hn
  have c := hN (N + a) (N + b) (Nat.le_add_right N a) (Nat.le_add_right N b)
  have em : K0 + (N + a) = m := by rw [← ha, Nat.add_assoc]
  have en : K0 + (N + b) = n := by rw [← hb, Nat.add_assoc]
  have c' : Close K P e (s (K0 + (N + a))) (s (K0 + (N + b))) := c
  rw [em, en] at c'
  exact c'

include h10 in
/-- **The exponential series converges**: its partial sums are Cauchy. -/
theorem exp_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) (x : R) : Cauchy K P (es K P F x) := by
  obtain ⟨M, hM, hx⟩ := abs_bound K P F x
  obtain ⟨K0, hK0⟩ := arch (K.mul (two K) M)
  obtain ⟨T, hT, ht⟩ := abs_bound K P F (et K P F x K0)
  have tail := et_tail K P F h10 hM hx K0 hK0 hT ht
  apply cauchy_shift K P (es K P F x) K0
  refine LibGeomCauchy.geom_cauchy K P F arch (fun j => es K P F x (K0 + j)) T (hv K P F) hT (hv_nn K P F h10)
    (hv_two K P F h10) (fun i => ?_)
  apply close_of_sub K P
  show Close K P _ (sub K (K.add (es K P F x (K0 + i)) (et K P F x (K0 + i))) (es K P F x (K0 + i))) K.zero
  have q : sub K (K.add (es K P F x (K0 + i)) (et K P F x (K0 + i))) (es K P F x (K0 + i)) = et K P F x (K0 + i) := by
    unfold sub; lib_ring
  rw [q]; exact tail i

/-- exp x as a Cauchy real. -/
def expR (arch : ∀ x, ∃ n, le K P x (castN K n)) (x : R) : CR K P := ⟨es K P F x, exp_cauchy K P F h10 arch x⟩

end LibExpCauchy

#print axioms LibExpCauchy.cast_succ_pos
#print axioms LibExpCauchy.cast_mono
#print axioms LibExpCauchy.ratio_half
#print axioms LibExpCauchy.et_tail
#print axioms LibExpCauchy.cauchy_shift
#print axioms LibExpCauchy.exp_cauchy

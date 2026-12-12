/-
  lib/ExpUnif.lean — T46 shared library: the exponential series converges uniformly on |x| ≤ M
  (Archimedean ordered field, 1 ≠ 0).
    geom_cauchy_unif        a family s_x with |s_x(i+1) − s_x(i)| ≤ D h^i (2h = 1, D independent of x) is
                            uniformly Cauchy: one N for every x
    et_abs                  |x| ≤ M ⇒ |x^k/k!| ≤ M^k/k!
    exp_unif_cauchy         |x| ≤ M ⇒ Σ_{k<n} x^k/k! is Cauchy with an N independent of x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpMono

namespace LibExpUnif
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibExpCauchy LibExpMono

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F in
/-- **Uniform geometric Cauchy criterion.** -/
theorem geom_cauchy_unif {α : Type} (arch : ∀ x, ∃ n, le K P x (castN K n)) (Q : α → Prop) (s : α → Nat → R) (D h : R)
    (hD : P.nn D) (hh : P.nn h) (hh2 : K.mul h (two K) = K.one)
    (hs : ∀ x, Q x → ∀ i, Close K P (K.mul D (LibGeomCauchy.pw K h i)) (s x (i + 1)) (s x i)) :
    ∀ e, PosE K P e → ∃ N, ∀ x, Q x → ∀ a b, N ≤ a → N ≤ b → Close K P e (s x a) (s x b) := by
  intro e he
  obtain ⟨N, hN⟩ := arch (K.mul (K.mul (two K) (two K)) (K.mul D (F.inv e)))
  have hX := le_trans K P hN (LibGeomCauchy.cast_le_pw2 K P N)
  have c0 : P.nn (K.mul (LibGeomCauchy.pw K h N) e) := P.nn_mul _ _ (LibGeomCauchy.pw_nn K P hh N) he.1
  have m := le_mul_left K P c0 hX
  have hi := F.mul_inv e he.2
  have p2 := LibGeomCauchy.pw_two K hh2 N
  have e1 : K.mul (K.mul (LibGeomCauchy.pw K h N) e) (K.mul (K.mul (two K) (two K)) (K.mul D (F.inv e)))
      = K.add (K.mul (two K) (K.mul D (LibGeomCauchy.pw K h N))) (K.mul (two K) (K.mul D (LibGeomCauchy.pw K h N))) := by
    unfold two
    lib_lc K [hi] [K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul D (LibGeomCauchy.pw K h N))]
  have e2 : K.mul (K.mul (LibGeomCauchy.pw K h N) e) (LibGeomCauchy.pw K (two K) N) = e := by
    lib_lc K [p2] [e]
  rw [e1, e2] at m
  refine ⟨N, fun x hx a b ha hb => ?_⟩
  obtain ⟨i, hi'⟩ := Nat.le.dest ha
  obtain ⟨j, hj'⟩ := Nat.le.dest hb
  have ca := LibGeomCauchy.close_tel K P (s x) D h (hs x hx) hD hh N i
  have cb := LibGeomCauchy.close_tel K P (s x) D h (hs x hx) hD hh N j
  rw [hi'] at ca
  rw [hj'] at cb
  have c := close_tri K P ca (close_symm K P cb)
  exact close_mono K P (le_trans K P (le_add2 K P (LibGeomCauchy.tl_le K P D h hD hh hh2 N i) (LibGeomCauchy.tl_le K P D h hD hh hh2 N j)) m) c

include h10 in
/-- |x| ≤ M ⇒ |x^k/k!| ≤ M^k/k!. -/
theorem et_abs {x M : R} (hM : P.nn M) (hx : Close K P M x K.zero) : ∀ k, Close K P (et K P F M k) (et K P F x k) K.zero
  | 0 => close_refl K P (LibOF.nn_one K P) K.one |> fun c => by
      show Close K P K.one K.one K.zero
      constructor
      · show P.nn (sub K K.one (sub K K.one K.zero))
        have q : sub K K.one (sub K K.one K.zero) = K.zero := by unfold sub; lib_ring
        rw [q]; exact P.nn_zero
      · show P.nn (sub K K.one (sub K K.zero K.one))
        have q : sub K K.one (sub K K.zero K.one) = K.add K.one K.one := by unfold sub; lib_ring
        rw [q]; exact P.nn_add _ _ (LibOF.nn_one K P) (LibOF.nn_one K P)
  | k + 1 => by
    have ih := et_abs hM hx k
    have hc := cast_succ_pos K P F h10 k
    have hic : P.nn (F.inv (castN K (k + 1))) := LibOF.nn_inv K P F _ hc.1 hc.2
    have ci : Close K P (F.inv (castN K (k + 1))) (F.inv (castN K (k + 1))) K.zero := by
      constructor
      · show P.nn (sub K _ (sub K _ K.zero))
        have q : sub K (F.inv (castN K (k + 1))) (sub K (F.inv (castN K (k + 1))) K.zero) = K.zero := by
          unfold sub; lib_ring
        rw [q]; exact P.nn_zero
      · show P.nn (sub K _ (sub K K.zero _))
        have q : sub K (F.inv (castN K (k + 1))) (sub K K.zero (F.inv (castN K (k + 1))))
            = K.add (F.inv (castN K (k + 1))) (F.inv (castN K (k + 1))) := by unfold sub; lib_ring
        rw [q]; exact P.nn_add _ _ hic hic
    exact close_mul K P F h10 (close_mul K P F h10 ih hx) ci

include h10 in
/-- **Uniform convergence of the exponential series on |x| ≤ M.** -/
theorem exp_unif_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) {M : R} (hM : P.nn M) :
    ∀ e, PosE K P e → ∃ N, ∀ x, Close K P M x K.zero → ∀ a b, N ≤ a → N ≤ b → Close K P e (es K P F x a) (es K P F x b) := by
  intro e he
  obtain ⟨K0, hK0⟩ := arch (K.mul (two K) M)
  have hT : P.nn (et K P F M K0) := et_nn K P F h10 hM K0
  have hs : ∀ x, Close K P M x K.zero → ∀ i, Close K P (K.mul (et K P F M K0) (LibGeomCauchy.pw K (hv K P F) i))
      (es K P F x (K0 + (i + 1))) (es K P F x (K0 + i)) := fun x hx i => by
    have tail := et_tail K P F h10 hM hx K0 hK0 hT (et_abs K P F h10 hM hx K0) i
    apply close_of_sub K P
    show Close K P _ (sub K (K.add (es K P F x (K0 + i)) (et K P F x (K0 + i))) (es K P F x (K0 + i))) K.zero
    have q : sub K (K.add (es K P F x (K0 + i)) (et K P F x (K0 + i))) (es K P F x (K0 + i)) = et K P F x (K0 + i) := by
      unfold sub; lib_ring
    rw [q]; exact tail
  obtain ⟨N, hN⟩ := geom_cauchy_unif K P F arch (fun x => Close K P M x K.zero) (fun x j => es K P F x (K0 + j))
    (et K P F M K0) (hv K P F) hT (hv_nn K P F h10) (hv_two K P F h10) hs e he
  refine ⟨K0 + N, fun x hx a b ha hb => ?_⟩
  obtain ⟨i, hi⟩ := Nat.le.dest ha
  obtain ⟨j, hj⟩ := Nat.le.dest hb
  have c : Close K P e (es K P F x (K0 + (N + i))) (es K P F x (K0 + (N + j))) :=
    hN x hx (N + i) (N + j) (Nat.le_add_right N i) (Nat.le_add_right N j)
  have ea : K0 + (N + i) = a := by rw [← hi, Nat.add_assoc]
  have eb : K0 + (N + j) = b := by rw [← hj, Nat.add_assoc]
  rw [ea, eb] at c
  exact c

end LibExpUnif

#print axioms LibExpUnif.geom_cauchy_unif
#print axioms LibExpUnif.et_abs
#print axioms LibExpUnif.exp_unif_cauchy

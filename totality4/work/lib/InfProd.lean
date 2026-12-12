/-
  lib/InfProd.lean — T46 shared library: infinite products Π (1 + a_k) in an Archimedean ordered field (K, P, F), 1 ≠ 0,
  with geometric control |a_k| ≤ c (1/2)^k, 2c < 1 (no exponential or logarithm needed).
    pr a n                   Π_{k<n} (1 + a_k)
    pr_shift                 Π_{k<n+1} (1 + a_k) = (1 + a_0) Π_{k<n} (1 + a_(k+1))
    pr_nn                    a_k ≥ 0 ⇒ Π ≥ 0
    pr_bound                 0 ≤ x_k ≤ c (1/2)^k, 2c ≤ 1 ⇒ Π_{k<n} (1 + x_k) · (1 − 2c) ≤ 1
    pr_abs                   |a_k| ≤ c (1/2)^k ⇒ |Π (1 + a_k)| ≤ Π (1 + c (1/2)^k)
    pr_step                  |Π_{k<n+1} − Π_{k<n}| ≤ (1 − 2c)⁻¹ c (1/2)^n
    inf_prod_cauchy          the partial products are Cauchy; infProd: their Cauchy real
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CRealGeom
import lib.IVTRoot

namespace LibInfProd
open DetChain LibRing LibCS LibGron LibCauchy LibCReal LibIVTRoot

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

/-- Π_{k<n} (1 + a_k). -/
def pr (a : Nat → R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pr a n) (K.add K.one (a n))

theorem pr_shift (a : Nat → R) : ∀ n, pr K a (n + 1) = K.mul (K.add K.one (a 0)) (pr K (fun k => a (k + 1)) n)
  | 0 => by show K.mul K.one (K.add K.one (a 0)) = K.mul (K.add K.one (a 0)) K.one; lib_ring
  | n + 1 => by
    have ih := pr_shift a n
    show K.mul (pr K a (n + 1)) (K.add K.one (a (n + 1)))
      = K.mul (K.add K.one (a 0)) (K.mul (pr K (fun k => a (k + 1)) n) (K.add K.one (a (n + 1))))
    rw [ih]; lib_ring

theorem pr_nn (x : Nat → R) (hx : ∀ k, P.nn (x k)) : ∀ n, P.nn (pr K x n)
  | 0 => LibOF.nn_one K P
  | n + 1 => P.nn_mul _ _ (pr_nn x hx n) (P.nn_add _ _ (LibOF.nn_one K P) (hx n))

include h10 in
/-- **Product bound**: 0 ≤ x_k ≤ c (1/2)^k, 2c ≤ 1 ⇒ Π_{k<n} (1 + x_k) (1 − 2c) ≤ 1. -/
theorem pr_bound : ∀ n (c : R) (x : Nat → R), P.nn c → P.nn (sub K K.one (K.mul (two K) c)) → (∀ k, P.nn (x k)) →
    (∀ k, le K P (x k) (K.mul c (LibGeomCauchy.pw K (hv K P F) k))) →
    le K P (K.mul (pr K x n) (sub K K.one (K.mul (two K) c))) K.one
  | 0, c, x, hc, h2, hx, hb => by
    show P.nn (sub K K.one (K.mul K.one (sub K K.one (K.mul (two K) c))))
    have e : sub K K.one (K.mul K.one (sub K K.one (K.mul (two K) c))) = K.mul (two K) c := by unfold sub; lib_ring
    rw [e]; exact P.nn_mul _ _ (LibGeomCauchy.nn_two K P) hc
  | n + 1, c, x, hc, h2, hx, hb => by
    have hh := hv_nn K P F h10
    have hh2 := hv_two K P F h10
    let c' := K.mul c (hv K P F)
    have hc' : P.nn c' := P.nn_mul _ _ hc hh
    have h2' : P.nn (sub K K.one (K.mul (two K) c')) := by
      have e : sub K K.one (K.mul (two K) c') = K.add (sub K K.one (K.mul (two K) c)) c := by
        show sub K K.one (K.mul (two K) (K.mul c (hv K P F))) = _
        unfold sub two at *; lib_lc K [hh2] [K.neg c]
      rw [e]; exact P.nn_add _ _ h2 hc
    have hb' : ∀ k, le K P (x (k + 1)) (K.mul c' (LibGeomCauchy.pw K (hv K P F) k)) := fun k => by
      have t := hb (k + 1)
      have e : K.mul c (LibGeomCauchy.pw K (hv K P F) (k + 1)) = K.mul c' (LibGeomCauchy.pw K (hv K P F) k) := by
        show K.mul c (K.mul (LibGeomCauchy.pw K (hv K P F) k) (hv K P F)) = K.mul (K.mul c (hv K P F)) _
        lib_ring
      rw [e] at t; exact t
    have ih := pr_bound n c' (fun k => x (k + 1)) hc' h2' (fun k => hx (k + 1)) hb'
    have hF := pr_nn K P (fun k => x (k + 1)) (fun k => hx (k + 1)) n
    have hx0 : P.nn (sub K c (x 0)) := by
      have t := hb 0
      have e : K.mul c (LibGeomCauchy.pw K (hv K P F) 0) = c := by show K.mul c K.one = c; lib_ring
      rw [e] at t; exact t
    rw [pr_shift]
    show P.nn (sub K K.one (K.mul (K.mul (K.add K.one (x 0)) (pr K (fun k => x (k + 1)) n)) (sub K K.one (K.mul (two K) c))))
    have e : sub K K.one (K.mul (K.mul (K.add K.one (x 0)) (pr K (fun k => x (k + 1)) n)) (sub K K.one (K.mul (two K) c)))
        = K.add (K.add (sub K K.one (K.mul (pr K (fun k => x (k + 1)) n) (sub K K.one (K.mul (two K) c'))))
            (K.mul (K.mul (sub K c (x 0)) (sub K K.one (K.mul (two K) c))) (pr K (fun k => x (k + 1)) n)))
            (K.mul (K.mul (K.mul (two K) c) c) (pr K (fun k => x (k + 1)) n)) := by
      show _ = K.add (K.add (sub K K.one (K.mul (pr K (fun k => x (k + 1)) n) (sub K K.one (K.mul (two K) (K.mul c (hv K P F))))))
            _) _
      unfold sub two at *
      lib_lc K [hh2] [K.neg (K.mul (pr K (fun k => x (k + 1)) n) c)]
    rw [e]
    exact P.nn_add _ _ (P.nn_add _ _ ih (P.nn_mul _ _ (P.nn_mul _ _ hx0 h2) hF))
      (P.nn_mul _ _ (P.nn_mul _ _ (P.nn_mul _ _ (LibGeomCauchy.nn_two K P) hc) hc) hF)

include F h10 in
/-- |a_k| ≤ c (1/2)^k ⇒ |Π (1 + a_k)| ≤ Π (1 + c (1/2)^k). -/
theorem pr_abs (c : R) (a : Nat → R) (ha : ∀ k, Close K P (K.mul c (LibGeomCauchy.pw K (hv K P F) k)) (a k) K.zero) :
    ∀ n, Close K P (pr K (fun k => K.mul c (LibGeomCauchy.pw K (hv K P F) k)) n) (pr K a n) K.zero
  | 0 => LibCRealGeom.close_one K P
  | n + 1 => by
    have c1 := close_add K P (LibCRealGeom.close_one K P) (ha n)
    have z : K.add K.zero K.zero = K.zero := by lib_ring
    rw [z] at c1
    exact close_mul K P F h10 (pr_abs c a ha n) c1

include h10 in
/-- |Π_{k<n+1} − Π_{k<n}| ≤ (1 − 2c)⁻¹ c (1/2)^n. -/
theorem pr_step (c : R) (hc : P.nn c) (h2 : PosE K P (sub K K.one (K.mul (two K) c))) (a : Nat → R)
    (ha : ∀ k, Close K P (K.mul c (LibGeomCauchy.pw K (hv K P F) k)) (a k) K.zero) (n : Nat) :
    Close K P (K.mul (K.mul (F.inv (sub K K.one (K.mul (two K) c))) c) (LibGeomCauchy.pw K (hv K P F) n))
      (pr K a (n + 1)) (pr K a n) := by
  let x := fun k => K.mul c (LibGeomCauchy.pw K (hv K P F) k)
  have hx : ∀ k, P.nn (x k) := fun k => P.nn_mul _ _ hc (LibGeomCauchy.pw_nn K P (hv_nn K P F h10) k)
  have hb : ∀ k, le K P (x k) (K.mul c (LibGeomCauchy.pw K (hv K P F) k)) := fun k => le_refl K P _
  have bnd := pr_bound K P F h10 n c x hc h2.1 hx hb
  let B := F.inv (sub K K.one (K.mul (two K) c))
  have hB : P.nn B := LibOF.nn_inv K P F _ h2.1 h2.2
  have hi := F.mul_inv _ h2.2
  have fB : le K P (pr K x n) B := by
    have m := le_mul_left K P hB bnd
    have e1 : K.mul B (K.mul (pr K x n) (sub K K.one (K.mul (two K) c))) = pr K x n := by
      show K.mul (F.inv (sub K K.one (K.mul (two K) c))) (K.mul (pr K x n) (sub K K.one (K.mul (two K) c))) = _
      lib_lc K [hi] [pr K x n]
    have e2 : K.mul B K.one = B := by lib_ring
    rw [e1, e2] at m; exact m
  have cm := close_mul K P F h10 (pr_abs K P F h10 c a ha n) (ha n)
  apply close_of_sub K P
  have e : sub K (pr K a (n + 1)) (pr K a n) = K.mul (pr K a n) (a n) := by
    show sub K (K.mul (pr K a n) (K.add K.one (a n))) (pr K a n) = _
    unfold sub; lib_ring
  rw [e]
  apply close_mono K P _ cm
  have m := le_mul_left K P (hx n) fB
  have e3 : ∀ u v : R, K.mul u v = K.mul v u := fun u v => by lib_ring
  rw [e3 (x n), e3 (x n)] at m
  have e4 : K.mul B (x n) = K.mul (K.mul B c) (LibGeomCauchy.pw K (hv K P F) n) := by
    show K.mul B (K.mul c _) = _; lib_ring
  rw [e4] at m; exact m

include h10 in
/-- **Infinite products converge**: |a_k| ≤ c (1/2)^k with 2c < 1 ⇒ the partial products Π_{k<n} (1 + a_k) are Cauchy. -/
theorem inf_prod_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) (c : R) (hc : P.nn c)
    (h2 : PosE K P (sub K K.one (K.mul (two K) c))) (a : Nat → R)
    (ha : ∀ k, Close K P (K.mul c (LibGeomCauchy.pw K (hv K P F) k)) (a k) K.zero) : Cauchy K P (pr K a) :=
  LibGeomCauchy.geom_cauchy K P F arch (pr K a) (K.mul (F.inv (sub K K.one (K.mul (two K) c))) c) (hv K P F)
    (P.nn_mul _ _ (LibOF.nn_inv K P F _ h2.1 h2.2) hc) (hv_nn K P F h10) (hv_two K P F h10)
    (pr_step K P F h10 c hc h2 a ha)

/-- The value of the infinite product as a Cauchy real. -/
def infProd (arch : ∀ x, ∃ n, le K P x (castN K n)) (c : R) (hc : P.nn c)
    (h2 : PosE K P (sub K K.one (K.mul (two K) c))) (a : Nat → R)
    (ha : ∀ k, Close K P (K.mul c (LibGeomCauchy.pw K (hv K P F) k)) (a k) K.zero) : CR K P :=
  ⟨pr K a, inf_prod_cauchy K P F h10 arch c hc h2 a ha⟩

end LibInfProd

#print axioms LibInfProd.pr_shift
#print axioms LibInfProd.pr_nn
#print axioms LibInfProd.pr_bound
#print axioms LibInfProd.pr_abs
#print axioms LibInfProd.pr_step
#print axioms LibInfProd.inf_prod_cauchy

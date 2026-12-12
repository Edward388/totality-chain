/-
  ns/Dyadic.lean — T37 cycle 1133 (goal G736): summing a dyadic sequence of step-size errors without square roots,
  over an ordered ring. For a quadratic form Q(u) = Σ_r μ_r|u_r|² (μ_r ≥ 0):
    geom_le    r, c ≥ 0, c(1 − r) = 1  ⇒  Σ_{j<J} r^j ≤ c
    tele_vs    Σ_{j<J} (x_{j+1} − x_j) = x_J − x_0   (per mode)
    dyadic     Q(x_{j+1} − x_j) ≤ C·k₀hʲ for all j, pq = 1, c_p(1 − p) = 1, c_r(1 − qh) = 1  ⇒
               Q(x_J − x_0) ≤ c_p·(C·k₀·c_r)   for every J.
  With h = 1/2, p = 3/4, q = 4/3 (qh = 2/3): Q(x_J − x_0) ≤ 12·C·k₀, so the step-halving sequence of StepCauchy is
  Cauchy in Qe with a modulus independent of the truncation (WCS.wcs_form).

  Lean 4 core plus ns/WCS, ns/EnstGronwall (pwr), ns/ForceBilin (v3_ext), ns/ForceDiff (dF).
-/
import ns.WCS
import ns.EnstGronwall
import ns.ForceDiff
import ns.TruncRate

namespace Dyadic
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin ForceBound EnstDiff TimeLipN WCS EnstGronwall ForceBilin ForceDiff

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem sumN_le (f g : Nat → R) (h : ∀ n, Le K O.toCone (f n) (g n)) : ∀ M, Le K O.toCone (sumN K f M) (sumN K g M)
  | 0 => le_refl' K O.toCone _
  | M + 1 => le_add' K O.toCone _ _ _ _ (sumN_le f g h M) (h M)

theorem pwr_nn (x : R) (hx : O.nn x) : ∀ n, O.nn (pwr K x n)
  | 0 => RatModel.nn_one' K O.toCone
  | n + 1 => O.nn_mul _ _ hx (pwr_nn x hx n)

theorem pwr_mul (p q : R) : ∀ n, K.mul (pwr K p n) (pwr K q n) = pwr K (K.mul p q) n
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | n + 1 => by
    show K.mul (K.mul p (pwr K p n)) (K.mul q (pwr K q n)) = K.mul (K.mul p q) (pwr K (K.mul p q) n)
    rw [← pwr_mul p q n]; lib_ring

theorem geom_id (r : R) : ∀ J, K.add (K.mul (K.add K.one (K.neg r)) (sumN K (pwr K r) J)) (pwr K r J) = K.one
  | 0 => by show K.add (K.mul (K.add K.one (K.neg r)) K.zero) K.one = K.one; lib_ring
  | J + 1 => by
    have ih := geom_id r J
    show K.add (K.mul (K.add K.one (K.neg r)) (K.add (sumN K (pwr K r) J) (pwr K r J))) (K.mul r (pwr K r J)) = K.one
    generalize sumN K (pwr K r) J = S at ih ⊢
    generalize pwr K r J = P at ih ⊢
    exact Eq.trans (by lib_ring) ih

theorem geom_le (r c : R) (hr : O.nn r) (hc : O.nn c) (h : K.mul c (K.add K.one (K.neg r)) = K.one) (J : Nat) :
    Le K O.toCone (sumN K (pwr K r) J) c := by
  have g := geom_id K r J
  refine ⟨K.mul c (pwr K r J), O.nn_mul _ _ hc (pwr_nn K O r hr J), ?_⟩
  calc K.add (sumN K (pwr K r) J) (K.mul c (pwr K r J))
      = K.add (K.mul (K.mul c (K.add K.one (K.neg r))) (sumN K (pwr K r) J)) (K.mul c (pwr K r J)) := by rw [h]; lib_ring
    _ = K.mul c (K.add (K.mul (K.add K.one (K.neg r)) (sumN K (pwr K r) J)) (pwr K r J)) := by lib_ring
    _ = c := by rw [g]; lib_ring

theorem tele_vs (x : Nat → I → V3 R) (J : Nat) (r : I) :
    vs K (fun j => dF K (x (j + 1)) (x j)) J r = sub3 K (x J r) (x 0 r) := by
  apply v3_ext
  · exact tele_fwd K (fun j => (x j r).x) J
  · exact tele_fwd K (fun j => (x j r).y) J
  · exact tele_fwd K (fun j => (x j r).z) J

theorem pwr_one : ∀ n, pwr K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul K.one (pwr K K.one n) = K.one; rw [pwr_one n]; lib_ring

theorem dyadic (l : List I) (μ : I → R) (hμ : ∀ r, O.nn (μ r)) (x : Nat → I → V3 R) (C k0 h p q cp cr : R)
    (hC : O.nn C) (hk0 : O.nn k0) (hh : O.nn h) (hp : O.nn p) (hq : O.nn q) (hcp : O.nn cp) (hcr : O.nn cr)
    (hpq : K.mul p q = K.one) (hgp : K.mul cp (K.add K.one (K.neg p)) = K.one)
    (hgr : K.mul cr (K.add K.one (K.neg (K.mul q h))) = K.one)
    (hd : ∀ j, Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (dF K (x (j + 1)) (x j) r) (dF K (x (j + 1)) (x j) r))) l)
      (K.mul C (K.mul k0 (pwr K h j)))) (J : Nat) :
    Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (sub3 K (x J r) (x 0 r)) (sub3 K (x J r) (x 0 r)))) l)
      (K.mul cp (K.mul C (K.mul k0 cr))) := by
  have w := wcs_form K O.toCone l μ hμ (pwr K p) (pwr K q) (pwr_nn K O p hp)
    (fun i => by rw [pwr_mul, hpq]; exact pwr_one K i) (fun j => dF K (x (j + 1)) (x j)) J
  have e : lsum K (fun r => K.mul (μ r) (dot3 K (vs K (fun j => dF K (x (j + 1)) (x j)) J r) (vs K (fun j => dF K (x (j + 1)) (x j)) J r))) l
      = lsum K (fun r => K.mul (μ r) (dot3 K (sub3 K (x J r) (x 0 r)) (sub3 K (x J r) (x 0 r)))) l :=
    lsum_ext K _ _ (fun r => by rw [tele_vs K x J r]) l
  rw [e] at w
  have s1 := sumN_le K O _ (fun j => K.mul (pwr K q j) (K.mul C (K.mul k0 (pwr K h j))))
    (fun j => le_mul_nn K O.toCone _ _ _ (pwr_nn K O q hq j) (hd j)) J
  have e2 : sumN K (fun j => K.mul (pwr K q j) (K.mul C (K.mul k0 (pwr K h j)))) J
      = K.mul (K.mul C k0) (sumN K (pwr K (K.mul q h)) J) := by
    rw [sumN_mul_l]
    apply AbelCount.sumN_congr; intro j
    rw [← pwr_mul]
    generalize pwr K q j = a; generalize pwr K h j = b
    lib_ring
  rw [e2] at s1
  have s2 := le_mul_nn K O.toCone (K.mul C k0) _ _ (O.nn_mul _ _ hC hk0)
    (geom_le K O (K.mul q h) cr (O.nn_mul _ _ hq hh) hcr hgr J)
  have s3 := geom_le K O p cp hp hcp hgp J
  have nW : O.nn (sumN K (fun j => K.mul (pwr K q j) (lsum K (fun r => K.mul (μ r) (dot3 K (dF K (x (j + 1)) (x j) r) (dF K (x (j + 1)) (x j) r))) l)) J) :=
    WCS.sumN_nn K O.toCone _ (fun j => O.nn_mul _ _ (pwr_nn K O q hq j) (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hμ r) (dot3_nn K O.toCone _)) l)) J
  have m := TruncRate.mm K O _ _ _ _ (WCS.sumN_nn K O.toCone _ (pwr_nn K O p hp) J) (O.nn_mul _ _ (O.nn_mul _ _ hC hk0) hcr) s3
    (le_trans' K O.toCone _ _ _ s1 s2)
  refine le_trans' K O.toCone _ _ _ w (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩)
  lib_ring

end Gen

end Dyadic

#print axioms Dyadic.sumN_le
#print axioms Dyadic.pwr_nn
#print axioms Dyadic.pwr_mul
#print axioms Dyadic.geom_id
#print axioms Dyadic.geom_le
#print axioms Dyadic.tele_vs
#print axioms Dyadic.pwr_one
#print axioms Dyadic.dyadic

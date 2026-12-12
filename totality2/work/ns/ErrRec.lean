/-
  ns/ErrRec.lean — T37 cycle 1117 (goal G717, piece c3): the abstract error recursion for the step-size comparison,
  over an ordered ring:
    one_le_pwr   1 ≤ g  ⇒  1 ≤ gⁿ
    rec_src      x_{n+1} ≤ g·x_n + s,  1 ≤ g,  s ≥ 0  ⇒  x_n ≤ gⁿ·(x_0 + n·s)
    rec_split    k·x_{n+1} ≤ k(1+k)·L_n + (1+k)·Δ_n,  L_n ≤ G·x_n,  Δ_n ≤ k·k·(k·C)  (k ≥ 0, G ≥ 0)
                 ⇒  k·x_{n+1} ≤ k·((1+k)G·x_n + (1+k)·k·k·C)
    err_bound    combined, with x₀ = 0 and g = (1+k)G ≥ 1:  x_n ≤ gⁿ·(n·(1+k)k²C)
  With x_n the Qd-error between the 2k-scheme and the k-scheme at time 2nk, L_n the two-step Lipschitz image
  (EnstLipschitz, T = 2), Δ_n the O(k³) defect (DefectOrder), and x_0 = 0: x_n ≤ gⁿ·n·(1+k)k²C = O(k) for nk ≤ T.

  Lean 4 core plus ns/EnstGronwall (pwr), ns/TruncRate (mm), lib/RingTac.
-/
import ns.EnstGronwall
import ns.TruncRate
import ns.EnstGlobal

namespace ErrRec
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem one_le_pwr (g : R) (hg : Le K O.toCone K.one g) : ∀ n, Le K O.toCone K.one (pwr K g n)
  | 0 => le_refl' K O.toCone _
  | n + 1 => by
    have ih := one_le_pwr g hg n
    have m := TruncRate.mm K O _ _ _ _ (RatModel.nn_one' K O.toCone) (TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) ih) hg ih
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ m
    lib_ring

theorem rec_src (g s : R) (x : Nat → R) (hg : Le K O.toCone K.one g) (hs : O.nn s)
    (step : ∀ n, Le K O.toCone (x (n + 1)) (K.add (K.mul g (x n)) s)) :
    ∀ n, Le K O.toCone (x n) (K.mul (pwr K g n) (K.add (x 0) (K.mul (castN K n) s)))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (x 0) K.zero = K.mul K.one (K.add (x 0) (K.mul K.zero s)); lib_ring⟩
  | n + 1 => by
    have ih := rec_src g s x hg hs step n
    have hgn : O.nn g := TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) hg
    have a := le_mul_nn K O.toCone g _ _ hgn ih
    have p1 := one_le_pwr K O g hg (n + 1)
    have b := ForceSob.le_mul_right' K O.toCone p1 hs
    have c := le_add' K O.toCone _ _ _ _ a b
    have c' := le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, (by lib_ring :
      K.add (K.add (K.mul g (x n)) s) K.zero = K.add (K.mul g (x n)) (K.mul K.one s))⟩ c
    refine le_trans' K O.toCone _ _ _ (step n) (le_trans' K O.toCone _ _ _ c' ⟨K.zero, O.nn_zero, ?_⟩)
    show K.add (K.add (K.mul g (K.mul (pwr K g n) (K.add (x 0) (K.mul (castN K n) s)))) (K.mul (K.mul g (pwr K g n)) s)) K.zero
      = K.mul (K.mul g (pwr K g n)) (K.add (x 0) (K.mul (K.add K.one (castN K n)) s))
    generalize pwr K g n = P
    generalize castN K n = c
    lib_ring

theorem rec_split (k G C x x' L Δ : R) (hk : O.nn k)
    (hsp : Le K O.toCone (K.mul k x') (K.add (K.mul (K.mul k (K.add K.one k)) L) (K.mul (K.add K.one k) Δ)))
    (hL : Le K O.toCone L (K.mul G x)) (hΔ : Le K O.toCone Δ (K.mul (K.mul k k) (K.mul k C))) :
    Le K O.toCone (K.mul k x')
      (K.mul k (K.add (K.mul (K.mul (K.add K.one k) G) x) (K.mul (K.add K.one k) (K.mul (K.mul k k) C)))) := by
  have n1k : O.nn (K.add K.one k) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) hk
  have a := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ hk n1k) hL) (le_mul_nn K O.toCone _ _ _ n1k hΔ)
  refine le_trans' K O.toCone _ _ _ hsp (le_trans' K O.toCone _ _ _ a ⟨K.zero, O.nn_zero, ?_⟩)
  lib_ring

/-- the step-size error bound: from the split recursion with x₀ = 0, x_n ≤ gⁿ·(n·((1+k)k²C)), g = (1+k)G ≥ 1 -/
theorem err_bound (k G C : R) (x L Δ : Nat → R) (hk : O.nn k) (hk0 : k ≠ K.zero) (hC : O.nn C)
    (hg : Le K O.toCone K.one (K.mul (K.add K.one k) G)) (hx0 : x 0 = K.zero)
    (hsp : ∀ n, Le K O.toCone (K.mul k (x (n + 1))) (K.add (K.mul (K.mul k (K.add K.one k)) (L n)) (K.mul (K.add K.one k) (Δ n))))
    (hL : ∀ n, Le K O.toCone (L n) (K.mul G (x n))) (hΔ : ∀ n, Le K O.toCone (Δ n) (K.mul (K.mul k k) (K.mul k C))) (n : Nat) :
    Le K O.toCone (x n) (K.mul (pwr K (K.mul (K.add K.one k) G) n)
      (K.mul (castN K n) (K.mul (K.add K.one k) (K.mul (K.mul k k) C)))) := by
  have n1k : O.nn (K.add K.one k) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) hk
  have step : ∀ n, Le K O.toCone (x (n + 1)) (K.add (K.mul (K.mul (K.add K.one k) G) (x n)) (K.mul (K.add K.one k) (K.mul (K.mul k k) C))) := by
    intro n
    have r := rec_split K O k G C (x n) (x (n + 1)) (L n) (Δ n) hk (hsp n) (hL n) (hΔ n)
    refine EnstGlobal.le_of_mul_le K O k _ _ hk hk0 (le_trans' K O.toCone _ _ _ r ⟨K.zero, O.nn_zero, ?_⟩)
    lib_ring
  have b := rec_src K O _ _ x hg (O.nn_mul _ _ n1k (O.nn_mul _ _ (O.nn_sq k) hC)) step n
  rw [hx0] at b
  refine le_trans' K O.toCone _ _ _ b ⟨K.zero, O.nn_zero, ?_⟩
  lib_ring

end Gen

end ErrRec

#print axioms ErrRec.one_le_pwr
#print axioms ErrRec.rec_src
#print axioms ErrRec.rec_split
#print axioms ErrRec.err_bound

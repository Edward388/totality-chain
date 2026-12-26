/-
  ym/GaussCost — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 19): the overlap cost of ym/JenLoss for the Gaussian
  chain, exactly, and the sum of the mean costs over the modes of a box.
  The chain with fixed ends y, z over n = k + 1 steps has after elimination the form F(y,z) = 2 rest(y,z) + m (y² + z²) (twice the form of
  ym/ChainPiv, the mass of the ends shared equally), and the kernel is exp(−F/4).
    overlap   **2 F(y,z) − F(y,y) − F(z,z) = 4 v (y − z)²**: the cost is a multiple of (y − z)², v = 1/U(n)
    diag      F(z,z) = 2 dt(n) v z²: the weight of the diagonal has the variance 1/(dt(n) v)
  So the cost v (y − z)² has the mean 2/dt(n) over two independent points (the variance of a Gaussian, not formalised here), which is
  consistent with the exact loss √(1 + 4/dt) ≤ exp(2/dt).
    mean_box  **the bounds e_k ≥ 4/dt_k of all nonzero modes of a box of side 2h sum to at most 52 q, 64 q = 1**, for every h, T ≥ 2h
  So in the Gaussian model the mean cost m of ym/JenLoss is at most 26/64, for every side.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.ChainPiv
import ym.BoxModes

namespace GaussCost

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass BoxModes ChainPiv
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R)

/-- twice the form of the chain with ends y, z -/
def F (m u0 u1 v y z : R) : R := K.add (K.add (rest K u0 u1 v y z) (rest K u0 u1 v y z)) (K.mul m (K.add (sqr K y) (sqr K z)))

/-- **the cost of the overlap** -/
theorem overlap (m u0 u1 v y z : R) : K.add (K.add (F K m u0 u1 v y z) (F K m u0 u1 v y z)) (K.neg (K.add (F K m u0 u1 v y y) (F K m u0 u1 v z z))) =
    K.mul (fo K) (K.mul v (sqr K (K.add y (K.neg z)))) := by
  unfold F rest sqr fo tw
  lib_ring

/-- **the diagonal** -/
theorem diag (m z v : R) (k : Nat) (hv : K.mul (U K m (k + 1)) v = K.one) : F K m (U K m k) (U K m (k + 1)) v z z = K.mul (tw K) (K.mul (K.mul (dt K m (k + 1)) v) (sqr K z)) := by
  unfold dt
  rw [(ch_U K m k).1]
  have e : U K m (k + 2) = K.add (K.mul (K.add (tw K) m) (U K m (k + 1))) (K.neg (U K m k)) := rfl
  rw [e]
  generalize U K m (k + 1) = b at hv ⊢
  generalize U K m k = a
  have q : K.mul m (K.add (sqr K z) (sqr K z)) = K.mul (K.mul b v) (K.mul m (K.add (sqr K z) (sqr K z))) := by rw [hv, K.one_mul]
  unfold F
  rw [q]
  unfold rest sqr tw
  lib_ring

section
variable (O : ORing K) (p : R) (s : Nat → R) (s0 : s 0 = K.zero) (hs : ∀ k, s (k + 2) = K.add (K.mul p (s (k + 1))) (K.neg (s k)))
variable (hp : O.le p (tw K)) (h : Nat) (sn : ∀ k, k ≤ h → O.le K.zero (s k))

/-- the modes of the shell j with their excess -/
def md (q : R) (r : Nat → R) (j : Nat) : List (R × R) := mp (fun m => (m, K.mul q (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j))))) (shc h (ms K s) j)

include s0 hs hp sn in
/-- **the sum of the excesses over a box** -/
theorem mean_box (h1 : O.le K.zero K.one) (top : s h = tw K) (r : Nat → R) (hr : ∀ j, K.mul (cN K (j + 1)) (r j) = K.one) (r0 : ∀ j, O.le K.zero (r j)) (q : R)
    (hq : K.mul (K.mul (fo K) (K.mul (fo K) (fo K))) q = K.one) (q0 : O.le K.zero q) (T : Nat) (hT : h + h ≤ T) :
    (∀ j a, a ∈ md K s h q r j → O.le (fo K) (K.mul a.2 (dt K a.1 (T + T)))) ∧
    O.le (sm K (fun a : R × R => a.2) (flat (md K s h q r) h)) (K.mul (cN K 52) q) := by
  refine ⟨fun j => mem_mp _ (fun a : R × R => O.le (fo K) (K.mul a.2 (dt K a.1 (T + T)))) (shc h (ms K s) j) (fun m hm => ?_), ?_⟩
  · have g := shc_lg K O p s s0 hs hp h sn h1 top j m hm
    exact excess K O h1 m g.1 h T (j + 1) hT g.2 (r j) q (hr j) hq (r0 j) q0
  · exact shell K O r hr r0 h1 (fun a : R × R => a.2) q q0 (md K s h q r) (fun j => by
        unfold md
        rw [len_mp]
        exact shc_len K s h j)
      (fun j => mem_mp _ (fun a : R × R => O.le a.2 (K.mul q (K.mul (K.mul (r j) (r j)) (K.mul (r j) (r j))))) (shc h (ms K s) j) (fun _ _ => O.le_refl _)) h

end

end GaussCost

#print axioms GaussCost.overlap
#print axioms GaussCost.diag
#print axioms GaussCost.mean_box

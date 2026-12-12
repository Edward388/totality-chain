/-
  ns/DyadicLargeEnergy.lean — T37 cycle 687 (goal G400): the per-step hypotheses of ns/DyadicLargeCN from one
  energy bound.

  Lean 4 core plus ns/DyadicLargeCN, ns/DyadicSmallGlobal (ordered ring OrdR), lib/RingTac.
    sum_sq_le        x² ≤ E, y² ≤ E ⇒ (x + y)² ≤ 4E          ((x+y)² + (x−y)² = 2x² + 2y²)
    shell_le         x² ≤ E, y² ≤ E, 4E ≤ A², A ≥ 0 ⇒ x + y ≤ A
    cn_large_energy  if every mode of every a_t has a_t(n)² ≤ E (e.g. E = E(a_0), NSChain.mode_le_energy with the
                     energy decay of the CN scheme), 4E ≤ A², and the critical threshold M_n ≥ A for n ≥ n₀, then
                     E_w(a_t) ≤ E_w(a_0) + Σ_{j<t} h·B with B = Σ_{n<N} [n < n₀] q_n (4E) A.
-/
import ns.DyadicLargeCN
import ns.DyadicSmallGlobal
import lib.RingTac

namespace DyadicLargeEnergy
open DetChain NSChain DyadicHs DyadicCN DyadicLarge DyadicLargeCN DyadicSmallGlobal

section Ring
variable {R : Type} (K : CRing R)

def four (E : R) : R := K.add (K.add E E) (K.add E E)

theorem sum_sq_le (P : Cone K) (x y E : R) (hx : Le K P (K.mul x x) E) (hy : Le K P (K.mul y y) E) :
    Le K P (K.mul (K.add x y) (K.add x y)) (four K E) := by
  have e : K.add (K.mul (K.add x y) (K.add x y)) (K.mul (K.add x (K.neg y)) (K.add x (K.neg y)))
      = K.add (K.add (K.mul x x) (K.mul y y)) (K.add (K.mul x x) (K.mul y y)) := by lib_ring
  have s1 : Le K P (K.mul (K.add x y) (K.add x y))
      (K.add (K.add (K.mul x x) (K.mul y y)) (K.add (K.mul x x) (K.mul y y))) :=
    ⟨_, P.nn_sq _, e⟩
  have s2 : Le K P (K.add (K.add (K.mul x x) (K.mul y y)) (K.add (K.mul x x) (K.mul y y))) (four K E) :=
    le_add' K P _ _ _ _ (le_add' K P _ _ _ _ hx hy) (le_add' K P _ _ _ _ hx hy)
  exact le_trans' K P _ _ _ s1 s2

theorem shell_le (O : OrdR K) (x y E A : R) (hx : Le K O.toCone (K.mul x x) E)
    (hy : Le K O.toCone (K.mul y y) E) (hA : Le K O.toCone (four K E) (K.mul A A)) (hAnn : O.nn A) :
    Le K O.toCone (K.add x y) A :=
  le_of_sq_le K O _ _ hAnn (le_trans' K O.toCone _ _ _ (sum_sq_le K O.toCone x y E hx hy) hA)

theorem cn_large_energy (O : OrdR K) (w c k M : Nat → R) (a : Nat → Nat → R) (h nu A E : R) (n0 N : Nat)
    (hh : O.nn h)
    (h0 : ∀ t, a t 0 = K.zero) (hN : ∀ t, a t (N + 1) = K.zero)
    (step : ∀ t n, K.add (a (t + 1) (n + 1)) (K.neg (a t (n + 1)))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k (n + 1)) (K.add (a (t + 1) (n + 1)) (a t (n + 1))))))
          (dyN K c (fun i => K.add (a (t + 1) i) (a t i)) n)))
    (hq : ∀ n, O.nn (qq K w c n))
    (hcrit : ∀ n, n0 ≤ n → K.mul (qq K w c n) (M n) = K.mul nu (K.mul (w n) (k n)))
    (hmode : ∀ t n, Le K O.toCone (K.mul (a t n) (a t n)) E)
    (hA2 : Le K O.toCone (four K E) (K.mul A A)) (hAnn : O.nn A)
    (hM : ∀ n, n0 ≤ n → Le K O.toCone A (M n))
    (hD : ∀ t n, O.nn (K.mul nu (K.mul (w n) (K.mul (k n)
      (K.mul (K.add (a (t + 1) n) (a t n)) (K.add (a (t + 1) n) (a t n))))))) :
    ∀ t, Le K O.toCone (Ew K w (a t) N)
      (K.add (Ew K w (a 0) N) (sumN K (fun _ => K.mul h (headB K w c (four K E) A n0 N)) t)) :=
  have hA : ∀ t n, Le K O.toCone (K.add (a (t + 1) (n + 1)) (a t (n + 1))) A := fun t n =>
    shell_le K O _ _ E A (hmode (t + 1) (n + 1)) (hmode t (n + 1)) hA2 hAnn
  cn_large_global K O.toCone w c k M a h nu A (four K E) n0 N hh h0 hN step hq hcrit
    (fun t n hn => le_trans' K O.toCone _ _ _ (hA t n) (hM n hn)) hA hAnn
    (fun t n => sum_sq_le K O.toCone _ _ E (hmode (t + 1) n) (hmode t n)) hD

end Ring

end DyadicLargeEnergy

#print axioms DyadicLargeEnergy.sum_sq_le
#print axioms DyadicLargeEnergy.shell_le
#print axioms DyadicLargeEnergy.cn_large_energy

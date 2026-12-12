/-
  ns/AgmonRadius.lean — T37 (goal G859c2-s3k, piece b3): the dyadic choice of the Agmon radius, over an ordered ring.
  With s(m) = m²·Z (m a natural number cast into the ring), Z ≤ A and A ≤ s(M + 1) for some M (Archimedean input),
  there is a natural r with
      s(r + 1) ≤ A ≤ 4·s(r + 1),
  the hypotheses hlo, hhi of ns/AgmonChoice with R = r + 1 and F = 4 (no square roots; induction on M with O.total).
    s_mono, s_ratio, radius_aux, radius_exists
  Lean 4 core plus ns/AgmonChoice, ns/NS3DScheme (castN_nn).
-/
import ns.AgmonChoice
import ns.NS3DScheme

namespace AgmonRadius
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- s(m) = m²·Z -/
def s (Z : R) (m : Nat) : R := K.mul (K.mul (castN K m) (castN K m)) Z

theorem s_mono (Z : R) (hZ : O.nn Z) (m : Nat) : Le K O.toCone (s K Z (m + 1)) (s K Z (m + 2)) := by
  have hc := NS3DScheme.castN_nn K O (m + 1)
  refine ⟨K.mul (K.add (K.add K.one (castN K (m + 1))) (castN K (m + 1))) Z,
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) hc) hc) hZ, ?_⟩
  show K.add (K.mul (K.mul (castN K (m + 1)) (castN K (m + 1))) Z)
      (K.mul (K.add (K.add K.one (castN K (m + 1))) (castN K (m + 1))) Z)
    = K.mul (K.mul (K.add K.one (castN K (m + 1))) (K.add K.one (castN K (m + 1)))) Z
  lib_ring

/-- s(r + 2) ≤ 4·s(r + 1) -/
theorem s_ratio (Z : R) (hZ : O.nn Z) (r : Nat) :
    Le K O.toCone (s K Z (r + 2)) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (s K Z (r + 1))) := by
  have hd := NS3DScheme.castN_nn K O r
  have h1 := RatModel.nn_one' K O.toCone
  have h3d : O.nn (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (castN K r) (castN K r)) (castN K r))) :=
    O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ h1 h1) (O.nn_add _ _ h1 h1))
      (O.nn_add _ _ (O.nn_add _ _ hd hd) hd)
  refine ⟨K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (castN K r) (castN K r)) (castN K r)))
    (castN K r)) Z, O.nn_mul _ _ (O.nn_mul _ _ h3d hd) hZ, ?_⟩
  show K.add (K.mul (K.mul (K.add K.one (K.add K.one (castN K r))) (K.add K.one (K.add K.one (castN K r)))) Z)
      (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add (castN K r) (castN K r)) (castN K r)))
        (castN K r)) Z)
    = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul (K.add K.one (castN K r)) (K.add K.one (castN K r))) Z)
  lib_ring

theorem radius_aux (Z A : R) (hZ : O.nn Z) :
    ∀ k m, Le K O.toCone (s K Z (m + 1)) A → Le K O.toCone A (s K Z (m + 1 + k)) →
      ∃ r : Nat, Le K O.toCone (s K Z (r + 1)) A ∧ Le K O.toCone A (s K Z (r + 2))
  | 0, m, hlo, hhi => ⟨m, hlo, le_trans' K O.toCone _ _ _ hhi (s_mono K O Z hZ m)⟩
  | k + 1, m, hlo, hhi => by
    cases O.total A (s K Z (m + 2)) with
    | inl h => exact ⟨m, hlo, h⟩
    | inr h =>
      have e : m + 1 + 1 + k = m + 1 + (k + 1) := Nat.succ_add (m + 1) k
      exact radius_aux Z A hZ k (m + 1) h (e ▸ hhi)

/-- **A dyadic Agmon radius: s(r + 1) ≤ A ≤ 4·s(r + 1).** -/
theorem radius_exists (Z A : R) (hZ : O.nn Z) (M : Nat) (h1 : Le K O.toCone Z A)
    (hM : Le K O.toCone A (s K Z (M + 1))) :
    ∃ r : Nat, Le K O.toCone (s K Z (r + 1)) A ∧
      Le K O.toCone A (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (s K Z (r + 1))) := by
  have hs1 : Le K O.toCone (s K Z (0 + 1)) A :=
    le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by show K.mul (K.mul (K.add K.one K.zero) (K.add K.one K.zero)) Z = Z; lib_ring)) h1
  have e : 0 + 1 + M = M + 1 := (Nat.succ_add 0 M).trans (congrArg Nat.succ (Nat.zero_add M))
  obtain ⟨r, hlo, hhi⟩ := radius_aux K O Z A hZ M 0 hs1 (e ▸ hM)
  exact ⟨r, hlo, le_trans' K O.toCone _ _ _ hhi (s_ratio K O Z hZ r)⟩

end Ring

end AgmonRadius

#print axioms AgmonRadius.s_mono
#print axioms AgmonRadius.s_ratio
#print axioms AgmonRadius.radius_aux
#print axioms AgmonRadius.radius_exists

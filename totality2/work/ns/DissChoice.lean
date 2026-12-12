/-
  ns/DissChoice.lean — G795-C3L-2: the H² time sum on a window with an enstrophy level, from the step form of
  ns/EnstLocalGalerkin. If Q_{t+1} ≤ νZ_t + h·(a·Z_t² + b·A_t·Z_t), Z_t ≤ Zb (t < n), b·Zb ≤ c and c + c ≤ ν², then
  with Φ_t = νZ_t + h·c·A_t,
      Φ_n + h·c·Σ_{t<n} A_{t+1} ≤ Φ_0 + n·h·a·Zb²,
  so h·c·Σ_{t<n} A_t ≤ νZ_0 + 2h·c·A_0 + n·h·a·Zb²: the H² time sum S_A of CloseLevel, uniform in the cutoff on the
  local window (c = ν²/2 is the cutoff choice of EnstLocalTime).
    step_phi, diss_choice
  Lean 4 core plus ns/EnstGlobal, ns/RatModel, ns/TriadBound, ns/ForceSob, ns/TruncRate.
-/
import ns.EnstGlobal
import ns.RatModel
import ns.TriadBound
import ns.ForceSob
import ns.TruncRate

namespace DissChoice
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem step_phi (ν h a b c Zb : R) (Z A : Nat → R) (hh : O.nn h) (ha : O.nn a) (hb : O.nn b)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul a (K.mul (Z t) (Z t))) (K.mul b (K.mul (A t) (Z t)))))))
    (hz : Le K O.toCone (Z t) Zb) (hbZ : Le K O.toCone (K.mul b Zb) c) (hcc : Le K O.toCone (K.add c c) (K.mul ν ν)) :
    Le K O.toCone (K.add (K.add (K.mul ν (Z (t + 1))) (K.mul (K.mul h c) (A (t + 1)))) (K.mul (K.mul h c) (A (t + 1))))
      (K.add (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (A t))) (K.mul h (K.mul a (K.mul Zb Zb)))) := by
  -- left: νZ' + 2hcA' ≤ νZ' + hν²A' = Q_{t+1}
  have l1 : Le K O.toCone
      (K.add (K.add (K.mul ν (Z (t + 1))) (K.mul (K.mul h c) (A (t + 1)))) (K.mul (K.mul h c) (A (t + 1))))
      (Q K ν h Z A (t + 1)) := by
    have m := le_mul_nn K O.toCone (K.mul h (A (t + 1))) _ _ (O.nn_mul _ _ hh (hA _)) hcc
    have e1 : K.mul (K.mul h (A (t + 1))) (K.add c c)
        = K.add (K.mul (K.mul h c) (A (t + 1))) (K.mul (K.mul h c) (A (t + 1))) := by
      generalize A (t + 1) = x; lib_ring
    have e2 : K.mul (K.mul h (A (t + 1))) (K.mul ν ν) = K.mul (K.mul h (K.mul ν ν)) (A (t + 1)) := by
      generalize A (t + 1) = x; lib_ring
    rw [e1, e2] at m
    have s := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z (t + 1)))) m
    have e3 : K.add (K.mul ν (Z (t + 1))) (K.add (K.mul (K.mul h c) (A (t + 1))) (K.mul (K.mul h c) (A (t + 1))))
        = K.add (K.add (K.mul ν (Z (t + 1))) (K.mul (K.mul h c) (A (t + 1)))) (K.mul (K.mul h c) (A (t + 1))) := by
      generalize A (t + 1) = x; generalize Z (t + 1) = z; lib_ring
    rw [e3] at s
    exact s
  -- right: a Z² ≤ a Zb², b A Z ≤ c A
  have z2 : Le K O.toCone (K.mul (Z t) (Z t)) (K.mul Zb Zb) :=
    TriadBound.le_mul_both K O.toCone _ _ _ _ (hZ t) (TruncRate.nn_of_le K O _ _ (hZ t) hz) hz hz
  have r1 := le_mul_nn K O.toCone a _ _ ha z2
  have bz : Le K O.toCone (K.mul b (K.mul (A t) (Z t))) (K.mul c (A t)) := by
    have m1 := le_mul_nn K O.toCone (K.mul b (A t)) _ _ (O.nn_mul _ _ hb (hA t)) hz
    have m2 := ForceSob.le_mul_right' K O.toCone hbZ (hA t)
    have e1 : K.mul (K.mul b (A t)) (Z t) = K.mul b (K.mul (A t) (Z t)) := by
      generalize A t = x; generalize Z t = z; lib_ring
    have e2 : K.mul (K.mul b (A t)) Zb = K.mul (K.mul b Zb) (A t) := by generalize A t = x; lib_ring
    rw [e1, e2] at m1
    exact le_trans' K O.toCone _ _ _ m1 m2
  have r := le_mul_nn K O.toCone h _ _ hh (le_add' K O.toCone _ _ _ _ r1 bz)
  have s := le_trans' K O.toCone _ _ _ step (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (Z t))) r)
  have e : K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul a (K.mul Zb Zb)) (K.mul c (A t))))
      = K.add (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (A t))) (K.mul h (K.mul a (K.mul Zb Zb))) := by
    generalize A t = x; generalize Z t = z; lib_ring
  rw [e] at s
  exact le_trans' K O.toCone _ _ _ l1 s

theorem diss_choice (ν h a b c Zb : R) (Z A : Nat → R) (hh : O.nn h) (ha : O.nn a) (hb : O.nn b)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul a (K.mul (Z t) (Z t))) (K.mul b (K.mul (A t) (Z t)))))))
    (hbZ : Le K O.toCone (K.mul b Zb) c) (hcc : Le K O.toCone (K.add c c) (K.mul ν ν)) :
    ∀ n, (∀ t, t < n → Le K O.toCone (Z t) Zb) →
      Le K O.toCone (K.add (K.add (K.mul ν (Z n)) (K.mul (K.mul h c) (A n)))
          (K.mul (K.mul h c) (sumN K (fun t => A (t + 1)) n)))
        (K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (A 0))) (K.mul (castN K n) (K.mul h (K.mul a (K.mul Zb Zb)))))
  | 0, _ => ⟨K.zero, O.nn_zero, by
      show K.add (K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (A 0))) (K.mul (K.mul h c) K.zero)) K.zero
        = K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (A 0))) (K.mul K.zero (K.mul h (K.mul a (K.mul Zb Zb))))
      generalize A 0 = x; generalize Z 0 = z; lib_ring⟩
  | n + 1, hz => by
    have ih := diss_choice ν h a b c Zb Z A hh ha hb hZ hA step hbZ hcc n (fun t ht => hz t (Nat.lt_succ_of_lt ht))
    have st := step_phi K O ν h a b c Zb Z A hh ha hb hZ hA (step n) (hz n (Nat.lt_succ_self n)) hbZ hcc
    have s := le_add' K O.toCone _ _ _ _ st (le_refl' K O.toCone (K.mul (K.mul h c) (sumN K (fun t => A (t + 1)) n)))
    have s2 := le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone (K.mul h (K.mul a (K.mul Zb Zb))))
    show Le K O.toCone (K.add (K.add (K.mul ν (Z (n + 1))) (K.mul (K.mul h c) (A (n + 1))))
        (K.mul (K.mul h c) (K.add (sumN K (fun t => A (t + 1)) n) (A (n + 1)))))
      (K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (A 0))) (K.mul (K.add K.one (castN K n)) (K.mul h (K.mul a (K.mul Zb Zb)))))
    have e1 : K.add (K.add (K.mul ν (Z (n + 1))) (K.mul (K.mul h c) (A (n + 1))))
        (K.mul (K.mul h c) (K.add (sumN K (fun t => A (t + 1)) n) (A (n + 1))))
        = K.add (K.add (K.add (K.mul ν (Z (n + 1))) (K.mul (K.mul h c) (A (n + 1)))) (K.mul (K.mul h c) (A (n + 1))))
          (K.mul (K.mul h c) (sumN K (fun t => A (t + 1)) n)) := by
      generalize sumN K (fun t => A (t + 1)) n = S; generalize A (n + 1) = x; generalize Z (n + 1) = z; lib_ring
    have e2 : K.add (K.add (K.add (K.mul ν (Z n)) (K.mul (K.mul h c) (A n))) (K.mul h (K.mul a (K.mul Zb Zb))))
        (K.mul (K.mul h c) (sumN K (fun t => A (t + 1)) n))
        = K.add (K.add (K.add (K.mul ν (Z n)) (K.mul (K.mul h c) (A n))) (K.mul (K.mul h c) (sumN K (fun t => A (t + 1)) n)))
          (K.mul h (K.mul a (K.mul Zb Zb))) := by
      generalize sumN K (fun t => A (t + 1)) n = S; generalize A n = x; generalize Z n = z; lib_ring
    have e3 : K.add (K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (A 0))) (K.mul (castN K n) (K.mul h (K.mul a (K.mul Zb Zb)))))
        (K.mul h (K.mul a (K.mul Zb Zb)))
        = K.add (K.add (K.mul ν (Z 0)) (K.mul (K.mul h c) (A 0))) (K.mul (K.add K.one (castN K n)) (K.mul h (K.mul a (K.mul Zb Zb)))) := by
      generalize castN K n = m; generalize A 0 = x; generalize Z 0 = z; lib_ring
    rw [e1]
    rw [e2] at s
    rw [e3] at s2
    exact le_trans' K O.toCone _ _ _ s s2

end Gen
end DissChoice

#print axioms DissChoice.step_phi
#print axioms DissChoice.diss_choice

/-
  ns/ForceTime.lean — T37 cycle 1800 (goal G856c): the time-summed force difference, over an ordered ring. If the
  force difference energy obeys the Lipschitz form of ForceDiff/EnstLipschitz, D_t ≤ αZ_t + βA_t (Z, A the Z- and
  A-energies of the coefficient difference d_t), and Q_t = νZ_t + hν²A_t ≤ q for t < n (TruncEps/TruncTri), then
    step_le     ν²·h·D_t ≤ (hαν + β)·q
    force_time  ν²·Σ_{t<n} h·D_t ≤ n·(hαν + β)·q
    mode_le     r ∈ L  ⇒  |ΔN_r|² ≤ Σ_L |ΔN|²   (so the same bound holds for each low mode)
  — the force term of TeleCS.tele_diff is controlled by the truncation Cauchy bound q.
  Lean 4 core plus ns/SchemeTele, ns/DyadicCoef (term_le), ns/DyadicLarge.
-/
import ns.SchemeTele
import ns.DyadicCoef

namespace ForceTime
open DetChain NSChain DyadicSmallGlobal DyadicLarge LibRing FourierGalerkin ForceBound SchemeTele

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem step_le (ν h α β q Z A D : R) (hν : O.nn ν) (hh : O.nn h) (hα : O.nn α) (hβ : O.nn β) (hZ : O.nn Z) (hA : O.nn A)
    (hD : Le K O.toCone D (K.add (K.mul α Z) (K.mul β A)))
    (hQ : Le K O.toCone (K.add (K.mul ν Z) (K.mul (K.mul h (K.mul ν ν)) A)) q) :
    Le K O.toCone (K.mul (K.mul ν ν) (K.mul h D)) (K.mul (K.add (K.mul (K.mul h α) ν) β) q) := by
  have nZ : O.nn (K.mul ν Z) := O.nn_mul _ _ hν hZ
  have nA : O.nn (K.mul (K.mul h (K.mul ν ν)) A) := O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA
  have q1 : Le K O.toCone (K.mul ν Z) q := le_trans' K O.toCone _ _ _ ⟨_, nA, rfl⟩ hQ
  have q2 : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) A) q :=
    le_trans' K O.toCone _ _ _ ⟨K.mul ν Z, nZ, (by lib_ring)⟩ hQ
  have s1 := le_mul_nn K O.toCone (K.mul (K.mul ν ν) h) _ _ (O.nn_mul _ _ (O.nn_sq ν) hh) hD
  have s2 := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone (K.mul (K.mul h α) ν) _ _
      (O.nn_mul _ _ (O.nn_mul _ _ hh hα) hν) q1) (le_mul_nn K O.toCone β _ _ hβ q2)
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ s1 (le_trans' K O.toCone _ _ _
    ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ s2 ⟨K.zero, O.nn_zero, ?_⟩)))
  · lib_ring
  · lib_ring
  · lib_ring

theorem force_time (ν h α β q : R) (Z A D : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hα : O.nn α) (hβ : O.nn β)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (hD : ∀ t, Le K O.toCone (D t) (K.add (K.mul α (Z t)) (K.mul β (A t))))
    (hQ : ∀ t, Le K O.toCone (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t))) q) :
    ∀ n, Le K O.toCone (K.mul (K.mul ν ν) (tsum K (fun t => K.mul h (D t)) n))
      (K.mul (castN K n) (K.mul (K.add (K.mul (K.mul h α) ν) β) q))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (K.mul (K.mul ν ν) K.zero) K.zero = K.mul K.zero _; lib_ring⟩
  | n + 1 => by
    have ih := force_time ν h α β q Z A D hν hh hα hβ hZ hA hD hQ n
    have st := step_le K O ν h α β q (Z n) (A n) (D n) hν hh hα hβ (hZ n) (hA n) (hD n) (hQ n)
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
      (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ ih st) ⟨K.zero, O.nn_zero, ?_⟩)
    · show K.add (K.mul (K.mul ν ν) (K.add (tsum K (fun t => K.mul h (D t)) n) (K.mul h (D n)))) K.zero
        = K.add (K.mul (K.mul ν ν) (tsum K (fun t => K.mul h (D t)) n)) (K.mul (K.mul ν ν) (K.mul h (D n)))
      lib_ring
    · show K.add (K.add (K.mul (castN K n) (K.mul (K.add (K.mul (K.mul h α) ν) β) q))
          (K.mul (K.add (K.mul (K.mul h α) ν) β) q)) K.zero
        = K.mul (K.add K.one (castN K n)) (K.mul (K.add (K.mul (K.mul h α) ν) β) q)
      lib_ring

theorem mode_le {I : Type} (L : List I) (ΔN : I → V3 R) (r : I) (hr : r ∈ L) :
    Le K O.toCone (dot3 K (ΔN r) (ΔN r)) (lsum K (fun p => dot3 K (ΔN p) (ΔN p)) L) :=
  DyadicCoef.term_le K O (fun p => dot3 K (ΔN p) (ΔN p)) (fun p => dot3_nn K O.toCone (ΔN p)) L r hr

end Gen
end ForceTime

#print axioms ForceTime.step_le
#print axioms ForceTime.force_time
#print axioms ForceTime.mode_le

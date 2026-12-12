/-
  ns/DampSum.lean — T37 cycle 1816 (goal G857d, piece 1): DampGronwall with a time-dependent source, over an ordered
  ring. With Q_t = νZ_t + hν²A_t, Z_t ≤ A_t, α_t + β_t ≤ ν² and the step
      Q_{t+1} ≤ νZ_t + h(α_tZ_t + β_tA_t) + h·S_t,
    damp_sum   Q_n ≤ Q_0 + Σ_{t<n} h·S_t
  so a source whose time integral is finite (dissipation sums, EnstDiss) gives a bound uniform in n.
  Lean 4 core plus ns/DampGronwall, ns/SchemeTele (tsum).
-/
import ns.DampGronwall
import ns.SchemeTele

namespace DampSum
open DetChain NSChain DyadicSmallGlobal DyadicLarge LibRing EnstGlobal SchemeTele

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem damp_sum (ν h : R) (Z A α β S : Nat → R) (hh : O.nn h) (hα : ∀ t, O.nn (α t))
    (hA : ∀ t, O.nn (A t)) (hZA : ∀ t, Le K O.toCone (Z t) (A t))
    (hab : ∀ t, Le K O.toCone (K.add (α t) (β t)) (K.mul ν ν))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t)))) :
    ∀ n, Le K O.toCone (Q K ν h Z A n) (K.add (Q K ν h Z A 0) (tsum K (fun t => K.mul h (S t)) n))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (Q K ν h Z A 0) K.zero = K.add (Q K ν h Z A 0) K.zero; rfl⟩
  | n + 1 => by
    have d := DampGronwall.damp_step K O ν h (α n) (β n) (S n) (Z n) (A n) (Z (n + 1)) (A (n + 1)) hh (hα n) (hA n)
      (hZA n) (hab n) (step n)
    have ih := damp_sum ν h Z A α β S hh hα hA hZA hab step n
    have c := le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone (K.mul h (S n)))
    refine le_trans' K O.toCone _ _ _ d (le_trans' K O.toCone _ _ _ c ⟨K.zero, O.nn_zero, ?_⟩)
    show K.add (K.add (K.add (Q K ν h Z A 0) (tsum K (fun t => K.mul h (S t)) n)) (K.mul h (S n))) K.zero
      = K.add (Q K ν h Z A 0) (K.add (tsum K (fun t => K.mul h (S t)) n) (K.mul h (S n)))
    lib_ring

end Gen
end DampSum

#print axioms DampSum.damp_sum

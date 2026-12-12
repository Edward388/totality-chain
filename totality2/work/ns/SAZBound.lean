/-
  ns/SAZBound — G795-C3: the input of ns/CondClose from a level bound and the H² time sum. If Z_t ≤ Zmax on the steps
  t < n and A_t, h ≥ 0, then
      Σ_{t<n} h·A_t·Z_t ≤ Zmax·Σ_{t<n} h·A_t,
  so on a window where the enstrophy stays below Zmax (local existence windows, ns/EnstLocalTime) the conditional
  closeness of CondClose needs only the H² time sum. Over any cone.
    saz_le
  Lean 4 core plus ns/TailTime, ns/ShellBudget.
-/
import ns.TailTime

namespace SAZBound
open DetChain NSChain LibRing DyadicLarge

variable {R : Type} (K : CRing R)

theorem saz_le (P : Cone K) (h Zmax : R) (A Z : Nat → R) (hh : P.nn h) (hA : ∀ t, P.nn (A t)) :
    ∀ n, (∀ t, t < n → Le K P (Z t) Zmax) →
      Le K P (sumN K (fun t => K.mul h (K.mul (A t) (Z t))) n) (K.mul Zmax (sumN K (fun t => K.mul h (A t)) n))
  | 0, _ => ⟨K.zero, P.nn_zero, by
      show K.add K.zero K.zero = K.mul Zmax K.zero
      lib_ring⟩
  | n + 1, hz => by
    have ih := saz_le P h Zmax A Z hh hA n (fun t ht => hz t (Nat.lt_succ_of_lt ht))
    have m := le_mul_nn K P (K.mul h (A n)) _ _ (P.nn_mul _ _ hh (hA n)) (hz n (Nat.lt_succ_self n))
    have s := le_add' K P _ _ _ _ ih m
    show Le K P (K.add (sumN K (fun t => K.mul h (K.mul (A t) (Z t))) n) (K.mul h (K.mul (A n) (Z n))))
      (K.mul Zmax (K.add (sumN K (fun t => K.mul h (A t)) n) (K.mul h (A n))))
    have e1 : K.mul (K.mul h (A n)) (Z n) = K.mul h (K.mul (A n) (Z n)) := by
      generalize A n = a
      generalize Z n = z
      lib_ring
    have e2 : K.add (K.mul Zmax (sumN K (fun t => K.mul h (A t)) n)) (K.mul (K.mul h (A n)) Zmax)
        = K.mul Zmax (K.add (sumN K (fun t => K.mul h (A t)) n) (K.mul h (A n))) := by
      generalize sumN K (fun t => K.mul h (A t)) n = S
      generalize A n = a
      lib_ring
    rw [e1, e2] at s
    exact s

end SAZBound

#print axioms SAZBound.saz_le

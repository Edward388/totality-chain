/-
  ns/CondClose — G795-C3 (conditional closeness, one statement): if the truncation defect obeys S_t ≤ κ·A_t·Z_t
  (ns/TruncBound.err_bound: κ = ι²(C₂ + C₁/(R+1)²)) and the run has Σ_{t<n} h·A_t·Z_t ≤ S_AZ, then the Grönwall
  recursion of the truncation difference gives
      Q_n ≤ Π_{t<n} g_t · (Q_0 + κ·S_AZ),
  so with Q_0 = 0 (same data) the difference of the two truncations is at most Π g·κ·S_AZ — of order 1/(R+1)² once
  C₂ is made small — provided S_AZ is uniform in the cutoff (the open input, NS_LOG G795-C3 correction).
    sum_scale   Σ h·S_t ≤ κ·Σ h·A_t·Z_t
    cond_close  the bound above
  Lean 4 core plus ns/GronSum, ns/TailTime, ns/ShellBudget.
-/
import ns.GronSum
import ns.TailTime

namespace CondClose
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall EnstGlobal GronwallSrc GoodGron GronSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem sum_scale (h κ : R) (S W : Nat → R) (hh : O.nn h) (hS : ∀ t, Le K O.toCone (S t) (K.mul κ (W t))) (n : Nat) :
    Le K O.toCone (sumN K (fun t => K.mul h (S t)) n) (K.mul κ (sumN K (fun t => K.mul h (W t)) n)) := by
  have s := ShellBudget.sum_le K O.toCone (fun t => K.mul h (S t)) (fun t => K.mul κ (K.mul h (W t)))
    (fun t => by
      have m := le_mul_nn K O.toCone h _ _ hh (hS t)
      have e : K.mul h (K.mul κ (W t)) = K.mul κ (K.mul h (W t)) := by
        generalize W t = w
        lib_ring
      rw [e] at m
      exact m) n
  rw [TailTime.mul_sum K κ (fun t => K.mul h (W t)) n]
  exact s

theorem cond_close (ν h κ SAZ : R) (g Z A α β S A2 Z2 : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h)
    (hκ : O.nn κ) (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hα : ∀ t, O.nn (α t))
    (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (hg : ∀ t, Le K O.toCone K.one (g t)) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (α t))) (K.mul ν (g t)))
    (hS : ∀ t, O.nn (S t))
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (α t) (Z t)) (K.mul (β t) (A t))))) (K.mul h (S t))))
    (hdef : ∀ t, Le K O.toCone (S t) (K.mul κ (K.mul (A2 t) (Z2 t))))
    (n : Nat) (hSAZ : Le K O.toCone (sumN K (fun t => K.mul h (K.mul (A2 t) (Z2 t))) n) SAZ) :
    Le K O.toCone (Q K ν h Z A n) (K.mul (gprod K g n) (K.add (Q K ν h Z A 0) (K.mul κ SAZ))) := by
  have a := gron_src K O ν h g Z A α β S hν hν0 hh hZ hA hα hβ hg hαg hS step n
  have b := le_trans' K O.toCone _ _ _ (sum_scale K O h κ S (fun t => K.mul (A2 t) (Z2 t)) hh hdef n)
    (le_mul_nn K O.toCone κ _ _ hκ hSAZ)
  have hP : O.nn (gprod K g n) :=
    TruncRate.nn_of_le K O _ _ (RatModel.nn_one' K O.toCone) (one_le_gprod K O g hg n)
  have c := le_mul_nn K O.toCone (gprod K g n) _ _ hP (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (Q K ν h Z A 0)) b)
  exact le_trans' K O.toCone _ _ _ a c

end Gen
end CondClose

#print axioms CondClose.sum_scale
#print axioms CondClose.cond_close

/-
  ns/RateSum.lean — T37 goal G795-C1c (piece 2): the summed Gronwall rate through the time sums of the two norms, and
  the window form of the closeness bound, over an ordered field. With rate α_t = pZ'_t + qA'_t (Z' the enstrophy of
  one run, A' the H² norm of the other, as in ForcedDiffStep), S_n = Σ_{t<n} hα_t/ν:
    xs_lin      S_n = iν·(p·Σ_{t<n} hZ'_t + q·Σ_{t<n} hA'_t)
    rate_le     Σ hZ' ≤ EZ, Σ hA' ≤ EA  ⇒  S_n ≤ c := iν(p·EZ + q·EA)
    gron_window if moreover 1 − c ≥ 0:  Q_n·(1 − c) ≤ Q_0 + n·h·Sb
  EZ comes from the energy inequality (CN3DDissip: hΣZ ≤ E₀/ν); EA is the open H² time sum (CNPalin on good steps,
  bad_step_palin on bad ones): the closeness of two runs on [0, nh] reduces to that one sum.
  Lean 4 core plus ns/GoodSum.
-/
import ns.GoodSum

namespace RateSum
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall EnstGlobal GronwallSrc GoodGron GoodSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem xs_lin (p q iν h : R) (Z A : Nat → R) : ∀ n,
    xs K (fun t => K.mul (K.mul h (K.add (K.mul p (Z t)) (K.mul q (A t)))) iν) n
      = K.mul iν (K.add (K.mul p (xs K (fun t => K.mul h (Z t)) n)) (K.mul q (xs K (fun t => K.mul h (A t)) n)))
  | 0 => by
    show K.zero = K.mul iν (K.add (K.mul p K.zero) (K.mul q K.zero))
    lib_ring
  | n + 1 => by
    show K.add (K.mul (K.mul h (K.add (K.mul p (Z n)) (K.mul q (A n)))) iν)
        (xs K (fun t => K.mul (K.mul h (K.add (K.mul p (Z t)) (K.mul q (A t)))) iν) n)
      = K.mul iν (K.add (K.mul p (K.add (K.mul h (Z n)) (xs K (fun t => K.mul h (Z t)) n)))
          (K.mul q (K.add (K.mul h (A n)) (xs K (fun t => K.mul h (A t)) n))))
    rw [xs_lin p q iν h Z A n]
    generalize xs K (fun t => K.mul h (Z t)) n = SZ
    generalize xs K (fun t => K.mul h (A t)) n = SA
    generalize Z n = z
    generalize A n = a
    lib_ring

theorem rate_le (p q iν h EZ EA : R) (Z A : Nat → R) (hp : O.nn p) (hq : O.nn q) (hiν : O.nn iν) (n : Nat)
    (hEZ : Le K O.toCone (xs K (fun t => K.mul h (Z t)) n) EZ) (hEA : Le K O.toCone (xs K (fun t => K.mul h (A t)) n) EA) :
    Le K O.toCone (xs K (fun t => K.mul (K.mul h (K.add (K.mul p (Z t)) (K.mul q (A t)))) iν) n)
      (K.mul iν (K.add (K.mul p EZ) (K.mul q EA))) := by
  rw [xs_lin K p q iν h Z A n]
  exact le_mul_nn K O.toCone iν _ _ hiν
    (le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone p _ _ hp hEZ) (le_mul_nn K O.toCone q _ _ hq hEA))

/-- **Closeness on a window**: once the summed rate bound c is < 1. -/
theorem gron_window (ν iν h Sb p q EZ EA : R) (Z A Z' A' β S : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero)
    (hνi : K.mul ν iν = K.one) (hiν : O.nn iν) (hh : O.nn h) (hp : O.nn p) (hq : O.nn q)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hZ' : ∀ t, O.nn (Z' t)) (hA' : ∀ t, O.nn (A' t))
    (hβ : ∀ t, Le K O.toCone (β t) (K.mul ν ν))
    (hS : ∀ t, Le K O.toCone (S t) Sb) (hSb : O.nn Sb)
    (step : ∀ t, Le K O.toCone (Q K ν h Z A (t + 1))
      (K.add (K.add (K.mul ν (Z t)) (K.mul h (K.add (K.mul (K.add (K.mul p (Z' t)) (K.mul q (A' t))) (Z t))
        (K.mul (β t) (A t))))) (K.mul h (S t))))
    (n : Nat) (hEZ : Le K O.toCone (xs K (fun t => K.mul h (Z' t)) n) EZ)
    (hEA : Le K O.toCone (xs K (fun t => K.mul h (A' t)) n) EA)
    (hc : O.nn (K.add K.one (K.neg (K.mul iν (K.add (K.mul p EZ) (K.mul q EA)))))) :
    Le K O.toCone (K.mul (Q K ν h Z A n) (K.add K.one (K.neg (K.mul iν (K.add (K.mul p EZ) (K.mul q EA))))))
      (K.add (Q K ν h Z A 0) (K.mul (castN K n) (K.mul h Sb))) := by
  have hα : ∀ t, O.nn (K.add (K.mul p (Z' t)) (K.mul q (A' t))) := fun t =>
    O.nn_add _ _ (O.nn_mul _ _ hp (hZ' t)) (O.nn_mul _ _ hq (hA' t))
  have r := rate_le K O p q iν h EZ EA Z' A' hp hq hiν n hEZ hEA
  cases r with
  | intro d hd =>
    have h1 : O.nn (K.add K.one (K.neg (xs K (fun t => K.mul (K.mul h (K.add (K.mul p (Z' t)) (K.mul q (A' t)))) iν) n))) := by
      have e : K.add K.one (K.neg (xs K (fun t => K.mul (K.mul h (K.add (K.mul p (Z' t)) (K.mul q (A' t)))) iν) n))
          = K.add (K.add K.one (K.neg (K.mul iν (K.add (K.mul p EZ) (K.mul q EA))))) d := by
        rw [← hd.2]
        generalize xs K (fun t => K.mul (K.mul h (K.add (K.mul p (Z' t)) (K.mul q (A' t)))) iν) n = X
        lib_ring
      rw [e]
      exact O.nn_add _ _ hc hd.1
    have g := gron_sum K O ν iν h Sb Z A (fun t => K.add (K.mul p (Z' t)) (K.mul q (A' t))) β S hν hν0 hνi hiν hh
      hZ hA hα hβ hS hSb step n h1
    have hQ : O.nn (Q K ν h Z A n) :=
      O.nn_add _ _ (O.nn_mul _ _ hν (hZ n)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA n))
    refine le_trans' K O.toCone _ _ _ ⟨K.mul (Q K ν h Z A n) d, O.nn_mul _ _ hQ hd.1, ?_⟩ g
    rw [← hd.2]
    generalize xs K (fun t => K.mul (K.mul h (K.add (K.mul p (Z' t)) (K.mul q (A' t)))) iν) n = X
    generalize Q K ν h Z A n = W
    lib_ring

end Gen
end RateSum

#print axioms RateSum.xs_lin
#print axioms RateSum.rate_le
#print axioms RateSum.gron_window

/-
  ym/ObsChain — T45C-g5 step g5-8: the Cauchy–Schwarz chain of ym/CSChainD for an abstract correlation function.
  The plaquette chain used the plaquette observable only through the reflection form on the distance sequence
  (CSPlaqD.plaq_formErr).  Here c s t (the correlation of the observables at times s and t) and an error T are
  arbitrary rationals with that form hypothesis
      hform :  a + 2k + w < K + 1,  a + (m + k + k) + 1 = 2K + 2   (w = time width of the observable)  ⇒  FormErr (c a (m+k+k)) (c a (m+k)) (c a m) T,
  so every observable family with a reflection form (ym/FamRP, ym/FamShift) inherits the chain.
    form_cs     d(k)² ≤ (d(2k) + 2E)(d(0) + 2E) for E ≥ T, E > 0
    chain_obs   Aⱼ² ≤ C₀ Aⱼ₊₁ + δ  (Aⱼ = c a (u j) + 2E, C₀ = c a b + 2E, δ = 4EM + 4E²)
  Lean 4 core only, no axioms.
-/
import ym.CSChainD

namespace ObsChain

open LibRat LibRing Open.YangMillsC.RatORing CSGap

/-- **Cauchy–Schwarz on the distance sequence of an abstract correlation** -/
theorem form_cs (c : Nat → Nat → Q) (T : Q) (K w : Nat)
    (hform : ∀ a k m, a + k + k + w < K + 1 → a + (m + k + k) + 1 = 2 * K + 2 →
      CSErrQ.FormErr (c a (m + k + k)) (c a (m + k)) (c a m) T)
    (a k m : Nat) (ha : a + k + k + w < K + 1) (e : a + (m + k + k) + 1 = 2 * K + 2)
    (E : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le T E) :
    ratO.le (ratR.mul (c a (m + k)) (c a (m + k)))
      (ratR.mul (ratR.add (c a (m + k + k)) (ratR.add E E)) (ratR.add (c a m) (ratR.add E E))) :=
  CSErrQ.cs_err_form _ _ _ E hE hE0 (CSErrQ.formErr_mono _ _ _ _ _ hTE (hform a k m ha e))

/-- **the Cauchy–Schwarz chain of an abstract correlation**: Aⱼ² ≤ C₀ Aⱼ₊₁ + δ -/
theorem chain_obs (c : Nat → Nat → Q) (T : Q) (K w : Nat)
    (hform : ∀ a k m, a + k + k + w < K + 1 → a + (m + k + k) + 1 = 2 * K + 2 →
      CSErrQ.FormErr (c a (m + k + k)) (c a (m + k)) (c a m) T)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (u : Nat → Nat) (h0 : u 0 + 1 = b)
    (n : Nat) (hu : ∀ j, j < n → u (j + 1) + (ee j + 1) = u j)
    (E M : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le T E)
    (hM : ∀ j, j < n → ratO.le (c a (u j)) M)
    (j : Nat) (hjn : j < n) (hj : a + (ee j + 1) + (ee j + 1) + w < K + 1) :
    ratO.le (ratR.mul (ratR.add (c a (u j)) (ratR.add E E)) (ratR.add (c a (u j)) (ratR.add E E)))
      (ratR.add (ratR.mul (ratR.add (c a b) (ratR.add E E)) (ratR.add (c a (u (j + 1))) (ratR.add E E)))
        (ratR.add (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) M) (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) E))) := by
  have hb := CSChainD.u_mirror u b h0 n hu j (Nat.le_of_lt hjn)
  have e : a + (u (j + 1) + (ee j + 1) + (ee j + 1)) + 1 = 2 * K + 2 := by
    rw [hu j hjn, hb]; exact eab
  have cs := form_cs c T K w hform a (ee j + 1) (u (j + 1)) hj e E hE hE0 hTE
  rw [hu j hjn, hb] at cs
  exact CSChainD.shift_cs _ _ _ E M hE (hM j hjn) cs

end ObsChain

#print axioms ObsChain.form_cs
#print axioms ObsChain.chain_obs

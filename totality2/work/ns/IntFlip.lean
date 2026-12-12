/-
  ns/IntFlip.lean — T37 cycle 722 (goal G435): at an energy-conserving step of an integer Crank–Nicolson Galerkin
  scheme (h, ν, k_n ≥ 1) every mode flips sign: a_{t+1}(n) = −a_t(n).

  Lean 4 core plus ns/DyadicModelSupp (one_le_sq, no_le_pred), ns/DyadicModelMode (term_le), ns/IntDrops,
  NSChain (cn_energy: E' + hν Σ k (a'+a)² = E, exact).
    nn_le_zero    x ≥ 0, x ≤ 0 ⇒ x = 0
    le_mul_ge1    1 ≤ h, X ≥ 0 ⇒ X ≤ h·X
    zero_of_mul   1 ≤ h, X ≥ 0, h·X = 0 ⇒ X = 0
    sq_zero       a·a = 0 ⇒ a = 0
    flip          E(t+1) = E(t) ⇒ a_{t+1}(n) = −a_t(n) for n < N
  With IntDrops: all but at most E₀ steps of an integer scheme are pure sign flips.
-/
import ns.DyadicModelSupp
import ns.IntDrops

namespace IntFlip
open DetChain NSChain DyadicSmallGlobal LibInt LibRing IntOrd DyadicLarge DyadicModelMode DyadicModelSupp

theorem nn_le_zero (x : Int) (hx : NN x) (h : Le intR intCone x 0) : x = 0 := by
  cases hx with
  | intro p hp =>
    cases h with
    | intro d hd =>
      cases hd.1 with
      | intro q hq =>
        have e : Int.ofNat p + Int.ofNat q = 0 := by rw [← hp, ← hq]; exact hd.2
        have e2 : Int.ofNat (p + q) = Int.ofNat 0 := e
        have e3 : p + q = 0 := Int.ofNat.inj e2
        rw [hp, Nat.eq_zero_of_add_eq_zero_right e3]; rfl

theorem le_mul_ge1 (h X : Int) (h1 : Le intR intCone 1 h) (hX : NN X) : Le intR intCone X (h * X) := by
  cases h1 with
  | intro d hd =>
    refine ⟨d * X, intCone.nn_mul _ _ hd.1 hX, ?_⟩
    have e : (1 : Int) + d = h := hd.2
    rw [← e]; show X + d * X = (1 + d) * X; lib_int

theorem zero_of_mul (h X : Int) (h1 : Le intR intCone 1 h) (hX : NN X) (e : h * X = 0) : X = 0 :=
  nn_le_zero X hX (by have l := le_mul_ge1 h X h1 hX; rw [e] at l; exact l)

theorem sq_zero : ∀ a : Int, a * a = 0 → a = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (k + 1), e => by
    have l := one_le_sq (Int.ofNat (k + 1)) (fun q => Nat.noConfusion (Int.ofNat.inj (q : Int.ofNat (k + 1) = Int.ofNat 0)))
    rw [e] at l; exact absurd l (no_le_pred 0)
  | Int.negSucc k, e => by
    have l := one_le_sq (Int.negSucc k) (fun q => Int.noConfusion q)
    rw [e] at l; exact absurd l (no_le_pred 0)

theorem nn_of_ge1 (h : Int) (h1 : Le intR intCone 1 h) : NN h := by
  cases h1 with
  | intro d hd => rw [← hd.2]; exact intCone.nn_add _ _ ⟨1, rfl⟩ hd.1

theorem flip (a a' k Nn : Nat → Int) (h nu : Int) (N : Nat)
    (hh : Le intR intCone 1 h) (hnu : Le intR intCone 1 nu) (hk : ∀ n, Le intR intCone 1 (k n))
    (step : ∀ n, intR.add (a' n) (intR.neg (a n))
      = intR.mul h (intR.add (intR.neg (intR.mul nu (intR.mul (k n) (intR.add (a' n) (a n))))) (Nn n)))
    (neutral : sumN intR (fun n => intR.mul (intR.add (a' n) (a n)) (Nn n)) N = intR.zero)
    (heq : sumN intR (fun n => intR.mul (a' n) (a' n)) N = sumN intR (fun n => intR.mul (a n) (a n)) N) :
    ∀ n, n < N → a' n = -a n := by
  intro n hn
  have ce := cn_energy intR a a' k Nn h nu N step neutral
  rw [heq] at ce
  generalize sumN intR (fun n => intR.mul (a n) (a n)) N = E at ce
  let f : Nat → Int := fun n => intR.mul (k n) (intR.mul (intR.add (a' n) (a n)) (intR.add (a' n) (a n)))
  have hf : ∀ j, NN (f j) := fun j => intCone.nn_mul _ _ (nn_of_ge1 _ (hk j)) (nn_sq' _)
  have hS : NN (sumN intR f N) := sumN_nn intR intCone f hf N
  have hD : intR.mul h (intR.mul nu (sumN intR f N)) = 0 := by
    have c2 : E + intR.mul h (intR.mul nu (sumN intR f N)) = E := ce
    generalize intR.mul h (intR.mul nu (sumN intR f N)) = D at c2
    have : D = (E + D) + -E := by lib_int
    rw [this, c2]; lib_int
  have hS0 : sumN intR f N = 0 :=
    zero_of_mul nu _ hnu hS (zero_of_mul h _ hh (intCone.nn_mul _ _ (nn_of_ge1 _ hnu) hS) hD)
  have hfn : f n = 0 := by
    have l := term_le intR intCone f hf n N hn
    rw [hS0] at l
    exact nn_le_zero _ (hf n) l
  have hs2 : intR.mul (intR.add (a' n) (a n)) (intR.add (a' n) (a n)) = 0 :=
    zero_of_mul (k n) _ (hk n) (nn_sq' _) hfn
  have hs : a' n + a n = 0 := sq_zero _ hs2
  have : a' n = (a' n + a n) + -a n := by lib_int
  rw [this, hs]; lib_int

end IntFlip

#print axioms IntFlip.nn_le_zero
#print axioms IntFlip.le_mul_ge1
#print axioms IntFlip.zero_of_mul
#print axioms IntFlip.sq_zero
#print axioms IntFlip.nn_of_ge1
#print axioms IntFlip.flip

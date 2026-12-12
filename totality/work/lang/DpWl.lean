/-
  lang/DpWl — T51 / G4 (b1) at all n, (pp3) step (w1): **the exponent-pair sum of lang/PPDiv is the antidiagonal sum of
  lang/HeckePrime**:
    dp_wl   Σ_{x ∈ dp e} [x₁ + x₂ = e] h(x) = Σ_{y ∈ Wl e} h(y)
  from HeckePrime.count_Wl ([x₁ + x₂ = e] = Σ_{y ∈ Wl e} [y = x]), allk_Wl, and ConvMult.pick_dp.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ConvMult
import lang.HeckePrime

namespace DpWl

open FTAChain DetChain YMChain FiniteRecChain ConvMult HeckePrime

local notation "Z" => LibInt.intR

theorem dsymm (x y : Nat × Nat) : delta Z y (x.1, x.2) = delta Z x y := by
  cases decEq x y with
  | isTrue h =>
    have e1 : y = (x.1, x.2) := Prod.ext (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm
    rw [dpos e1, dpos h]
  | isFalse h =>
    have e1 : ¬ y = (x.1, x.2) := fun e' => h (Prod.ext (congrArg Prod.fst e').symm (congrArg Prod.snd e').symm)
    rw [dneg e1, dneg h]

theorem cnt (e : Nat) (x : Nat × Nat) :
    delta Z (x.1 + x.2) e = sumK Z (fun y => delta Z y (x.1, x.2)) (Wl e) := by
  cases Nat.decEq (x.1 + x.2) e with
  | isTrue hs => rw [dpos hs, count_Wl Z e x.1 x.2 hs]
  | isFalse hs =>
    rw [dneg hs, sumK_ext_all Z e (fun y => delta Z y (x.1, x.2)) (fun _ => (Z).zero)
      (fun y hy => dneg (show ¬ y = (x.1, x.2) from fun e' => hs (by rw [← hy, e'] <;> rfl)))
      (Wl e) (allk_Wl e), zsumR Z]

theorem dp_wl (h : Nat × Nat → Int) (e : Nat) :
    sumK Z (fun x => (Z).mul (delta Z (x.1 + x.2) e) (h x)) (dp e) = sumK Z h (Wl e) := by
  have step : ∀ x : Nat × Nat, (Z).mul (delta Z (x.1 + x.2) e) (h x)
      = sumK Z (fun y => (Z).mul (delta Z y (x.1, x.2)) (h x)) (Wl e) := fun x => by
    rw [cnt e x, sumK_mul]
  rw [sumK_ext Z _ _ step, sumK_swap]
  apply sumK_ext_all Z e _ _ _ (Wl e) (allk_Wl e)
  intro y hy
  have b1 : y.1 ≤ e := by rw [← hy]; exact Nat.le_add_right y.1 y.2
  have b2 : y.2 ≤ e := by rw [← hy]; exact Nat.le_add_left y.2 y.1
  rw [sumK_ext Z (fun x => (Z).mul (delta Z y (x.1, x.2)) (h x)) (fun x => (Z).mul (delta Z x y) (h x))
    (fun x => by rw [dsymm x y]), pick_dp h y e b1 b2]

end DpWl

#print axioms DpWl.dsymm
#print axioms DpWl.cnt
#print axioms DpWl.dp_wl

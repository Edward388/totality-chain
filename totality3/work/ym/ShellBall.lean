/-
  ym/ShellBall — T45, G13: the shell-count hypothesis of Lad5Cauchy.uniform_cauchy from ball sizes. If every added
  plaquette y lies in the ball of radius sh(y) + 1 around the observable (σ) and the degree is ≤ Dg, then
  #{y : sh y = k} ≤ (s(Dg+2))·(Dg+2)^k with s = #σ (ShellSum.shell_count + BallSize.ball_size). Lean 4 core only, no axioms.
-/
import ym.ShellSum
import ym.BallSize
import lib.Semi

namespace ShellBall

open YMChain Closure Factor Seeds Reach ShellSum BallSize InjCount

theorem hcnt_of_ball (σ : List Nat → Bool) (P : List (List Nat)) (Dg : Nat)
    (hdeg : ∀ p, memL p P → cnt (P.map (fun q => touch q p)) ≤ Dg)
    (sh : Nat → Nat) (ys : List Nat) (hnd : nodupL ys)
    (hb : ∀ y, memL y ys → nthB (ball σ P (sh y + 1)) y = true) :
    ∀ k, ccount sh k ys ≤ (cnt (P.map σ) * (Dg + 2)) * (Dg + 2) ^ k := by
  intro k
  have c := shell_count sh k (ball σ P (k + 1)) ys hnd (fun y hy e => by rw [← e]; exact hb y hy)
  have b := ball_size σ P Dg hdeg (k + 1)
  have e : cnt (P.map σ) * (Dg + 2) ^ (k + 1) = (cnt (P.map σ) * (Dg + 2)) * (Dg + 2) ^ k := by
    rw [Nat.pow_succ]; generalize (Dg + 2) ^ k = A; generalize cnt (P.map σ) = S; lib_nat
  rw [e] at b
  exact Nat.le_trans c b

end ShellBall

#print axioms ShellBall.hcnt_of_ball

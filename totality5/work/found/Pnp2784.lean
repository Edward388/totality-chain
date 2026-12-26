/-
  T330 piece 2784. found/Pnp2784 -- W53s attack (b2), step b2-7: a fan-in bound for separating lists.
  cntW_lin (Pnp2782) feeds cntW_fan (Pnp2780) with blocks of m = 10 (B + 1) inputs: if a period-6 list on
  m + j inputs, m (q + 1) <= m + j, has total nonzero coefficients below q (B + 1) on the q blocks after the first,
  some input with a zero keeps the count mod 2 and mod 3, so the list does not separate AND (sep_crt of Pnp2698).
  Hence every separating list has at least q (B + 1) nonzero coefficients there (sep_fan). With q + 1 = n / m this is
  a total fan-in of order n / 10 (any B); the open part of W53s is the case of few gates of large fan-in.
    * fan_wit, sep_fan.
  CIC dependence: none.
-/
import found.Pnp2782
namespace Found.Pnp2784
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)
open Found.Pnp2780 (gsum nz)

theorem fan_wit (B q j : Nat) (hq : 10 * (B + 1) * (q + 1) ≤ 10 * (B + 1) + j) (gs : List Gate) (hp : Per gs)
    (hF : gsum (fun g => nz g.1 (10 * (B + 1)) (10 * (B + 1) * q)) gs < q * (B + 1)) :
    Exists fun x : Nat -> Bool => Exists fun i => i < 10 * (B + 1) + j /\ x i = false /\
      md 2 (cnt (10 * (B + 1) + j) x gs) = md 2 (cnt (10 * (B + 1) + j) (fun _ => true) gs) /\
      md 3 (cnt (10 * (B + 1) + j) x gs) = md 3 (cnt (10 * (B + 1) + j) (fun _ => true) gs) :=
  Found.Pnp2780.cntW_fan (10 * (B + 1)) j B q (Found.Pnp2782.cntW_lin _ B (Nat.le_refl _)) hq gs hp hF

/-- **Separating lists have large total fan-in.** -/
theorem sep_fan (B q j : Nat) (hq : 10 * (B + 1) * (q + 1) ≤ 10 * (B + 1) + j) (gs : List Gate) (hp : Per gs)
    (hs : Sep (10 * (B + 1) + j) gs) :
    q * (B + 1) ≤ gsum (fun g => nz g.1 (10 * (B + 1)) (10 * (B + 1) * q)) gs := by
  cases Nat.lt_or_ge (gsum (fun g => nz g.1 (10 * (B + 1)) (10 * (B + 1) * q)) gs) (q * (B + 1)) with
  | inr h => exact h
  | inl h =>
    obtain ⟨x, i, hi, h0, h2, h3⟩ := fan_wit B q j hq gs hp h
    exact absurd hs (Found.Pnp2698.sep_crt _ gs x i hi h0 h2 h3)

end Found.Pnp2784

#print axioms Found.Pnp2784.fan_wit
#print axioms Found.Pnp2784.sep_fan

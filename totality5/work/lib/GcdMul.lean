/-
  lib/GcdMul.lean — T46 shared library, cycle 186: gcd(d j, d m) = d · gcd(j, m).

    gcd_eq_of        g ∣ a, g ∣ b, every common divisor divides g ⇒ fgcd a b = g   (b > 0)
    gcd_mul_left     d > 0, m > 0 ⇒ fgcd (d j) (d m) = d · fgcd j m
  (by Bézout d·gcd(j, m) = x(dj) + y(dm), so every common divisor divides it.)
  Lean 4 core only, no axioms.
-/
import lib.FastGcd
import lib.PrimePow

namespace LibGcdMul
open LibFastGcd LibGcd

theorem gcd_eq_of {a b g : Nat} (hb : 0 < b) (h1 : g ∣ a) (h2 : g ∣ b) (h3 : ∀ e, e ∣ a → e ∣ b → e ∣ g) : fgcd a b = g := by
  have hgp : 0 < g := LibPrimePow.pos_of_dvd hb h2
  exact Nat.le_antisymm (LibOrd.le_of_dvd' hgp (h3 _ (fgcd_dvd_left a b) (fgcd_dvd_right a b)))
    (LibOrd.le_of_dvd' (fgcd_pos hb) (dvd_fgcd h1 h2))

theorem gcd_mul_left {d j m : Nat} (hd : 0 < d) (hm : 0 < m) : fgcd (d * j) (d * m) = d * fgcd j m := by
  apply gcd_eq_of (LibOrd.pos_mul hd hm)
  · obtain ⟨c, hc⟩ := fgcd_dvd_left j m
    generalize fgcd j m = g at hc ⊢
    exact ⟨c, by rw [hc]; lib_nat⟩
  · obtain ⟨c, hc⟩ := fgcd_dvd_right j m
    generalize fgcd j m = g at hc ⊢
    exact ⟨c, by rw [hc]; lib_nat⟩
  · intro e he1 he2
    -- Bézout: g = x j + y m (integers), hence d g = x (d j) + y (d m)
    obtain ⟨g, g1, g2, g3, x, y, hxy⟩ := bezout j m
    have hg : fgcd j m = g := gcd_eq_of hm g1 g2 g3
    rw [hg]
    apply idv_nat
    obtain ⟨u, hu⟩ := he1
    obtain ⟨v, hv⟩ := he2
    refine ⟨x * Int.ofNat u + y * Int.ofNat v, ?_⟩
    have eu : Int.ofNat d * Int.ofNat j = Int.ofNat e * Int.ofNat u := by
      show Int.ofNat (d * j) = Int.ofNat (e * u); rw [hu]
    have ev : Int.ofNat d * Int.ofNat m = Int.ofNat e * Int.ofNat v := by
      show Int.ofNat (d * m) = Int.ofNat (e * v); rw [hv]
    show Int.ofNat (d * g) = Int.ofNat e * (x * Int.ofNat u + y * Int.ofNat v)
    rw [show Int.ofNat (d * g) = Int.ofNat d * Int.ofNat g from rfl, ← hxy]
    calc Int.ofNat d * (x * Int.ofNat j + y * Int.ofNat m)
        = x * (Int.ofNat d * Int.ofNat j) + y * (Int.ofNat d * Int.ofNat m) := by lib_int
      _ = x * (Int.ofNat e * Int.ofNat u) + y * (Int.ofNat e * Int.ofNat v) := by rw [eu, ev]
      _ = _ := by lib_int

example : fgcd (6 * 4) (6 * 10) = 6 * fgcd 4 10 := by decide

end LibGcdMul

#print axioms LibGcdMul.gcd_eq_of
#print axioms LibGcdMul.gcd_mul_left

/-
  lang/Euc5F23 — T49 (ℓ = 5, symbols step 15, u4): **primary primes above p ≡ 2, 3 (mod 5) have real square**.
  x^(p²) ≡ cj x (mod p) (lang/Euc5Frob2) gives π | cj π for π | p, and lang/Euc5F2.sq_of_dvd gives cj(π²) = π².
    dvd_cj_of, sq_exp, f23_sq
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc5F2
import lang.Euc5Frob2

namespace Euc5F23

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open Euc5Ev Euc5Cj Euc5PUnit Euc5F2
open Euc5Form Euc5Bal Euc5Gcd Euc5Fact Euc5Rat

/-- **x^(n+1) ≡ cj x (mod p) and π | p ⇒ π | cj π.** -/
theorem dvd_cj_of (j n : Nat) (π : Int × Int × Int × Int)
    (hc : cm (ring (j + 1)) (pw (Cyclo5.cyc5 LibInt.intR) π (n + 1)) = cm (ring (j + 1)) (cj π))
    (hdp : Dvd' π (zI (Int.ofNat (j + 1 + 1)))) : Dvd' π (cj π) := by
  have d0 := Euc5Frob.cast_sub j _ _ (congrArg Prod.fst hc)
  have d1 := Euc5Frob.cast_sub j _ _ (congrArg (fun t => t.2.1) hc)
  have d2 := Euc5Frob.cast_sub j _ _ (congrArg (fun t => t.2.2.1) hc)
  have d3 := Euc5Frob.cast_sub j _ _ (congrArg (fun t => t.2.2.2) hc)
  match d0, d1, d2, d3 with
  | ⟨c0, e0⟩, ⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3, e3⟩ =>
    have hw : pw (Cyclo5.cyc5 LibInt.intR) π (n + 1)
        = (Cyclo5.cyc5 LibInt.intR).add (cj π) ((Cyclo5.cyc5 LibInt.intR).mul (zI (Int.ofNat (j + 1 + 1))) (c0, c1, c2, c3)) := by
      rw [scal]
      exact Prod.ext (fix1 _ _ _ _ e0) (Prod.ext (fix1 _ _ _ _ e1) (Prod.ext (fix1 _ _ _ _ e2) (fix1 _ _ _ _ e3)))
    have e : cj π = (Cyclo5.cyc5 LibInt.intR).add (pw (Cyclo5.cyc5 LibInt.intR) π (n + 1))
        ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul (zI (Int.ofNat (j + 1 + 1))) (c0, c1, c2, c3))) := by
      rw [hw]; lib_ring
    rw [e]
    exact dvd_add _ _ _ (dvd_pw π n) (dvd_neg _ _ (dvd_mulr _ _ _ hdp))

theorem sq_exp (j : Nat) : (j + 1 + 1) * (j + 1 + 1) = (j * j + 4 * j + 3) + 1 := by lib_nat

/-- **u4 (f = 4 or residue degree via p ≡ 2, 3 mod 5): cj(π²) = π² for primary π | p, λ ∤ π.** -/
theorem f23_sq (j k : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : j + 1 + 1 = 5 * k + 2 ∨ j + 1 + 1 = 5 * k + 3)
    (π : Int × Int × Int × Int) (hI : Irr π) (hdp : Dvd' π (zI (Int.ofNat (j + 1 + 1))))
    (hP : PrimAlpha1.Prim 3 (lift π)) (hlam : (evD π).1 ≠ (ring 4).zero) :
    cj ((Cyclo5.cyc5 LibInt.intR).mul π π) = (Cyclo5.cyc5 LibInt.intR).mul π π := by
  have hc : cm (ring (j + 1)) (pw (Cyclo5.cyc5 LibInt.intR) π ((j * j + 4 * j + 3) + 1)) = cm (ring (j + 1)) (cj π) := by
    rw [← sq_exp j]
    exact match hp with
      | Or.inl h2 => Euc5Frob2.cm_frob2sq j k hpr h2 π
      | Or.inr h3 => Euc5Frob2.cm_frob3sq j k hpr h3 π
  exact sq_of_dvd π hI (dvd_cj_of j (j * j + 4 * j + 3) π hc hdp) hP hlam

end Euc5F23

#print axioms Euc5F23.dvd_cj_of
#print axioms Euc5F23.sq_exp
#print axioms Euc5F23.f23_sq

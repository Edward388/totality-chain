/-
  hodge/CosetWeight.lean — T41 cycle 1932 (goal G862c, step 3b): the coset deviation of each element of
  F_p ∪ {7p} is a weight times D_ρ = ρ − ⟨ρx₀⟩_14, where p·x₀ = 1 + 14i₀ and ρ + 14j₀ = p·y:
    y_mod    y ≡ ρ·x₀ (mod 14)
    f_ord    ordinary element 1 + 14k (p ∤ it):  omitR = 14S + p·(1·D_ρ)
    f_spec   special element p(x₀ + 6), given the residue identity ⟨ρ(x₀ + 6)⟩ − 7 = ⟨ρx₀⟩ − ρ:
             omitR = 14S + p·(−(p − 1)·D_ρ)
    f_half   7p, given ⟨7ρ⟩ = 7:  omitR = 14S + p·0
    tab      the residue identities hold for x₀ mod 14 ∈ {3, 5} and ρ ∈ {1, 3, 5, 9, 11, 13}   (rfl)

  Lean 4 core plus hodge/CosetDev; no axioms.
-/
import hodge.CosetDev

namespace CosetWeight
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp CosetAvg CosetDev

theorem y_mod (p ρ j0 y i0 x0 : Nat) (ht : ρ + 14 * j0 = p * y) (hx : 1 + 14 * i0 = p * x0) :
    y % 14 = (ρ * x0) % 14 := by
  have e1 : y * (p * x0) = y + (y * i0) * 14 := by rw [← hx]; lib_nat
  have e2 : y * (p * x0) = ρ * x0 + (j0 * x0) * 14 := by
    calc y * (p * x0) = (p * y) * x0 := by lib_nat
      _ = (ρ + 14 * j0) * x0 := by rw [ht]
      _ = _ := by lib_nat
  have a := add_mul_mod' y 14 (Nat.succ_pos 13) (y * i0)
  have b := add_mul_mod' (ρ * x0) 14 (Nat.succ_pos 13) (j0 * x0)
  rw [← e1, e2, b] at a
  exact a.symm

theorem ord_mod (r k : Nat) : (r * (1 + 14 * k)) % 14 = r % 14 := by
  rw [show r * (1 + 14 * k) = r + (r * k) * 14 by lib_nat]
  exact add_mul_mod' r 14 (Nat.succ_pos 13) (r * k)

theorem f_ord (p ρ j0 y i0 x0 k : Nat) (hρ : ρ < 14) (hi : j0 < p) (ht : ρ + 14 * j0 = p * y)
    (hx : 1 + 14 * i0 = p * x0) (hk : Nat.gcd (1 + 14 * k) p = 1) :
    (omitR p ρ j0 (1 + 14 * k) : Int)
      = 14 * (sumF (fun i => i) p : Nat) + (p : Int) * (1 * ((ρ : Int) - ((ρ * x0) % 14 : Nat))) := by
  rw [dev_unit p ρ j0 y (1 + 14 * k) hi ht hk, ord_mod ρ k, ord_mod y k, mod_lt' ρ 14 hρ,
    y_mod p ρ j0 y i0 x0 ht hx]
  generalize (((ρ * x0) % 14 : Nat) : Int) = R
  lib_int

theorem f_spec (p ρ j0 x0 : Nat) (hi : j0 < p)
    (hT : (((ρ * (x0 + 6)) % 14 : Nat) : Int) - 7 = (((ρ * x0) % 14 : Nat) : Int) - ρ) :
    (omitR p ρ j0 (p * (x0 + 6)) : Int)
      = 14 * (sumF (fun i => i) p : Nat) + (p : Int) * (-((p : Int) - 1) * ((ρ : Int) - ((ρ * x0) % 14 : Nat))) := by
  rw [dev_div p ρ j0 (x0 + 6) hi, hT]
  generalize (((ρ * x0) % 14 : Nat) : Int) = R
  lib_int

theorem f_half (p ρ j0 : Nat) (hi : j0 < p) (hT : (ρ * 7) % 14 = 7) :
    (omitR p ρ j0 (p * 7) : Int) = 14 * (sumF (fun i => i) p : Nat) + (p : Int) * 0 := by
  rw [dev_div p ρ j0 7 hi, hT]
  show _ = _ + (p : Int) * 0
  have : ((7 : Nat) : Int) - 7 = 0 := rfl
  rw [this]
  lib_int

/-- the residue tables (u = x₀ mod 14) -/
def specOK (u ρ : Nat) : Bool := Int.decEq ((((ρ * (u + 6)) % 14 : Nat) : Int) - 7) ((((ρ * u) % 14 : Nat) : Int) - ρ) |>.decide

theorem tab_spec : [3, 5].all (fun u => [1, 3, 5, 9, 11, 13].all (fun ρ => specOK u ρ)) = true := rfl
theorem tab_half : [1, 3, 5, 9, 11, 13].all (fun ρ => Nat.beq ((ρ * 7) % 14) 7) = true := rfl

end CosetWeight

#print axioms CosetWeight.y_mod
#print axioms CosetWeight.ord_mod
#print axioms CosetWeight.f_ord
#print axioms CosetWeight.f_spec
#print axioms CosetWeight.f_half
#print axioms CosetWeight.tab_spec
#print axioms CosetWeight.tab_half

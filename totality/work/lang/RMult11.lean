/-
  lang/RMult11 — T51 / G4 (b1) at all n, glue for σ = R * C: **the element count R is multiplicative** in the form of
  lang/ConvMult (Mult), after setting it to 0 on multiples of 11:
    Rg n = 0 if 11 ∣ n, else the first coordinate of cw11 (fun _ => 1) n (the number of primary α ∈ ℤ[θ] of norm n),
    snd_zero    cw11 (fun _ => 1) n has second coordinate 0,
    nz11        a, b < 11 nonzero ⇒ a b ≢ 0 (mod 11)   (121 concrete cases),
    no11        n ≢ 0 (mod 11) ⇒ n ≠ 11 k for every integer k,
    rg_mult     Mult Rg (from lang/HeckeMult11.hecke_mult11 with the trivial weight).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.HeckeMult11
import lang.ConvMult

namespace RMult11

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain HeckeMult11 ZMod DivSplit ConvMult

local notation "𝕆" => Ring11.ring11 LibInt.intR
local notation "Z" => LibInt.intR

def one11 (_ : Int × Int) : Int × Int := (𝕆).one

theorem one11_mul (α β : Int × Int) : one11 ((𝕆).mul α β) = (𝕆).mul (one11 α) (one11 β) := by
  show (𝕆).one = (𝕆).mul (𝕆).one (𝕆).one
  lib_ring

theorem snd_list (n : Nat) : ∀ l : List (Int × Int),
    (sumK (𝕆) (fun z => (𝕆).mul (I11 n z) (one11 z)) l).2 = (Z).zero
  | [] => rfl
  | a :: l => by
    show (Z).add ((𝕆).mul (I11 n a) (𝕆).one).2 (sumK (𝕆) (fun z => (𝕆).mul (I11 n z) (one11 z)) l).2 = (Z).zero
    rw [snd_list n l]
    exact Decidable.byCases (p := PD11 n a)
      (fun h => by
        rw [I11_pos n a h, show (𝕆).mul (𝕆).one (𝕆).one = (𝕆).one by lib_ring] <;> rfl)
      (fun h => by
        rw [I11_neg n a h, show (𝕆).mul (𝕆).zero (𝕆).one = (𝕆).zero by lib_ring] <;> rfl)

theorem snd_zero (n : Nat) : (cw11 one11 n).2 = (Z).zero := snd_list n _

theorem fst_mul (x y : Int) : ((𝕆).mul (x, (Z).zero) (y, (Z).zero)).1 = (Z).mul x y := by
  show (Z).add ((Z).mul x y) ((Z).neg ((Z).add ((Z).add ((Z).mul (Z).zero (Z).zero) ((Z).mul (Z).zero (Z).zero)) ((Z).mul (Z).zero (Z).zero))) = (Z).mul x y
  lib_ring

theorem zmul : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => zmul n

theorem lt11 (x : Nat) : ¬ x + 11 < 11 := fun h =>
  Nat.lt_irrefl 11 (Nat.lt_of_le_of_lt (Nat.le_add_left 11 x) h)

/-- axiom-free replacement for Nat.succ_ne_zero (which pulls propext). -/
theorem sne (n : Nat) : n + 1 ≠ 0 := fun h => Nat.noConfusion h

theorem nz11_row1 : ∀ y : Nat, y < 11 → y ≠ 0 → md 10 (1 * y) ≠ 0
  | 0, _, h => absurd rfl h
  | 1, _, _ => sne _
  | 2, _, _ => sne _
  | 3, _, _ => sne _
  | 4, _, _ => sne _
  | 5, _, _ => sne _
  | 6, _, _ => sne _
  | 7, _, _ => sne _
  | 8, _, _ => sne _
  | 9, _, _ => sne _
  | 10, _, _ => sne _
  | y + 11, hy, _ => absurd hy (lt11 y)

theorem nz11_row2 : ∀ y : Nat, y < 11 → y ≠ 0 → md 10 (2 * y) ≠ 0
  | 0, _, h => absurd rfl h
  | 1, _, _ => sne _
  | 2, _, _ => sne _
  | 3, _, _ => sne _
  | 4, _, _ => sne _
  | 5, _, _ => sne _
  | 6, _, _ => sne _
  | 7, _, _ => sne _
  | 8, _, _ => sne _
  | 9, _, _ => sne _
  | 10, _, _ => sne _
  | y + 11, hy, _ => absurd hy (lt11 y)

theorem nz11_row3 : ∀ y : Nat, y < 11 → y ≠ 0 → md 10 (3 * y) ≠ 0
  | 0, _, h => absurd rfl h
  | 1, _, _ => sne _
  | 2, _, _ => sne _
  | 3, _, _ => sne _
  | 4, _, _ => sne _
  | 5, _, _ => sne _
  | 6, _, _ => sne _
  | 7, _, _ => sne _
  | 8, _, _ => sne _
  | 9, _, _ => sne _
  | 10, _, _ => sne _
  | y + 11, hy, _ => absurd hy (lt11 y)

theorem nz11_row4 : ∀ y : Nat, y < 11 → y ≠ 0 → md 10 (4 * y) ≠ 0
  | 0, _, h => absurd rfl h
  | 1, _, _ => sne _
  | 2, _, _ => sne _
  | 3, _, _ => sne _
  | 4, _, _ => sne _
  | 5, _, _ => sne _
  | 6, _, _ => sne _
  | 7, _, _ => sne _
  | 8, _, _ => sne _
  | 9, _, _ => sne _
  | 10, _, _ => sne _
  | y + 11, hy, _ => absurd hy (lt11 y)

theorem nz11_row5 : ∀ y : Nat, y < 11 → y ≠ 0 → md 10 (5 * y) ≠ 0
  | 0, _, h => absurd rfl h
  | 1, _, _ => sne _
  | 2, _, _ => sne _
  | 3, _, _ => sne _
  | 4, _, _ => sne _
  | 5, _, _ => sne _
  | 6, _, _ => sne _
  | 7, _, _ => sne _
  | 8, _, _ => sne _
  | 9, _, _ => sne _
  | 10, _, _ => sne _
  | y + 11, hy, _ => absurd hy (lt11 y)

theorem nz11_row6 : ∀ y : Nat, y < 11 → y ≠ 0 → md 10 (6 * y) ≠ 0
  | 0, _, h => absurd rfl h
  | 1, _, _ => sne _
  | 2, _, _ => sne _
  | 3, _, _ => sne _
  | 4, _, _ => sne _
  | 5, _, _ => sne _
  | 6, _, _ => sne _
  | 7, _, _ => sne _
  | 8, _, _ => sne _
  | 9, _, _ => sne _
  | 10, _, _ => sne _
  | y + 11, hy, _ => absurd hy (lt11 y)

theorem nz11_row7 : ∀ y : Nat, y < 11 → y ≠ 0 → md 10 (7 * y) ≠ 0
  | 0, _, h => absurd rfl h
  | 1, _, _ => sne _
  | 2, _, _ => sne _
  | 3, _, _ => sne _
  | 4, _, _ => sne _
  | 5, _, _ => sne _
  | 6, _, _ => sne _
  | 7, _, _ => sne _
  | 8, _, _ => sne _
  | 9, _, _ => sne _
  | 10, _, _ => sne _
  | y + 11, hy, _ => absurd hy (lt11 y)

theorem nz11_row8 : ∀ y : Nat, y < 11 → y ≠ 0 → md 10 (8 * y) ≠ 0
  | 0, _, h => absurd rfl h
  | 1, _, _ => sne _
  | 2, _, _ => sne _
  | 3, _, _ => sne _
  | 4, _, _ => sne _
  | 5, _, _ => sne _
  | 6, _, _ => sne _
  | 7, _, _ => sne _
  | 8, _, _ => sne _
  | 9, _, _ => sne _
  | 10, _, _ => sne _
  | y + 11, hy, _ => absurd hy (lt11 y)

theorem nz11_row9 : ∀ y : Nat, y < 11 → y ≠ 0 → md 10 (9 * y) ≠ 0
  | 0, _, h => absurd rfl h
  | 1, _, _ => sne _
  | 2, _, _ => sne _
  | 3, _, _ => sne _
  | 4, _, _ => sne _
  | 5, _, _ => sne _
  | 6, _, _ => sne _
  | 7, _, _ => sne _
  | 8, _, _ => sne _
  | 9, _, _ => sne _
  | 10, _, _ => sne _
  | y + 11, hy, _ => absurd hy (lt11 y)

theorem nz11_row10 : ∀ y : Nat, y < 11 → y ≠ 0 → md 10 (10 * y) ≠ 0
  | 0, _, h => absurd rfl h
  | 1, _, _ => sne _
  | 2, _, _ => sne _
  | 3, _, _ => sne _
  | 4, _, _ => sne _
  | 5, _, _ => sne _
  | 6, _, _ => sne _
  | 7, _, _ => sne _
  | 8, _, _ => sne _
  | 9, _, _ => sne _
  | 10, _, _ => sne _
  | y + 11, hy, _ => absurd hy (lt11 y)

theorem nz11 : ∀ x y : Nat, x < 11 → y < 11 → x ≠ 0 → y ≠ 0 → md 10 (x * y) ≠ 0
  | 0, _, _, _, h, _ => absurd rfl h
  | 1, y, _, hy, _, hy0 => nz11_row1 y hy hy0
  | 2, y, _, hy, _, hy0 => nz11_row2 y hy hy0
  | 3, y, _, hy, _, hy0 => nz11_row3 y hy hy0
  | 4, y, _, hy, _, hy0 => nz11_row4 y hy hy0
  | 5, y, _, hy, _, hy0 => nz11_row5 y hy hy0
  | 6, y, _, hy, _, hy0 => nz11_row6 y hy hy0
  | 7, y, _, hy, _, hy0 => nz11_row7 y hy hy0
  | 8, y, _, hy, _, hy0 => nz11_row8 y hy hy0
  | 9, y, _, hy, _, hy0 => nz11_row9 y hy hy0
  | 10, y, _, hy, _, hy0 => nz11_row10 y hy hy0
  | x + 11, _, hx, _, _, _ => absurd hx (lt11 x)

theorem md11_mul (j : Nat) : md 10 (11 * j) = 0 := by
  rw [md_mul2]
  show md 10 (0 * md 10 j) = 0
  rw [zmul] <;> rfl

theorem no11 (a : Nat) (h : md 10 a ≠ 0) (k : Int) : Int.ofNat a ≠ 11 * k := fun e => by
  cases k with
  | ofNat j =>
    apply h
    have ha : a = 11 * j := Int.ofNat.inj (e.trans rfl)
    rw [ha]
    exact md11_mul j
  | negSucc j => exact Int.noConfusion (e.trans (rfl : (11 : Int) * Int.negSucc j = Int.negSucc (11 * j + 10)))

def Rg (n : Nat) : Int := if md 10 n = 0 then (Z).zero else (cw11 one11 n).1

theorem rg_zero (n : Nat) (h : md 10 n = 0) : Rg n = (Z).zero := ite_pos' _ _ h
theorem rg_ne (n : Nat) (h : ¬ md 10 n = 0) : Rg n = (cw11 one11 n).1 := ite_neg' _ _ h

theorem pair_eq (n : Nat) : cw11 one11 n = ((cw11 one11 n).1, (Z).zero) := Prod.ext rfl (snd_zero n)

theorem rg_mult : Mult Rg := fun a b ha hb hc => by
  cases Nat.decEq (md 10 a) 0 with
  | isTrue h =>
    have hab : md 10 (a * b) = 0 := by
      rw [md_mul2, h, zmul] <;> rfl
    rw [rg_zero _ hab, rg_zero _ h]
    lib_ring
  | isFalse h =>
    cases Nat.decEq (md 10 b) 0 with
    | isTrue h' =>
      have hab : md 10 (a * b) = 0 := by
        rw [md_mul2, h'] <;> rfl
      rw [rg_zero _ hab, rg_zero _ h']
      lib_ring
    | isFalse h' =>
      have hab : ¬ md 10 (a * b) = 0 := by
        rw [md_mul2]
        exact nz11 _ _ (md_lt 10 a) (md_lt 10 b) h h'
      rw [rg_ne _ hab, rg_ne _ h, rg_ne _ h']
      cases a with
      | zero => exact absurd ha (Nat.lt_irrefl 0)
      | succ m =>
        cases b with
        | zero => exact absurd hb (Nat.lt_irrefl 0)
        | succ n =>
          obtain ⟨s, t, hst⟩ := coprime_bezout hc
          have e1 := congrArg Prod.fst (hecke_mult11 one11 one11_mul m n s t hst (no11 _ h) (no11 _ h'))
          rw [pair_eq (m + 1), pair_eq (n + 1)] at e1
          exact e1.trans (fst_mul _ _)

end RMult11

#print axioms RMult11.one11_mul
#print axioms RMult11.snd_list
#print axioms RMult11.snd_zero
#print axioms RMult11.fst_mul
#print axioms RMult11.zmul
#print axioms RMult11.lt11
#print axioms RMult11.sne
#print axioms RMult11.nz11_row1
#print axioms RMult11.nz11_row2
#print axioms RMult11.nz11_row3
#print axioms RMult11.nz11_row4
#print axioms RMult11.nz11_row5
#print axioms RMult11.nz11_row6
#print axioms RMult11.nz11_row7
#print axioms RMult11.nz11_row8
#print axioms RMult11.nz11_row9
#print axioms RMult11.nz11_row10
#print axioms RMult11.nz11
#print axioms RMult11.md11_mul
#print axioms RMult11.no11
#print axioms RMult11.rg_zero
#print axioms RMult11.rg_ne
#print axioms RMult11.pair_eq
#print axioms RMult11.rg_mult

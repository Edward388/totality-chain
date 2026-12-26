/-
  T330 piece 2924. found/Pnp2924 -- cell 3, step C2e-4b: comparison and addition of two words of one width.
  For words A, B of width W + 1 with val A, val B < 2 ^ W: the sum addBits true A (notL B) is L0 ++ [c] with
  c = not [val B <= val A] (cmp_msb), so the top bit of the turned-over sum compares; and when val A + val B < 2 ^ (W + 1)
  the plain sum addBits false A B has value val A + val B (add_fit). These are the two arithmetic facts behind each
  level of the register program for satF (Pnp2923).
    * cmp_msb, add_fit.
  CIC dependence: none.
-/
import found.Pnp2919
import lib.Semi
namespace Found.Pnp2924
set_option autoImplicit false
open Found.Pnp20 (revApp)
open Found.Pnp2872 (addBits)
open Found.Pnp2873 (bv val cOut add_val add_exact pow_succ2)
open Found.Pnp2917 (notL len_notL len_add val_lt sub_core sub_cout sub_val)
open Found.Pnp2919 (val_snoc split_last)

/-- **the top bit of A + notL B + 1 is not [B <= A].** -/
theorem cmp_msb (W : Nat) (A B : List Bool) (hA : A.length = W + 1) (hB : B.length = W + 1)
    (ha : val A < 2 ^ W) (hb : val B < 2 ^ W) :
    Exists fun L0 : List Bool => Exists fun c : Bool =>
      addBits true A (notL B) = L0 ++ [c] /\ L0.length = W /\ c = !(Nat.ble (val B) (val A)) := by
  have hl : A.length = (notL B).length := by rw [len_notL, hA, hB]
  have hS : (addBits true A (notL B)).length = W + 1 := (len_add true A (notL B) hl).trans hA
  have ⟨L0, c, e, h0⟩ := split_last W _ hS
  have hAB : A.length = B.length := hA.trans hB.symm
  have hv0 := val_snoc c L0
  rw [← e, h0] at hv0
  have hL0 := val_lt L0
  rw [h0] at hL0
  refine ⟨L0, c, e, h0, ?_⟩
  cases hc : Nat.ble (val B) (val A) with
  | true =>
    have e1 := sub_val A B hAB (Nat.le_of_ble_eq_true hc)
    cases c with
    | false => rfl
    | true =>
      rw [hv0] at e1
      have h1 : val L0 + 2 ^ W * 1 + val B = val A := e1
      have h2 : 2 ^ W <= val L0 + 2 ^ W * 1 + val B := by
        rw [Nat.mul_one]
        have e2 : val L0 + 2 ^ W + val B = 2 ^ W + (val L0 + val B) := by
          generalize val L0 = a
          generalize val B = b
          generalize 2 ^ W = p
          lib_nat
        rw [e2]
        exact Nat.le_add_right _ _
      rw [h1] at h2
      exact absurd (Nat.lt_of_le_of_lt h2 ha) (Nat.lt_irrefl _)
  | false =>
    have e1 := sub_core A B hAB
    rw [sub_cout A B hAB, hc, hA] at e1
    cases c with
    | true => rfl
    | false =>
      rw [hv0] at e1
      have h1 : val L0 + 2 ^ W * 0 + 2 ^ (W + 1) * 0 + val B = val A + 2 ^ (W + 1) := e1
      rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero, pow_succ2] at h1
      have h2 : val L0 + val B < 2 ^ W + 2 ^ W := Nat.add_lt_add hL0 hb
      have h3 : 2 ^ W + 2 ^ W <= val A + 2 * 2 ^ W := by
        rw [Nat.two_mul]; exact Nat.le_add_left _ _
      rw [h1] at h2
      exact absurd (Nat.lt_of_lt_of_le h2 h3) (Nat.lt_irrefl _)

/-- **a sum that fits in W + 1 bits is exact.** -/
theorem add_fit (A B : List Bool) (hl : A.length = B.length) (hs : val A + val B < 2 ^ A.length) :
    val (addBits false A B) = val A + val B := by
  have e := add_val A B false hl
  cases hc : cOut false A B with
  | false =>
    have := add_exact A B false hl hc
    rw [this]
    rfl
  | true =>
    rw [hc] at e
    have h1 : 2 ^ A.length <= val (addBits false A B) + 2 ^ A.length * bv true := by
      show 2 ^ A.length <= _ + 2 ^ A.length * 1
      rw [Nat.mul_one]; exact Nat.le_add_left _ _
    rw [e] at h1
    have h2 : val A + val B + bv false = val A + val B := rfl
    rw [h2] at h1
    exact absurd (Nat.lt_of_le_of_lt h1 hs) (Nat.lt_irrefl _)

end Found.Pnp2924

#print axioms Found.Pnp2924.cmp_msb
#print axioms Found.Pnp2924.add_fit

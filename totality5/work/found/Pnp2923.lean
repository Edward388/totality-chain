/-
  T330 piece 2923. found/Pnp2923 -- cell 3, step C2e-4a: the balanced residues with no signs.
  nest Ms y applies bmod with the moduli of Ms, innermost last. With all moduli >= 1, keep z = y + P (P the
  modulus just inside, 0 at the bottom): one level M = M' + 1 is e = md M (z + P M'), z' = e + M when 2 e <= M and
  z' = e otherwise (lvl, bmod_off). So zS Ms c = nest Ms c + offs Ms (nest_z) is computed with md, additions and
  comparisons on natural numbers only, and majZ S (nest Ms c) = not [2 zS Ms c <= S + 2 offs Ms] (maj_z). This is
  the arithmetic the register program for satF performs (PNP_MAP 'C2e revised design').
    * lvl, offs, zS, AllPos, emd_off, bmod_off, nest_z, le_cancel_r, ble_add, maj_off, maj_z.
  CIC dependence: none.
-/
import lib.acc.AccBMod
import lib.acc.AccDepthSeed
import lib.acc.AccTopMaj
import lib.IntRing
import lib.Semi
namespace Found.Pnp2923
set_option autoImplicit false
open LibAccBMod (emd bmod emd_add_mul)
open LibAccDepthSeed (nest)
open LibAccTopMaj (majZ)

/-- one level: modulus M, inner offset P, value z. -/
def lvl (M P z : Nat) : Nat :=
  cond (Nat.ble (2 * LibMod.md M (z + P * (M - 1))) M) (LibMod.md M (z + P * (M - 1)) + M)
    (LibMod.md M (z + P * (M - 1)))

/-- the offset after the moduli Ms (the outermost one, 0 for none). -/
def offs : List Nat -> Nat
  | [] => 0
  | M :: _ => M

/-- the shifted value. -/
def zS : List Nat -> Nat -> Nat
  | [], c => c
  | M :: Ms, c => lvl M (offs Ms) (zS Ms c)

def AllPos : List Nat -> Prop
  | [] => True
  | M :: Ms => 0 < M /\ AllPos Ms

theorem emd_off (M' P z : Nat) (y : Int) (h : Int.ofNat z = y + Int.ofNat P) :
    emd (M' + 1) y = LibMod.md (M' + 1) (z + P * M') := by
  have hm : 0 < M' + 1 := Nat.succ_pos M'
  have e : y + Int.ofNat (M' + 1) * Int.ofNat P = Int.ofNat (z + P * M') := by
    show y + Int.ofNat (M' + 1) * Int.ofNat P = Int.ofNat z + Int.ofNat P * Int.ofNat M'
    rw [h]
    show y + (Int.ofNat M' + 1) * Int.ofNat P = y + Int.ofNat P + Int.ofNat P * Int.ofNat M'
    generalize Int.ofNat M' = a
    generalize Int.ofNat P = b
    lib_int
  rw [← emd_add_mul hm y (Int.ofNat P), e]
  rfl

/-- **one level of nest, shifted by the modulus.** -/
theorem bmod_off (M P z : Nat) (hM : 0 < M) (y : Int) (h : Int.ofNat z = y + Int.ofNat P) :
    Int.ofNat (lvl M P z) = bmod M y + Int.ofNat M := by
  cases M with
  | zero => exact absurd hM (Nat.lt_irrefl 0)
  | succ M' =>
    have he := emd_off M' P z y h
    show Int.ofNat (cond (Nat.ble (2 * LibMod.md (M' + 1) (z + P * M')) (M' + 1))
      (LibMod.md (M' + 1) (z + P * M') + (M' + 1)) (LibMod.md (M' + 1) (z + P * M'))) =
      (match Nat.ble (2 * emd (M' + 1) y) (M' + 1) with
        | true => Int.ofNat (emd (M' + 1) y)
        | false => Int.ofNat (emd (M' + 1) y) - Int.ofNat (M' + 1)) + Int.ofNat (M' + 1)
    rw [he]
    cases Nat.ble (2 * LibMod.md (M' + 1) (z + P * M')) (M' + 1) with
    | true => rfl
    | false =>
      show Int.ofNat (LibMod.md (M' + 1) (z + P * M')) =
        Int.ofNat (LibMod.md (M' + 1) (z + P * M')) - Int.ofNat (M' + 1) + Int.ofNat (M' + 1)
      generalize Int.ofNat (LibMod.md (M' + 1) (z + P * M')) = a
      generalize Int.ofNat (M' + 1) = b
      lib_int

/-- **zS is nest shifted by the outermost modulus.** -/
theorem nest_z (c : Nat) : forall (Ms : List Nat), AllPos Ms ->
    Int.ofNat (zS Ms c) = nest Ms (Int.ofNat c) + Int.ofNat (offs Ms)
  | [], _ => by
    show Int.ofNat c = Int.ofNat c + 0
    lib_int
  | M :: Ms, h => by
    show Int.ofNat (lvl M (offs Ms) (zS Ms c)) = LibAccBMod.bmod M (nest Ms (Int.ofNat c)) + Int.ofNat M
    exact bmod_off M (offs Ms) (zS Ms c) h.1 _ (nest_z c Ms h.2)

theorem le_cancel_r {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  have ⟨k, hk⟩ := Nat.le.dest h
  have e : (a + k) + c = b + c := by
    rw [← hk]
    generalize a = x
    generalize b = y
    lib_nat
  exact Nat.le.intro (LibAccBMod.add_cancel_r e)

theorem ble_add (a b P : Nat) : Nat.ble (2 * (a + P)) (b + 2 * P) = Nat.ble (2 * a) b := by
  have e : 2 * (a + P) = 2 * a + 2 * P := Nat.left_distrib 2 a P
  rw [e]
  cases h : Nat.ble (2 * a) b with
  | true => exact Nat.ble_eq_true_of_le (Nat.add_le_add_right (Nat.le_of_ble_eq_true h) _)
  | false =>
    cases h2 : Nat.ble (2 * a + 2 * P) (b + 2 * P) with
    | false => rfl
    | true =>
      have := le_cancel_r (Nat.le_of_ble_eq_true h2)
      rw [Nat.ble_eq_true_of_le this] at h
      exact Bool.noConfusion h

/-- **the majority test on the shifted value.** -/
theorem maj_off (S P z : Nat) (y : Int) (h : Int.ofNat z = y + Int.ofNat P) :
    majZ S y = !(Nat.ble (2 * z) (S + 2 * P)) := by
  cases y with
  | ofNat n =>
    have hz : z = n + P := Int.ofNat.inj h
    rw [hz, ble_add]
    rfl
  | negSucc k =>
    have hz : z + (k + 1) = P := by
      have e : Int.ofNat (z + (k + 1)) = Int.ofNat P := by
        show Int.ofNat z + Int.ofNat (k + 1) = Int.ofNat P
        rw [h]
        show Int.negSucc k + Int.ofNat P + Int.ofNat (k + 1) = Int.ofNat P
        generalize Int.ofNat P = q
        show Int.negSucc k + q + (Int.ofNat k + 1) = q
        have : Int.negSucc k = -(Int.ofNat k + 1) := rfl
        rw [this]
        generalize Int.ofNat k = a
        lib_int
      exact Int.ofNat.inj e
    have hle : 2 * z <= S + 2 * P := by
      have h1 : z <= P := hz ▸ Nat.le_add_right z (k + 1)
      exact Nat.le_trans (Nat.mul_le_mul_left 2 h1) (Nat.le_add_left _ _)
    rw [Nat.ble_eq_true_of_le hle]
    rfl

/-- **majZ of nest with no signs.** -/
theorem maj_z (S c : Nat) (Ms : List Nat) (h : AllPos Ms) :
    majZ S (nest Ms (Int.ofNat c)) = !(Nat.ble (2 * zS Ms c) (S + 2 * offs Ms)) :=
  maj_off S (offs Ms) (zS Ms c) _ (nest_z c Ms h)

end Found.Pnp2923

#print axioms Found.Pnp2923.emd_off
#print axioms Found.Pnp2923.bmod_off
#print axioms Found.Pnp2923.nest_z
#print axioms Found.Pnp2923.le_cancel_r
#print axioms Found.Pnp2923.ble_add
#print axioms Found.Pnp2923.maj_off
#print axioms Found.Pnp2923.maj_z

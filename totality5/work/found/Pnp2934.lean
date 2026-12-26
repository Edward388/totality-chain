/-
  T330 piece 2934. found/Pnp2934 -- cell 3, step C3-1: the level words from the moduli.
  levsOf W p Ms builds the level list of the level loop (Pnp2928) from the moduli Ms (innermost first): the level for
  M with inner modulus p holds the W + 1 bit words of M, p (M - 1) and H + 1, H = M / 2. Fits W p Ms asks that every
  modulus is positive, M + M <= 2^W and p (M - 1) < 2^W. good_levs: under Fits the list satisfies GoodAll (the
  conditions of lp_run); ms_levs: its moduli are Ms. Words are the halving words bitsW of AccFieldBits.
    * val_valW, wd, len_wd, val_wd, half_le, Fits, levsOf, good_levs, ms_levs.
  CIC dependence: none.
-/
import found.Pnp2928
import lib.acc.AccFieldBits
import lib.Semi
namespace Found.Pnp2934
set_option autoImplicit false
open Found.Pnp2873 (val bv)
open Found.Pnp2928 (Lev Good GoodAll msOf)

theorem val_valW : forall (l : List Bool), val l = LibAccFieldBits.valW l
  | [] => rfl
  | true :: l => by
    show 1 + 2 * val l = 1 + 2 * LibAccFieldBits.valW l
    rw [val_valW l]
  | false :: l => by
    show 0 + 2 * val l = 0 + 2 * LibAccFieldBits.valW l
    rw [val_valW l]

theorem pow_le_succ (W : Nat) : 2 ^ W <= 2 ^ (W + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.le_add_right _ _

/-- the word of W + 1 bits of v. -/
def wd (W v : Nat) : List Bool := LibAccFieldBits.bitsW (W + 1) v

theorem len_wd (W v : Nat) : (wd W v).length = W + 1 := LibAccFieldBits.len_bits (W + 1) v

theorem val_wd (W v : Nat) (h : v < 2 ^ W) : val (wd W v) = v := by
  rw [val_valW]
  exact LibAccFieldBits.val_bits (W + 1) v (Nat.lt_of_lt_of_le h (pow_le_succ W))

/-- H = M / 2 has 2 H <= M < 2 H + 2. -/
theorem half_le (M : Nat) : 2 * LibMod.dv 2 M <= M /\ M < 2 * LibMod.dv 2 M + 2 := by
  have s := LibMod.spec 2 M
  have hm : LibMod.md 2 M < 2 := LibMod.md_lt (Nat.zero_lt_succ 1) M
  refine ⟨?_, ?_⟩
  · have h : 2 * LibMod.dv 2 M <= 2 * LibMod.dv 2 M + LibMod.md 2 M := Nat.le_add_right _ _
    rw [← s] at h
    exact h
  · have h : 2 * LibMod.dv 2 M + LibMod.md 2 M < 2 * LibMod.dv 2 M + 2 := Nat.add_lt_add_left hm _
    rw [← s] at h
    exact h

/-- the size conditions on the moduli. -/
def Fits (W : Nat) : Nat -> List Nat -> Prop
  | _, [] => True
  | p, M :: Ms => 0 < M /\ M + M <= 2 ^ W /\ p * (M - 1) < 2 ^ W /\ Fits W M Ms

/-- the level list, innermost first. -/
def levsOf (W : Nat) : Nat -> List Nat -> List Lev
  | _, [] => []
  | p, M :: Ms => (wd W M, wd W (p * (M - 1)), wd W (LibMod.dv 2 M + 1)) :: levsOf W M Ms

theorem m_lt (W M : Nat) (h0 : 0 < M) (h : M + M <= 2 ^ W) : M < 2 ^ W :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h0) h

theorem h1_le (M : Nat) (h0 : 0 < M) : LibMod.dv 2 M + 1 <= M := by
  have ⟨a, _⟩ := half_le M
  have e : M = M - 1 + 1 := (Nat.succ_pred_eq_of_pos h0).symm
  cases hd : LibMod.dv 2 M with
  | zero => exact h0
  | succ d =>
    rw [hd] at a
    have : 2 * (d + 1) = d + 1 + (d + 1) := Nat.two_mul (d + 1)
    rw [this] at a
    exact Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le d)) (d + 1)) a

/-- **The level list satisfies the conditions of the level loop.** -/
theorem good_levs (W : Nat) : forall (p : Nat) (Ms : List Nat), Fits W p Ms -> GoodAll W p (levsOf W p Ms)
  | _, [], _ => True.intro
  | p, M :: Ms, ⟨h0, h2, hp, hr⟩ => by
    have hM : M < 2 ^ W := m_lt W M h0 h2
    have hH : LibMod.dv 2 M + 1 < 2 ^ W := Nat.lt_of_le_of_lt (h1_le M h0) hM
    have ⟨a, b⟩ := half_le M
    refine ⟨⟨len_wd W M, ?_, ?_, len_wd W _, ?_, ?_, len_wd W _, ?_, LibMod.dv 2 M, ?_, ?_, ?_⟩, ?_⟩
    · show 0 < val (wd W M)
      rw [val_wd W M hM]; exact h0
    · show val (wd W M) + val (wd W M) <= 2 ^ W
      rw [val_wd W M hM]; exact h2
    · show val (wd W (p * (M - 1))) = p * (val (wd W M) - 1)
      rw [val_wd W M hM, val_wd W _ hp]
    · show val (wd W (p * (M - 1))) < 2 ^ W
      rw [val_wd W _ hp]; exact hp
    · show val (wd W (LibMod.dv 2 M + 1)) < 2 ^ W
      rw [val_wd W _ hH]; exact hH
    · show val (wd W (LibMod.dv 2 M + 1)) = LibMod.dv 2 M + 1
      rw [val_wd W _ hH]
    · show 2 * LibMod.dv 2 M <= val (wd W M)
      rw [val_wd W M hM]; exact a
    · show val (wd W M) < 2 * LibMod.dv 2 M + 2
      rw [val_wd W M hM]; exact b
    · show GoodAll W (val (wd W M)) (levsOf W M Ms)
      rw [val_wd W M hM]
      exact good_levs W M Ms hr

/-- **The moduli of the level list are Ms.** -/
theorem ms_levs (W : Nat) : forall (p : Nat) (Ms : List Nat), Fits W p Ms -> msOf (levsOf W p Ms) = Ms
  | _, [], _ => rfl
  | p, M :: Ms, ⟨h0, h2, _, hr⟩ => by
    show val (wd W M) :: msOf (levsOf W M Ms) = M :: Ms
    rw [val_wd W M (m_lt W M h0 h2), ms_levs W M Ms hr]

end Found.Pnp2934

#print axioms Found.Pnp2934.val_valW
#print axioms Found.Pnp2934.pow_le_succ
#print axioms Found.Pnp2934.len_wd
#print axioms Found.Pnp2934.val_wd
#print axioms Found.Pnp2934.half_le
#print axioms Found.Pnp2934.m_lt
#print axioms Found.Pnp2934.h1_le
#print axioms Found.Pnp2934.good_levs
#print axioms Found.Pnp2934.ms_levs

/-
  lib/acc/AccGetWBin.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the words of the cube as reversed
  binary expansions (requested by window 5, 2026-12-19 23:58 PST). rvO r a reverses r onto a. binT k i (LSB first,
  LibAccHadAgree) reversed is the j-th word of cube k (MSB first): getW_cube_snoc: for i < 2^(k+1),
  getW (cube (k+1)) i = getW (cube k) (dv 2 i) ++ [bitN (md 2 i)]; rvO_binT: i < 2^k →
  rvO (binT k i) a = getW (cube k) i ++ a; getW_cube_bin: i < 2^k → getW (cube k) i = rvO (binT k i) [];
  getW_cube_over: 2^k ≤ i → getW (cube k) i = [].
    rvO, getW_ge, getW_cube_over, two_pos, dv_lt, split_hi, getW_cube_snoc, app_assoc', app_nil', rvO_binT,
    getW_cube_bin
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEasyBound
import lib.acc.AccHadAgree

namespace LibAccGetWBin
open LibMod LibAccEwSplit LibAccEwAvg LibAccEncGBit LibAccHadAgree

def rvO : List Bool → List Bool → List Bool
  | [], a => a
  | c :: r, a => rvO r (c :: a)

theorem getW_ge : ∀ (l : List (List Bool)) (i : Nat), l.length ≤ i → getW l i = []
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => getW_ge l i (Nat.le_of_succ_le_succ h)

theorem getW_cube_over (k i : Nat) (h : 2 ^ k ≤ i) : getW (cube k) i = [] :=
  getW_ge (cube k) i (by rw [len_cube]; exact h)

theorem two_pos : 0 < 2 := Nat.succ_pos 1

theorem dv_lt (k i : Nat) (h : i < 2 ^ (k + 1)) : dv 2 i < 2 ^ k := by
  cases Nat.decLt (dv 2 i) (2 ^ k) with
  | isTrue hl => exact hl
  | isFalse hl =>
    have h1 : 2 * 2 ^ k ≤ 2 * dv 2 i := Nat.mul_le_mul (Nat.le_refl 2) (Nat.ge_of_not_lt hl)
    have h2 : 2 * dv 2 i ≤ i := by
      have e := spec 2 i
      have : 2 * dv 2 i ≤ 2 * dv 2 i + md 2 i := Nat.le_add_right _ _
      rw [← e] at this; exact this
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by show 2 ^ k * 2 = 2 * 2 ^ k; generalize 2 ^ k = a; lib_nat
    rw [e2] at h
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h) (Nat.lt_irrefl _)

theorem split_hi (k r : Nat) : md 2 (2 ^ (k + 1) + r) = md 2 r ∧ dv 2 (2 ^ (k + 1) + r) = 2 ^ k + dv 2 r :=
  md_unique (md_lt two_pos r) (by
    have e := spec 2 r
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by show 2 ^ k * 2 = 2 * 2 ^ k; generalize 2 ^ k = a; lib_nat
    rw [e2]
    conv => lhs; rw [e]
    generalize 2 ^ k = a; generalize dv 2 r = b; generalize md 2 r = c; lib_nat)

theorem getW_cube_snoc : ∀ (k i : Nat), i < 2 ^ (k + 1) →
    getW (cube (k + 1)) i = getW (cube k) (dv 2 i) ++ [bitN (md 2 i)]
  | 0, 0, _ => rfl
  | 0, 1, _ => rfl
  | 0, i + 2, h => absurd h (by show ¬ (i + 2 < 2); exact fun h' => Nat.not_succ_le_zero i (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h')))
  | k + 1, i, h => by
    cases Nat.decLt i (2 ^ (k + 1)) with
    | isTrue hl =>
      rw [getW_cube_lo (k + 1) i hl, getW_cube_snoc k i hl, getW_cube_lo k (dv 2 i) (dv_lt k i hl)]
      rfl
    | isFalse hl =>
      match Nat.le.dest (Nat.ge_of_not_lt hl) with
      | ⟨r, hr⟩ =>
        rw [← hr] at h ⊢
        have hr' : r < 2 ^ (k + 1) := by
          cases Nat.decLt r (2 ^ (k + 1)) with
          | isTrue x => exact x
          | isFalse x =>
            have e : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
              show 2 ^ (k + 1) * 2 = _; generalize 2 ^ (k + 1) = a; lib_nat
            rw [e] at h
            exact absurd (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.ge_of_not_lt x) _) h) (Nat.lt_irrefl _)
        have sp := split_hi k r
        rw [getW_cube_hi (k + 1) r hr', getW_cube_snoc k r hr', sp.1, sp.2, getW_cube_hi k (dv 2 r) (dv_lt k r hr')]
        rfl

theorem app_assoc' : ∀ (a b c : List Bool), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (app_assoc' a b c)

theorem app_nil' : ∀ a : List Bool, a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (x :: ·) (app_nil' a)

theorem rvO_binT : ∀ (k i : Nat) (a : List Bool), i < 2 ^ k → rvO (binT k i) a = getW (cube k) i ++ a
  | 0, 0, a, _ => rfl
  | 0, _ + 1, _, h => absurd h (fun h' => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h'))
  | k + 1, i, a, h => by
    show rvO (binT k (dv 2 i)) (bitN (md 2 i) :: a) = _
    rw [rvO_binT k (dv 2 i) _ (dv_lt k i h), getW_cube_snoc k i h, app_assoc']
    rfl

/-- **The j-th word of cube k is the reversed binary expansion of j.** -/
theorem getW_cube_bin (k i : Nat) (h : i < 2 ^ k) : getW (cube k) i = rvO (binT k i) [] := by
  rw [rvO_binT k i [] h, app_nil']

end LibAccGetWBin

#print axioms LibAccGetWBin.getW_ge
#print axioms LibAccGetWBin.getW_cube_over
#print axioms LibAccGetWBin.two_pos
#print axioms LibAccGetWBin.dv_lt
#print axioms LibAccGetWBin.split_hi
#print axioms LibAccGetWBin.getW_cube_snoc
#print axioms LibAccGetWBin.app_assoc'
#print axioms LibAccGetWBin.app_nil'
#print axioms LibAccGetWBin.rvO_binT
#print axioms LibAccGetWBin.getW_cube_bin

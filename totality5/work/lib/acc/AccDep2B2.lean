/-
  lib/acc/AccDep2B2.lean — T46 shared library, P vs NP cell 5' (round 664). **Depth-2 MOD_6 circuits computing the
  second count bit need W = Omega(n log n) wires, with no fan-in limit.** The character-sum bound AccB2Forms6
  (n < 28 (r + 1) for r forms mod 6 that determine bit 1 of the count) is restated for 0/1 functions (hard_b2), made
  restriction-hard with C = 28 (rhard_b2), and fed to the hashing argument AccDep2Gen2.dep2_nlogn_gen (dep2_b2):
  2 n J <= 224 W + n whenever 224 * 2^J <= n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDep2ModQ
import lib.acc.AccB2Forms6
namespace LibAccDep2B2
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS gval)
open LibAccDep2Sub (sw_emb)
open LibAccDep2Hard (Hard6)
open LibAccDep2Gen2 (RHard hard_congr dep2_nlogn_gen)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccEisRun (cnt lf)
open LibAccB2Forms (bit1)

/-- The first k values of y as a list, newest coordinate first. -/
def listOf (y : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => y k :: listOf y k

theorem listOf_len (y : Nat → Bool) : ∀ k, (listOf y k).length = k
  | 0 => rfl
  | k + 1 => by show (listOf y k).length + 1 = k + 1; rw [listOf_len y k]

theorem lf_listOf (l : Nat → Nat) (y : Nat → Bool) : ∀ k, lf l (listOf y k) = sw l y k
  | 0 => rfl
  | k + 1 => by
    show cond (y k) (l (listOf y k).length) 0 + lf l (listOf y k) = sw l y k + cond (y k) (l k) 0
    rw [listOf_len, lf_listOf l y k, Nat.add_comm]

theorem cnt_listOf (y : Nat → Bool) : ∀ k, cnt (listOf y k) = sw (fun _ => 1) y k
  | 0 => rfl
  | k + 1 => by
    show cond (y k) 1 0 + cnt (listOf y k) = sw (fun _ => 1) y k + cond (y k) 1 0
    rw [cnt_listOf y k, Nat.add_comm]

theorem listOf_congr (y y' : Nat → Bool) : ∀ k, (∀ j, j < k → y j = y' j) → listOf y k = listOf y' k
  | 0, _ => rfl
  | k + 1, h => by
    show y k :: listOf y k = y' k :: listOf y' k
    rw [h k (Nat.lt_succ_self k), listOf_congr y y' k (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem bneq (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (LibMod.beq_true hb) h

/-- Every list is the list of some 0/1 function. -/
theorem surj : ∀ x : List Bool, ∃ y : Nat → Bool, listOf y x.length = x
  | [] => ⟨fun _ => false, rfl⟩
  | b :: x => by
    obtain ⟨y, hy⟩ := surj x
    refine ⟨fun j => cond (Nat.beq j x.length) b (y j), ?_⟩
    show cond (Nat.beq x.length x.length) b (y x.length) :: listOf (fun j => cond (Nat.beq j x.length) b (y j)) x.length = b :: x
    rw [LibMod.beq_self]
    rw [listOf_congr _ y x.length (fun j hj => by
      show cond (Nat.beq j x.length) b (y j) = y j
      rw [bneq j x.length (Nat.ne_of_lt hj)]; rfl), hy]
    rfl

/-- **b2 is hard for s forms mod 6 on k >= 28 (s + 1) bits.** -/
theorem hard_b2 (k s : Nat) (hk : 28 * (s + 1) ≤ k) : Hard6 (fun y => bit1 (sw (fun _ => 1) y k)) k s := by
  intro A Out hinv hc
  have hlt := LibAccB2Forms6.b2_forms6_lin k s A (fun x y hx hy hm => by
    obtain ⟨fx, hfx⟩ := surj x
    obtain ⟨fy, hfy⟩ := surj y
    rw [hx] at hfx; rw [hy] at hfy
    have hm' : ∀ i, i < s → md 6 (sw (A i) fx k) = md 6 (sw (A i) fy k) := by
      intro i hi
      rw [← lf_listOf, ← lf_listOf, hfx, hfy]; exact hm i hi
    rw [← hfx, ← hfy, cnt_listOf, cnt_listOf]
    exact (hc fx).symm.trans ((hinv fx fy hm').trans (hc fy)))
  exact absurd hk (Nat.not_le_of_lt hlt)

/-- **b2 is restriction-hard with C = 28.** -/
theorem rhard_b2 (n : Nat) : RHard (fun x => bit1 (sw (fun _ => 1) x n)) n 28 := by
  intro P s hs
  apply hard_congr _ (fun y => bit1 (sw (fun _ => 1) y (cntS P n))) _ _
    (fun y => by show bit1 (sw (fun _ => 1) (LibAccDep2Sub.emb P y) n) = _; rw [sw_emb])
  exact hard_b2 (cntS P n) (s + 1) hs

/-- **Depth-2 MOD_6 circuits (MOD_6 top, any map of its value) computing bit 1 of the count: 2 n J <= 224 W + n.** -/
theorem dep2_b2 (m : Nat) (a h : Nat → Nat → Nat) (r : Nat) (T : Nat → Bool) (J : Nat)
    (hJ : 8 * 28 * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (gval (m + 1) a h x) r)) = bit1 (sw (fun _ => 1) x (m + 1))) :
    2 * (m + 1) * J ≤ 8 * 28 * gsum (fun i => cX (Ns a i) (m + 1)) r + (m + 1) :=
  dep2_nlogn_gen m a h r T _ 28 J (by decide) (rhard_b2 (m + 1)) hJ hc

end LibAccDep2B2

#print axioms LibAccDep2B2.listOf
#print axioms LibAccDep2B2.listOf_len
#print axioms LibAccDep2B2.lf_listOf
#print axioms LibAccDep2B2.cnt_listOf
#print axioms LibAccDep2B2.listOf_congr
#print axioms LibAccDep2B2.bneq
#print axioms LibAccDep2B2.surj
#print axioms LibAccDep2B2.hard_b2
#print axioms LibAccDep2B2.rhard_b2
#print axioms LibAccDep2B2.dep2_b2

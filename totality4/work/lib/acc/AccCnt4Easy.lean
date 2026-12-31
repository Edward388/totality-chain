/-
  lib/acc/AccCnt4Easy.lean — T46 shared library, P vs NP cell 5' (round 1535, statement check of round 1534).
  Count mod 4 is easy for ACC gates whose modulus is a multiple of 4: one layer of 25 gates, each reading the n
  positive dual-rail inputs with weight 1 and testing the sum mod 4 (hE), computes every output [b = count mod 4]
  with at most 50 n wires (cnt_easy). Hence NeedCnt M of LibAccW5Need is false when 4 divides M (not_need): the
  count-mod-4 form of the S5-d target is refuted for these moduli, and the PowLB target must be W5-STCONN itself
  (or another function outside polynomial-size constant-depth ACC), not a function in AC0[2].
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Need
import lib.acc.AccW5Poly
import lib.acc.AccSubEnum
namespace LibAccCnt4Easy
set_option autoImplicit false
open LibMod (md dv md_unique md_lt)
open LibAccDepGen (Lay)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW5Par (nz wl strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (layG upG CompG gok AccG)
open LibAccW5Lit (dr cnt4 st nx)
open LibAccW5Need (CntCirc NeedCnt two_le_pow)
open LibAccW5Poly (gsum_le)
open LibAccSubEnum (gsum_pairs dm2_even dm2_odd)
open LibAccTB6G (beq_comm)
open LibAccScaleSum (pow2_pos)

/-- every gate reads the positive dual-rail inputs with weight 1 and tests the sum mod 4. -/
def wE (t : Nat) : Nat := cond (Nat.beq (md 2 t) 0) 1 0

def hE (i s : Nat) : Nat := cond (Nat.beq (md 4 s) i) 1 0

def cE (n : Nat) : List (Lay × Nat) := [((2 * n, fun _ t => wE t, hE), 25)]

theorem md4_of (M k s : Nat) (hM : M = 4 * k) : md 4 (md M s) = md 4 s := by
  have e : md M s + 4 * (k * dv M s) = s := by
    have h := LibMod.spec M s
    subst hM
    have e2 : md (4 * k) s + 4 * (k * dv (4 * k) s) = 4 * k * dv (4 * k) s + md (4 * k) s := by
      generalize md (4 * k) s = r
      generalize dv (4 * k) s = q
      lib_nat
    exact e2.trans h.symm
  rw [← LibMod.md_add_mul (by decide : 0 < 4) (md M s) (k * dv M s), e]

theorem accE (M k : Nat) (hM : M = 4 * k) (i : Nat) : AccG M (hE i) :=
  ⟨fun r _ => cond (Nat.beq (md 4 r) i) 1 0, fun s => by
    show cond (Nat.beq (md 4 s) i) 1 0 = cond (Nat.beq (md 4 (md M s)) i) 1 0
    rw [md4_of M k s hM]⟩

theorem cnt4_md (x : Nat → Bool) : ∀ n, cnt4 x n = md 4 (gsum (fun j => bI (x j)) n)
  | 0 => rfl
  | n + 1 => by
    show st (cnt4 x n) (x n) = md 4 (gsum (fun j => bI (x j)) n + bI (x n))
    rw [cnt4_md x n]
    generalize gsum (fun j => bI (x j)) n = s
    cases x n
    · rfl
    · show nx (md 4 s) = md 4 (s + 1)
      rw [← LibMod.md_add_l (by decide : 0 < 4) s 1]
      have hr : md 4 s < 4 := md_lt (by decide) s
      generalize md 4 s = r at hr ⊢
      match r, hr with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | k + 4, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 k))

theorem sum_E (x : Nat → Bool) (n : Nat) :
    gsum (fun t => wE t * bI (dr x t)) (2 * n) = gsum (fun j => bI (x j)) n := by
  rw [gsum_pairs]
  refine gsum_congr _ _ n (fun q _ => ?_)
  show wE (2 * q) * bI (dr x (2 * q)) + wE (2 * q + 1) * bI (dr x (2 * q + 1)) = bI (x q)
  unfold wE dr
  rw [(dm2_even q).1, (dm2_even q).2, (dm2_odd q).1]
  show 1 * bI (x q) + 0 * _ = bI (x q)
  rw [Nat.one_mul, Nat.zero_mul]
  rfl

theorem nz_le1 (a : Nat) : nz a ≤ 1 := by
  unfold nz
  cases Nat.beq a 0
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1

theorem wl_bound (K n : Nat) : wl K (2 * n, fun _ t => wE t, hE) ≤ K * (2 * n * 1) := by
  show gsum (fun i => gsum (fun t => nz (wE t)) (2 * n)) K ≤ K * (2 * n * 1)
  exact gsum_le _ (2 * n * 1) K (fun i _ => gsum_le _ 1 (2 * n) (fun t _ => nz_le1 _))

theorem wC_cE (n : Nat) : wC (cE n) ≤ 50 * n := by
  show wl 25 (2 * n, fun _ t => wE t, hE) + 0 ≤ 50 * n
  rw [Nat.add_zero]
  exact Nat.le_trans (wl_bound 25 n) (Nat.le_of_eq (by lib_nat))

theorem okC_cE (n : Nat) (hn : 1 ≤ n) : okC (2 * n) (cE n) :=
  ⟨Nat.mul_pos (Nat.zero_lt_succ 1) hn, Nat.le_refl _, (show 0 < 25 from Nat.zero_lt_succ 24)⟩

/-- **cnt_easy**: with 4 dividing M, count mod 4 of n >= 1 bits has a depth-1 circuit with at most 50 n wires. -/
theorem cnt_easy (M k n : Nat) (hM : M = 4 * k) (hn : 1 ≤ n) : CntCirc M n 1 (50 * n) := by
  refine ⟨cE n, okC_cE n hn, rfl, Nat.le_refl 1, wC_cE n, ⟨fun i _ => accE M k hM i, True.intro⟩, fun x b _ => ?_⟩
  show hE (0 + b) (gsum (fun t => wE t * bI (dr x t)) (2 * n)) = bI (Nat.beq b (cnt4 x n))
  rw [Nat.zero_add, sum_E, cnt4_md, beq_comm]
  rfl

theorem cnt_mono (M n D W D' W' : Nat) (h : CntCirc M n D W) (hD : D ≤ D') (hW : W ≤ W') : CntCirc M n D' W' :=
  match h with
  | ⟨C, h1, h2, h3, h4, h5, h6⟩ => ⟨C, h1, h2, Nat.le_trans h3 hD, Nat.le_trans h4 hW, h5, h6⟩

/-- **not_need**: the count-mod-4 target NeedCnt M fails whenever 4 divides M. -/
theorem not_need (M k : Nat) (hM : M = 4 * k) : ¬ NeedCnt M := fun hN =>
  match hN 1 50 1 with
  | ⟨t, m, hm, hno⟩ => by
    have hn : 1 ≤ m ^ (t + 1) := Nat.le_trans (by decide) (two_le_pow m hm t)
    have hP : 0 < 2 ^ t * (t + 1) := Nat.mul_pos (pow2_pos t) (Nat.zero_lt_succ t)
    have hW : 50 * m ^ (t + 1) ≤ 2 ^ t * (t + 1) * (50 * m ^ (1 + t)) := by
      rw [Nat.add_comm 1 t]
      exact Nat.le_mul_of_pos_left _ hP
    have hD : 1 ≤ (t + 1) * 1 := by rw [Nat.mul_one]; exact Nat.succ_le_succ (Nat.zero_le t)
    exact hno (cnt_mono M _ 1 _ _ _ (cnt_easy M k _ hM hn) hD hW)

end LibAccCnt4Easy

#print axioms LibAccCnt4Easy.md4_of
#print axioms LibAccCnt4Easy.accE
#print axioms LibAccCnt4Easy.cnt4_md
#print axioms LibAccCnt4Easy.sum_E
#print axioms LibAccCnt4Easy.nz_le1
#print axioms LibAccCnt4Easy.wl_bound
#print axioms LibAccCnt4Easy.wC_cE
#print axioms LibAccCnt4Easy.okC_cE
#print axioms LibAccCnt4Easy.cnt_easy
#print axioms LibAccCnt4Easy.cnt_mono
#print axioms LibAccCnt4Easy.not_need

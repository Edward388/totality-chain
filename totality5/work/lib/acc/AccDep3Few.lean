import lib.acc.AccDep3Wire
import lib.acc.AccPigeonCol
/-
  lib/acc/AccDep3Few.lean — T46 shared library, P vs NP cell 5' (round 394, wall W60/depth 3: few bad bottom gates).
  Depth-3 MOD_6 circuits (bottom, middle, top MOD_6 with any output maps) computing MOD_q, 6 ≢ 0 mod q, where only
  the bottom gates 0 … s−1 are arbitrary and every other bottom gate has at most one nonzero weight mod 6. Take the
  largest class of inputs with equal bad columns (Ecl, AccPigeonCol) and cut it into Kb blocks of 6u inputs with
  6u ≡ 1 mod q (AccBlockMake): then n ≤ 6^s (Kb + 1) 6u (size_bound) and the middle wires W_m satisfy
  2 Kb J ≤ 8 (12 + 2Q) W_m + Kb whenever 8 (12 + 2Q) 2^J ≤ Kb (dep3_few). So W_m = Omega(K log K), K ≈ n / (6^(s+1) u).
    cnt_true, size_bound, npos_of, dep3_few
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Few
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccDep2Sub (lnz lnz_lt lnz_spec)
open LibAccHashAvg (cX)
open LibAccBlockSub (colsum)
open LibAccBlockMake (grp blk blk_le cnt_split colsum_one colsum_zero blt_false)
open LibAccPigeonCol (cls amx big_class cls_same)
open LibAccDep3Bot (ktf kt_lt good_h0)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm dep3_mid)

/-- the largest class of inputs with equal columns in the bad forms 0 … s−1. -/
def Ecl (ab : Nat → Nat → Nat) (s n : Nat) : Nat → Bool :=
  cls ab s (fun _ => true) (amx (fun c => cntS (cls ab s (fun _ => true) c) n) (6 ^ s))

def Kb (ab : Nat → Nat → Nat) (s n u : Nat) : Nat := (grp (Ecl ab s n) (6 * u) n).1

def blF (ab : Nat → Nat → Nat) (s n u : Nat) : Nat → Nat := blk (Ecl ab s n) (6 * u) n

def ktF (ab : Nat → Nat → Nat) (s n u t : Nat) : Nat :=
  cond (Nat.blt t s) 0 (ktf (blF ab s n u) (lnz (fun _ => true) (ab t) n))

theorem cnt_true : ∀ n, cntS (fun _ => true) n = n
  | 0 => rfl
  | n + 1 => by
    show cntS (fun _ => true) n + 1 = n + 1
    rw [cnt_true n]

/-- **Size:** n ≤ 6^s (Kb 6u + 6u). -/
theorem size_bound (ab : Nat → Nat → Nat) (s n u : Nat) (hu0 : 0 < u) :
    n ≤ 6 ^ s * (Kb ab s n u * (6 * u) + 6 * u) := by
  have b := big_class ab s (fun _ => true) n
  rw [cnt_true] at b
  refine Nat.le_trans b (Nat.mul_le_mul_left _ ?_)
  have L0 : 0 < 6 * u := Nat.mul_pos (by decide) hu0
  have cs := cnt_split (Ecl ab s n) (6 * u) L0 n
  have r := (LibAccBlockMake.grp_inv (Ecl ab s n) (6 * u) 0 L0 n).2
  show cntS (Ecl ab s n) n ≤ (grp (Ecl ab s n) (6 * u) n).1 * (6 * u) + 6 * u
  rw [cs]
  exact Nat.add_le_add_left (Nat.le_of_lt r) _

theorem npos_of (ab : Nat → Nat → Nat) (s u m : Nat) : ∀ n, Kb ab s n u = m + 1 → 0 < n
  | 0, h => absurd h (fun e => Nat.noConfusion e)
  | n + 1, _ => Nat.succ_pos n

/-- **Depth-3 bound with s bad bottom gates.** -/
theorem dep3_few (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r s u : Nat) (ab hb wm hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hgood : ∀ t, s ≤ t → t < R → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (J : Nat) (hJ : 8 * (12 + 2 * Q) * 2 ^ J ≤ Kb ab s n u) :
    2 * Kb ab s n u * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + Kb ab s n u := by
  have L0 : 0 < 6 * u := Nat.mul_pos (by decide) hu0
  cases hK : Kb ab s n u with
  | zero =>
    rw [hK] at hJ
    exact absurd hJ (Nat.not_le_of_gt (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.lt_of_lt_of_le (by decide : 0 < 12) (Nat.le_add_right 12 _))) (LibAccScaleSum.pow2_pos J)))
  | succ m =>
    rw [hK] at hJ
    have npos := npos_of ab s u m n hK
    have hKle : ∀ k, k < m + 1 → k < (grp (Ecl ab s n) (6 * u) n).1 := by
      intro k hk; show k < Kb ab s n u; rw [hK]; exact hk
    apply dep3_mid Q h6 n R r m ab hb wm hm T (blF ab s n u) (ktF ab s n u) J hJ hc
    · intro j _
      have := blk_le (Ecl ab s n) (6 * u) n j
      show blk (Ecl ab s n) (6 * u) n j ≤ m + 1
      rw [← hK]; exact this
    · intro t _
      show cond (Nat.blt t s) 0 (ktf (blF ab s n u) (lnz (fun _ => true) (ab t) n)) < m + 1
      cases Nat.blt t s
      · exact kt_lt (blF ab s n u) n (m + 1) _
          (fun j _ => by
            have := blk_le (Ecl ab s n) (6 * u) n j
            show blk (Ecl ab s n) (6 * u) n j ≤ m + 1
            rw [← hK]; exact this)
          (Nat.succ_pos m) (lnz_lt (fun _ => true) (ab t) n npos)
      · exact Nat.succ_pos m
    · intro t ht k hk hne
      match Nat.lt_or_ge t s with
      | .inl lt =>
        exact colsum_zero (Ecl ab s n) u n k hu0 (hKle k hk) (ab t)
          (fun j j' _ _ hj hj' => cls_same ab s (fun _ => true) _ j j' hj hj' t lt)
      | .inr ge =>
        have e : ktF ab s n u t = ktf (blF ab s n u) (lnz (fun _ => true) (ab t) n) := by
          show cond (Nat.blt t s) 0 _ = _
          rw [blt_false ge]; rfl
        rw [e] at hne
        exact good_h0 (ab t) (blF ab s n u) n (m + 1) _ (lnz_lt (fun _ => true) (ab t) n npos)
          (fun j hj hne' => lnz_spec (fun _ => true) (ab t) n
            (fun j1 j2 h1 h2 _ _ n1 n2 => hgood t ge ht j1 j2 h1 h2 n1 n2) j hj rfl hne') k hk hne
    · intro k hk
      show md (Q + 1) (colsum (fun _ => 1) (blk (Ecl ab s n) (6 * u) n) n k) = md (Q + 1) 1
      rw [colsum_one (Ecl ab s n) (6 * u) n k L0 (hKle k hk)]
      exact hu

end LibAccDep3Few

#print axioms LibAccDep3Few.cnt_true
#print axioms LibAccDep3Few.size_bound
#print axioms LibAccDep3Few.npos_of
#print axioms LibAccDep3Few.dep3_few

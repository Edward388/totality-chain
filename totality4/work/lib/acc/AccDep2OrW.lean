/-
  lib/acc/AccDep2OrW.lean — T46 shared library, P vs NP cell 5' (round 1044, wall W60 at depth 2 for OR; round 455's AccDep2Or is the quadratic one-set step).
  A depth-2 MOD_6 circuit is the depth-3 circuit of AccDep3Band with the identity bottom layer (eb, hid; emb2): every
  bottom gate has fan-in 1, so no gate is large and no band has wires (big_none, band_none), and dep3_band with
  Dlo = Dhi = 1 gives: a depth-2 MOD_6 circuit (any output maps, any top map) computing OR_n on n inputs with W wires
  satisfies 2 n J <= 80 (n + W) + n whenever 80 2^J <= n (dep2_or), i.e. W >= n (log2 n - c) / 40.
    eb, hid (definitions); beq_ne, beq_self, sw_lt, sw_ge, bv_id, mid_sw, emb2, ns_eb, cx_one, dg_eb, big_none,
    band_none, wb_le, dep2_or
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDep3Band
namespace LibAccDep2OrW
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay lay up outT)
open LibAccHashAvg (cX)
open LibAccHashCnt (ind)
open LibAccMod2Affine (sw)
open LibAccDep2Wire (Ns cntS_eq)
open LibAccDep3Fail (dg Big Sm Band)

/-- the identity bottom layer: gate t reads input t with weight 1. -/
def eb (t j : Nat) : Nat := cond (Nat.beq j t) 1 0

def hid (_ v : Nat) : Nat := v

theorem beq_ne (a b : Nat) (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem sw_lt (t : Nat) (x : Nat → Bool) : ∀ n, n ≤ t → sw (eb t) x n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show sw (eb t) x n + cond (x n) (eb t n) 0 = 0
    rw [sw_lt t x n (Nat.le_of_succ_le h)]
    have e : eb t n = 0 := by
      show cond (Nat.beq n t) 1 0 = 0
      rw [beq_ne n t (Nat.ne_of_lt h)]; rfl
    rw [e]; cases x n <;> rfl

theorem sw_ge (t : Nat) (x : Nat → Bool) : ∀ d, sw (eb t) x (t + 1 + d) = cond (x t) 1 0
  | 0 => by
    show sw (eb t) x t + cond (x t) (eb t t) 0 = cond (x t) 1 0
    rw [sw_lt t x t (Nat.le_refl t)]
    have e : eb t t = 1 := by show cond (Nat.beq t t) 1 0 = 1; rw [beq_self]; rfl
    rw [e, Nat.zero_add]
  | d + 1 => by
    show sw (eb t) x (t + 1 + d) + cond (x (t + 1 + d)) (eb t (t + 1 + d)) 0 = cond (x t) 1 0
    rw [sw_ge t x d]
    have e : eb t (t + 1 + d) = 0 := by
      show cond (Nat.beq (t + 1 + d) t) 1 0 = 0
      rw [beq_ne _ t (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_add_right _ d)))]; rfl
    rw [e]; cases x (t + 1 + d) <;> rfl

theorem bv_id (n t : Nat) (x : Nat → Bool) (ht : t < n) : bv n eb hid t x = cond (x t) 1 0 := by
  show md 6 (sw (eb t) x n) = cond (x t) 1 0
  match Nat.le.dest ht with
  | ⟨d, hd⟩ =>
    rw [← hd, show Nat.succ t + d = t + 1 + d from rfl, sw_ge]
    cases x t <;> rfl

theorem mid_sw (n : Nat) (a : Nat → Nat) (x : Nat → Bool) :
    ∀ k, k ≤ n → gsum (fun t => a t * bv n eb hid t x) k = sw a x k
  | 0, _ => rfl
  | k + 1, h => by
    show gsum (fun t => a t * bv n eb hid t x) k + a k * bv n eb hid k x = sw a x k + cond (x k) (a k) 0
    rw [mid_sw n a x k (Nat.le_of_succ_le h), bv_id n k x h]
    cases x k
    · show _ + a k * 0 = _ + 0; rw [Nat.mul_zero]
    · show _ + a k * 1 = _ + a k; rw [Nat.mul_one]

/-- a depth-2 circuit is the depth-3 circuit with the identity bottom layer. -/
theorem emb2 (n r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool) (x : Nat → Bool) :
    outT T r [(n, a, h)] (fun t => bv n eb hid t x) = T (md 6 (gsum (fun i => h i (md 6 (sw (a i) x n))) r)) := by
  show T (md 6 (gsum (fun i => h i (md 6 (gsum (fun t => a i t * bv n eb hid t x) n))) r)) = _
  rw [gsum_congr _ (fun i => h i (md 6 (sw (a i) x n))) r (fun i _ => by rw [mid_sw n (a i) x n (Nat.le_refl n)])]

theorem ns_eb (t j : Nat) (h : Ns eb t j = true) : j = t := by
  cases e : Nat.beq j t with
  | true => exact Nat.eq_of_beq_eq_true e
  | false =>
    have z : eb t j = 0 := by show cond (Nat.beq j t) 1 0 = 0; rw [e]; rfl
    have q : Ns eb t j = false := by show (!(Nat.beq (md 6 (eb t j)) 0)) = false; rw [z]; rfl
    rw [q] at h; exact Bool.noConfusion h

theorem cx_one (Q : Nat → Bool) (t : Nat) (hQ : ∀ j, Q j = true → j = t) : ∀ n, cX Q n ≤ 1 ∧ (n ≤ t → cX Q n = 0)
  | 0 => ⟨Nat.zero_le _, fun _ => rfl⟩
  | n + 1 => by
    have ih := cx_one Q t hQ n
    show cX Q n + ind (Q n) ≤ 1 ∧ (n + 1 ≤ t → cX Q n + ind (Q n) = 0)
    cases e : Q n with
    | true =>
      have nt := hQ n e
      have z : cX Q n = 0 := ih.2 (Nat.le_of_eq nt)
      refine ⟨by rw [z]; exact Nat.le_refl _, fun hl => ?_⟩
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans hl (Nat.le_of_eq nt.symm))) (Nat.lt_irrefl n)
    | false =>
      exact ⟨ih.1, fun hl => by rw [ih.2 (Nat.le_of_succ_le hl)]; rfl⟩

theorem dg_eb (n t : Nat) : dg n eb t ≤ 1 := (cx_one (Ns eb t) t (ns_eb t) n).1

theorem big_none (n : Nat) : ∀ R, cntS (Big n 1 eb) R = 0
  | 0 => rfl
  | R + 1 => by
    show cntS (Big n 1 eb) R + cond (Big n 1 eb R) 1 0 = 0
    rw [big_none n R]
    have e : Big n 1 eb R = false := by
      show Nat.blt 1 (dg n eb R) = false
      cases q : Nat.blt 1 (dg n eb R) with
      | false => rfl
      | true => exact absurd (dg_eb n R) (Nat.not_le_of_gt (Nat.le_of_ble_eq_true q))
    rw [e]; rfl

theorem band_none (n : Nat) : ∀ R, gsum (fun t => cond (Band n 1 1 eb t) (dg n eb t) 0) R = 0
  | 0 => rfl
  | R + 1 => by
    show gsum (fun t => cond (Band n 1 1 eb t) (dg n eb t) 0) R + cond (Band n 1 1 eb R) (dg n eb R) 0 = 0
    rw [band_none n R]
    have e : Band n 1 1 eb R = false := by
      show (!(Nat.blt 1 (dg n eb R)) && !(Nat.ble (dg n eb R) 1)) = false
      rw [Nat.ble_eq_true_of_le (dg_eb n R)]
      cases Nat.blt 1 (dg n eb R) <;> rfl
    rw [e]; rfl

theorem wb_le (n : Nat) : ∀ R, gsum (fun t => dg n eb t) R ≤ R
  | 0 => Nat.le_refl 0
  | R + 1 => Nat.add_le_add (wb_le n R) (dg_eb n R)

/-- **n log n wires for OR at depth 2.** A depth-2 MOD_6 circuit (r gates, weights a, output maps h, any top map T)
    computing OR_n on n = m + 1 inputs with W = sum of fan-ins satisfies 2 n J <= 80 (n + W) + n whenever
    80 2^J <= n. -/
theorem dep2_or (m r J : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hJ : 80 * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => h i (md 6 (sw (a i) x (m + 1)))) r)) = LibAccDavCover.anyT x (m + 1)) :
    2 * (m + 1) * J ≤ 80 * ((m + 1) + gsum (fun i => cX (Ns a i) (m + 1)) r) + (m + 1) := by
  have main := LibAccDep3Band.dep3_band m (m + 1) r 1 1 J eb hid a h T
    (by rw [big_none]; exact hJ) (fun x => by rw [emb2]; exact hc x)
  rw [band_none, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at main
  refine Nat.le_trans main (Nat.add_le_add_right (Nat.mul_le_mul_left 80 (Nat.add_le_add_right (wb_le _ _) _)) _)

end LibAccDep2OrW

#print axioms LibAccDep2OrW.beq_ne
#print axioms LibAccDep2OrW.beq_self
#print axioms LibAccDep2OrW.sw_lt
#print axioms LibAccDep2OrW.sw_ge
#print axioms LibAccDep2OrW.bv_id
#print axioms LibAccDep2OrW.mid_sw
#print axioms LibAccDep2OrW.emb2
#print axioms LibAccDep2OrW.ns_eb
#print axioms LibAccDep2OrW.cx_one
#print axioms LibAccDep2OrW.dg_eb
#print axioms LibAccDep2OrW.big_none
#print axioms LibAccDep2OrW.band_none
#print axioms LibAccDep2OrW.wb_le
#print axioms LibAccDep2OrW.dep2_or

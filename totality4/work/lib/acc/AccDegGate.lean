import lib.acc.AccDegMul
import lib.acc.AccDep2Sep
/-
  lib/acc/AccDegGate.lean — T46 shared library, P vs NP cell 5' (round 430, exact degree mod 3, part 3). Every map on
  Z_3 is a quadratic polynomial (Lagrange, lagr3: h(r) ≡ h0 (1+2r^2) + h1 (2r+2r^2) + h2 (r+2r^2) for r < 3). So a
  MOD_3 gate h(L mod 3) over a form L of degree ≤ k has degree ≤ 2k (gate_deg). Weighted sums keep the degree
  (sum_deg), an input bit has degree ≤ 1 (var_deg), and degree bounds can be raised (deg_up).
    resp_md, resp_gsum, deg_up, lagr3_res, lagr3, sum_deg, gate_deg, var_D, var_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDegGate
open LibMod
open LibAccDep2Sep (gsum)
open LibAccDeg3 (upd D Deg Resp deg_congr deg_add deg_smul deg_mono deg_const)
open LibAccDegMul (resp_mul deg_mul)

theorem resp_md (L : (Nat → Bool) → Nat) (hL : Resp L) : Resp (fun x => md 3 (L x)) := fun x y h => by
  show md 3 (L x) = md 3 (L y)
  rw [hL x y h]

theorem resp_gsum (w : Nat → Nat) (v : Nat → (Nat → Bool) → Nat) (hv : ∀ t, Resp (v t)) :
    ∀ R, Resp (fun x => gsum (fun t => w t * v t x) R)
  | 0 => fun _ _ _ => rfl
  | R + 1 => fun x y h => by
    show gsum (fun t => w t * v t x) R + w R * v R x = gsum (fun t => w t * v t y) R + w R * v R y
    have e : gsum (fun t => w t * v t x) R = gsum (fun t => w t * v t y) R := resp_gsum w v hv R x y h
    rw [e, hv R x y h]

theorem deg_up (f : (Nat → Bool) → Nat) (k : Nat) (hf : Deg k f) : ∀ j, Deg (k + j) f
  | 0 => hf
  | j + 1 => deg_mono (k + j) f (deg_up f k hf j)

theorem lagr3_res (h : Nat → Nat) : ∀ r, r < 3 →
    md 3 (h r) = md 3 (h 0 * (1 + 2 * (r * r)) + h 1 * (2 * r + 2 * (r * r)) + h 2 * (r + 2 * (r * r)))
  | 0, _ => by
    have : h 0 * (1 + 2 * (0 * 0)) + h 1 * (2 * 0 + 2 * (0 * 0)) + h 2 * (0 + 2 * (0 * 0)) = h 0 := by lib_nat
    rw [this]
  | 1, _ => by
    have : h 0 * (1 + 2 * (1 * 1)) + h 1 * (2 * 1 + 2 * (1 * 1)) + h 2 * (1 + 2 * (1 * 1))
        = h 1 + 3 * (h 0 + h 1 + h 2) := by lib_nat
    rw [this, md_add_mul (by decide : 0 < 3)]
  | 2, _ => by
    have : h 0 * (1 + 2 * (2 * 2)) + h 1 * (2 * 2 + 2 * (2 * 2)) + h 2 * (2 + 2 * (2 * 2))
        = h 2 + 3 * (3 * h 0 + 4 * h 1 + 3 * h 2) := by lib_nat
    rw [this, md_add_mul (by decide : 0 < 3)]
  | k + 3, hk => absurd hk (Nat.not_lt_of_le (Nat.le_add_left 3 k))

theorem lagr3 (h : Nat → Nat) (y : Nat) :
    md 3 (h (md 3 y)) = md 3 (h 0 * (1 + 2 * (md 3 y * md 3 y)) + h 1 * (2 * md 3 y + 2 * (md 3 y * md 3 y))
      + h 2 * (md 3 y + 2 * (md 3 y * md 3 y))) :=
  lagr3_res h (md 3 y) (md_lt (by decide : 0 < 3) y)

/-- **Weighted sums keep the degree.** -/
theorem sum_deg (k : Nat) (w : Nat → Nat) (v : Nat → (Nat → Bool) → Nat) (hv : ∀ t, Deg k (v t)) :
    ∀ R, Deg k (fun x => gsum (fun t => w t * v t x) R)
  | 0 => deg_const 0 k
  | R + 1 => deg_add k _ _ (sum_deg k w v hv R) (deg_smul k (w R) (v R) (hv R))

/-- **A MOD_3 gate at most doubles the degree.** -/
theorem gate_deg (k : Nat) (h : Nat → Nat) (L : (Nat → Bool) → Nat) (hL : Resp L) (dL : Deg k L) :
    Deg (k + k) (fun x => h (md 3 (L x))) := by
  have rR := resp_md L hL
  have r1 : Deg (k + k) (fun x => md 3 (L x)) :=
    deg_up _ k (deg_congr k L _ (fun x => (md_md (by decide : 0 < 3) (L x)).symm) dL) k
  have r2 : Deg (k + k) (fun x => md 3 (L x) * md 3 (L x)) :=
    deg_mul (k + k) k k _ _ rfl rR rR (deg_congr k L _ (fun x => (md_md (by decide : 0 < 3) (L x)).symm) dL)
      (deg_congr k L _ (fun x => (md_md (by decide : 0 < 3) (L x)).symm) dL)
  have p0 := deg_smul (k + k) (h 0) _ (deg_add (k + k) _ _ (deg_const 1 (k + k)) (deg_smul (k + k) 2 _ r2))
  have p1 := deg_smul (k + k) (h 1) _ (deg_add (k + k) _ _ (deg_smul (k + k) 2 _ r1) (deg_smul (k + k) 2 _ r2))
  have p2 := deg_smul (k + k) (h 2) _ (deg_add (k + k) _ _ r1 (deg_smul (k + k) 2 _ r2))
  exact deg_congr (k + k) _ _ (fun x => (lagr3 h (L x)).symm) (deg_add (k + k) _ _ (deg_add (k + k) _ _ p0 p1) p2)

/-- the input bit j as a number. -/
def var (j : Nat) : (Nat → Bool) → Nat := fun x => cond (x j) 1 0

theorem var_D (j i : Nat) (x : Nat → Bool) : D i (var j) x = cond (Nat.beq j i) 1 0 := by
  show md 3 (cond (cond (Nat.beq j i) true (x j)) 1 0 + 2 * cond (cond (Nat.beq j i) false (x j)) 1 0)
    = cond (Nat.beq j i) 1 0
  cases Nat.beq j i with
  | true => rfl
  | false => cases x j <;> rfl

/-- **An input bit has degree at most 1.** -/
theorem var_deg (j : Nat) : Deg 1 (var j) := fun i =>
  deg_congr 0 (fun _ => cond (Nat.beq j i) 1 0) (D i (var j)) (fun x => by rw [var_D]) (deg_const _ 0)

end LibAccDegGate

#print axioms LibAccDegGate.resp_md
#print axioms LibAccDegGate.resp_gsum
#print axioms LibAccDegGate.deg_up
#print axioms LibAccDegGate.lagr3_res
#print axioms LibAccDegGate.lagr3
#print axioms LibAccDegGate.sum_deg
#print axioms LibAccDegGate.gate_deg
#print axioms LibAccDegGate.var_D
#print axioms LibAccDegGate.var_deg

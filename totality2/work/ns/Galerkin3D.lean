/-
  ns/Galerkin3D.lean — T37 cycle 893 (goal G592b): global energy bound for the semi-implicit scheme on 3D mode
  arrays, over any ordered ring without zero divisors (ℚ included). States a_t : Nat → V3 R (modes p < N), damping
  x_p ≥ 0, forcing F_t : Nat → V3 R with, for every t, mode p and component c < 3,
    a_{t+1,p,c} − a_{t,p,c} = −x_p (a_{t+1,p,c} + a_{t,p,c}) + h F_{t,p,c},
  energy neutrality Σ_p a_{t,p}·F_{t,p} = 0 and Σ_p (x_p + 2)|F_{t,p}|² ≤ C·E_t² (E_t = Σ_p |a_{t,p}|²).
  If 4T·h²·C·E_0 ≤ 1 then E_t ≤ 2E_0 for all t ≤ T.
  With F = P N (projected Galerkin force) the hypotheses are supplied by ProjStep, GalerkinForce.proj_neutral and
  LerayProj3.proj_sum_le.

  Lean 4 core plus ns/SemiGlobal (semi_global), ns/Flatten3 (comp, sum3, sumN_three), lib/RingTac, lib/Semi.
    go, go_at     flattening by recursion (no division): go a (3p + c) q = comp (a (q + p)) c
    go_cover      every index is 3p + c for some p, c < 3 (in the form needed)
    sum3_block    Σ over 3N of a flattened expression = Σ_p of the block sum
    global3       the statement
-/
import ns.SemiGlobal
import ns.Flatten3

namespace Galerkin3D
open DetChain NSChain DyadicSmallGlobal LibRing FourierGalerkin Flatten3 SemiGlobal

section Gen
variable {R : Type} (K : CRing R)

def go (a : Nat → V3 R) : Nat → Nat → R
  | 0, q => (a q).x
  | 1, q => (a q).y
  | 2, q => (a q).z
  | n + 3, q => go a n (q + 1)

theorem go_at (a : Nat → V3 R) (c : Nat) (hc : c < 3) : ∀ p q, go a (3 * p + c) q = comp K (a (q + p)) c
  | 0, q => by
    show go a (3 * 0 + c) q = comp K (a q) c
    rw [show 3 * 0 + c = c by lib_nat]
    cases c with
    | zero => rfl
    | succ c => cases c with
      | zero => rfl
      | succ c => cases c with
        | zero => rfl
        | succ c => exact absurd hc (Nat.not_lt_of_le (Nat.le_add_left 3 c))
  | p + 1, q => by
    rw [show 3 * (p + 1) + c = (3 * p + c) + 3 by lib_nat]
    show go a (3 * p + c) (q + 1) = _
    rw [go_at a c hc p (q + 1), show q + 1 + p = q + (p + 1) by lib_nat]

theorem go_cover : ∀ n q, ∃ p c, c < 3 ∧ ∀ a : Nat → V3 R, go a n q = comp K (a p) c
  | 0, q => ⟨q, 0, Nat.succ_pos 2, fun _ => rfl⟩
  | 1, q => ⟨q, 1, Nat.succ_lt_succ (Nat.succ_pos 1), fun _ => rfl⟩
  | 2, q => ⟨q, 2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 0)), fun _ => rfl⟩
  | n + 3, q => by
    cases go_cover n (q + 1) with
    | intro p hp => cases hp with
      | intro c hc => exact ⟨p, c, hc.1, fun a => hc.2 a⟩

def fl (a : Nat → V3 R) (n : Nat) : R := go a n 0

theorem fl_at (a : Nat → V3 R) (p c : Nat) (hc : c < 3) : fl a (3 * p + c) = comp K (a p) c := by
  unfold fl; rw [go_at K a c hc p 0, Nat.zero_add]

theorem sum3_eq (f : Nat → Nat → R) : ∀ N, sum3 K f N = sumN K (fun p => K.add (K.add (f p 0) (f p 1)) (f p 2)) N
  | 0 => rfl
  | N + 1 => by
    show K.add (sum3 K f N) _ = K.add (sumN K _ N) _
    rw [sum3_eq f N]

/-- Σ over 3N of a flattened expression. -/
theorem sum_block (φ : Nat → R) (ψ : Nat → Nat → R) (h : ∀ p c, c < 3 → φ (3 * p + c) = ψ p c) (N : Nat) :
    sumN K φ (3 * N) = sumN K (fun p => K.add (K.add (ψ p 0) (ψ p 1)) (ψ p 2)) N := by
  rw [sumN_three K φ N, sum3_ext K _ ψ (fun p c hc => h p c hc) N, sum3_eq K ψ N]

def vx (x : Nat → R) (p : Nat) : V3 R := ⟨x p, x p, x p⟩

theorem comp_vx (x : Nat → R) (p c : Nat) (hc : c < 3) : comp K (vx x p) c = x p := by
  cases c with
  | zero => rfl
  | succ c => cases c with
    | zero => rfl
    | succ c => cases c with
      | zero => rfl
      | succ c => exact absurd hc (Nat.not_lt_of_le (Nat.le_add_left 3 c))

theorem energy_flat (a : Nat → V3 R) (N : Nat) :
    sumN K (fun n => K.mul (fl a n) (fl a n)) (3 * N) = sumN K (fun p => dot3 K (a p) (a p)) N :=
  (sum_block K _ (fun p c => K.mul (comp K (a p) c) (comp K (a p) c))
    (fun p c hc => by show K.mul (fl a (3 * p + c)) (fl a (3 * p + c)) = _; rw [fl_at K a p c hc]) N).trans
    (sumN_ext K _ _ (fun p => rfl) N)

theorem dot_flat (a b : Nat → V3 R) (N : Nat) :
    sumN K (fun n => K.mul (fl a n) (fl b n)) (3 * N) = sumN K (fun p => dot3 K (a p) (b p)) N :=
  (sum_block K _ (fun p c => K.mul (comp K (a p) c) (comp K (b p) c))
    (fun p c hc => by show K.mul (fl a (3 * p + c)) (fl b (3 * p + c)) = _; rw [fl_at K a p c hc, fl_at K b p c hc]) N).trans
    (sumN_ext K _ _ (fun p => rfl) N)

theorem weight_flat (x : Nat → R) (F : Nat → V3 R) (N : Nat) :
    sumN K (fun n => K.mul (K.add (fl (vx x) n) (K.add K.one K.one)) (K.mul (fl F n) (fl F n))) (3 * N)
      = sumN K (fun p => K.mul (K.add (x p) (K.add K.one K.one)) (dot3 K (F p) (F p))) N := by
  rw [sum_block K _ (fun p c => K.mul (K.add (x p) (K.add K.one K.one)) (K.mul (comp K (F p) c) (comp K (F p) c)))
    (fun p c hc => by
      show K.mul (K.add (fl (vx x) (3 * p + c)) (K.add K.one K.one)) (K.mul (fl F (3 * p + c)) (fl F (3 * p + c))) = _
      rw [fl_at K (vx x) p c hc, fl_at K F p c hc, comp_vx K x p c hc]) N]
  apply sumN_ext
  intro p
  show K.add (K.add (K.mul (K.add (x p) (K.add K.one K.one)) (K.mul (F p).x (F p).x))
      (K.mul (K.add (x p) (K.add K.one K.one)) (K.mul (F p).y (F p).y)))
      (K.mul (K.add (x p) (K.add K.one K.one)) (K.mul (F p).z (F p).z))
    = K.mul (K.add (x p) (K.add K.one K.one)) (K.add (K.add (K.mul (F p).x (F p).x) (K.mul (F p).y (F p).y)) (K.mul (F p).z (F p).z))
  generalize (F p).x = u; generalize (F p).y = v; generalize (F p).z = w; generalize x p = y
  lib_ring

variable (O : OrdR K)
include O

/-- **Global bound for the 3D semi-implicit Galerkin scheme.** -/
theorem global3 (h10 : K.one ≠ K.zero) (a : Nat → Nat → V3 R) (x : Nat → R) (F : Nat → Nat → V3 R)
    (h C : R) (N T : Nat) (hx : ∀ p, O.nn (x p)) (hC : O.nn C)
    (st : ∀ t p c, c < 3 → K.add (comp K (a (t + 1) p) c) (K.neg (comp K (a t p) c))
      = K.add (K.neg (K.mul (x p) (K.add (comp K (a (t + 1) p) c) (comp K (a t p) c)))) (K.mul h (comp K (F t p) c)))
    (neutral : ∀ t, sumN K (fun p => dot3 K (a t p) (F t p)) N = K.zero)
    (nb : ∀ t, Le K O.toCone (sumN K (fun p => K.mul (K.add (x p) (K.add K.one K.one)) (dot3 K (F t p) (F t p))) N)
      (K.mul C (K.mul (sumN K (fun p => dot3 K (a t p) (a t p)) N) (sumN K (fun p => dot3 K (a t p) (a t p)) N))))
    (small : Le K O.toCone (K.mul (castN K (4 * T)) (K.mul (K.mul (K.mul h h) C) (sumN K (fun p => dot3 K (a 0 p) (a 0 p)) N)))
      K.one) :
    ∀ t, t ≤ T → Le K O.toCone (sumN K (fun p => dot3 K (a t p) (a t p)) N)
      (K.add (sumN K (fun p => dot3 K (a 0 p) (a 0 p)) N) (sumN K (fun p => dot3 K (a 0 p) (a 0 p)) N)) := by
  intro t ht
  have g := semi_global K O h10 (fun t n => fl (a t) n) (fun n => fl (vx x) n) (fun t n => fl (F t) n) h C (3 * N) T
    (fun n => by
      cases go_cover K n 0 with
      | intro p hp => cases hp with
        | intro c hc =>
          show O.nn (go (vx x) n 0)
          rw [hc.2 (vx x), comp_vx K x p c hc.1]; exact hx p)
    hC
    (fun t n => by
      cases go_cover K n 0 with
      | intro p hp => cases hp with
        | intro c hc =>
          show K.add (go (a (t + 1)) n 0) (K.neg (go (a t) n 0))
            = K.add (K.neg (K.mul (go (vx x) n 0) (K.add (go (a (t + 1)) n 0) (go (a t) n 0)))) (K.mul h (go (F t) n 0))
          rw [hc.2 (a (t + 1)), hc.2 (a t), hc.2 (vx x), hc.2 (F t), comp_vx K x p c hc.1]
          exact st t p c hc.1)
    (fun t => by rw [dot_flat K (a t) (F t) N]; exact neutral t)
    (fun t => by rw [weight_flat K x (F t) N, energy_flat K (a t) N]; exact nb t)
    (by rw [energy_flat K (a 0) N]; exact small) t ht
  rw [energy_flat K (a t) N, energy_flat K (a 0) N] at g
  exact g

end Gen

end Galerkin3D

#print axioms Galerkin3D.go_at
#print axioms Galerkin3D.go_cover
#print axioms Galerkin3D.sum_block
#print axioms Galerkin3D.energy_flat
#print axioms Galerkin3D.dot_flat
#print axioms Galerkin3D.weight_flat
#print axioms Galerkin3D.global3

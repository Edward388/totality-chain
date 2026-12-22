/-
  T330 piece 2622. found/Pnp2622 -- W53s attack (b), step b4: depth-2 MOD_6^{0} over MOD_2 bottom gates.
  If every bottom gate has period 2 and the MOD_6^{0} top over t gates computes AND on m+1 inputs, then
  2^m <= 1 + K + K^2 with K = 1 + 4 t (1 + 2(m+1) + 4(m+1)^2) (w53b_main). A finite search over the summed coefficients
  (fo, fo_true, fo_false) decides which case applies, with no excluded middle: all even gives a constant parity
  (Pnp2617.w53b_const, via lsum_even), some odd gives the substitution (Pnp2620.w53b_odd, with Kf_mono). So t grows
  like 2^{m/2} / m^2: depth-2 MOD_6^{0} circuits whose bottom gates are all MOD_2 need exponentially many gates for AND.
    * fo, fo_true, fo_false, lsum_even, Kf, Kf_mono, sq_mono, w53b_main.
  CIC dependence: none.
-/
import found.Pnp2620
namespace Found.Pnp2622
set_option autoImplicit false
open LibMod (md)
open LibAccDagAnd (andB)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2595 (ev)
open Found.Pnp2614 (aS)
open Found.Pnp2619 (od od_add od_cond)

/-- Some summed coefficient below k is odd. -/
def fo (A : Nat -> Nat) : Nat -> Bool
  | 0 => false
  | k + 1 => fo A k || od (A k)

theorem fo_true (A : Nat -> Nat) : forall k, fo A k = true -> Exists fun j => j < k /\ od (A j) = true
  | 0, h => by cases h
  | k + 1, h => by
    have h' : (fo A k || od (A k)) = true := h
    cases e : od (A k) with
    | true => exact ⟨k, Nat.lt_succ_self k, e⟩
    | false =>
      rw [e] at h'
      have h2 : fo A k = true := by cases e2 : fo A k with | true => rfl | false => rw [e2] at h'; cases h'
      obtain ⟨j, hj, hj2⟩ := fo_true A k h2
      exact ⟨j, Nat.lt_succ_of_lt hj, hj2⟩

theorem fo_false (A : Nat -> Nat) : forall k, fo A k = false -> forall j, j < k -> od (A j) = false
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, h, j, hj => by
    have h' : (fo A k || od (A k)) = false := h
    have h1 : fo A k = false := by cases e : fo A k with | false => rfl | true => rw [e] at h'; cases h'
    have h2 : od (A k) = false := by cases e : od (A k) with | false => rfl | true => rw [e, h1] at h'; cases h'
    cases e : Nat.beq j k with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact h2
    | false => exact fo_false A k h1 j (Found.Pnp2619.le_ne_lt j k (Nat.le_of_lt_succ hj) (Found.Pnp2619.beq_symm j k e))

theorem lsum_even (A : Nat -> Nat) (x : Nat -> Bool) : forall n, (forall j, j < n -> od (A j) = false) -> ev (lsum A x n) = true
  | 0, _ => rfl
  | n + 1, h => by
    have ih := lsum_even A x n (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have e : od (lsum A x (n + 1)) = false := by
      show od (lsum A x n + cond (x n) (A n) 0) = false
      rw [od_add, od_cond, h n (Nat.lt_succ_self n)]
      have e2 : od (lsum A x n) = false := by show (!(ev (lsum A x n))) = false; rw [ih]; rfl
      rw [e2]; cases x n <;> rfl
    have e' : (!(ev (lsum A x (n + 1)))) = false := e
    cases q : ev (lsum A x (n + 1)) with
    | true => rfl
    | false => rw [q] at e'; cases e'

def Kf (t n : Nat) : Nat := 1 + t * (4 * (1 + (2 * n + 2 * n * (2 * n))))

theorem Kf_mono (t m : Nat) : Kf t m ≤ Kf t (m + 1) := by
  have h2 : 2 * m ≤ 2 * (m + 1) := Nat.mul_le_mul_left 2 (Nat.le_succ m)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left t (Nat.mul_le_mul_left 4 (Nat.add_le_add_left
    (Nat.add_le_add h2 (Nat.mul_le_mul h2 h2)) 1))) 1

theorem sq_mono (a b : Nat) (h : a ≤ b) : 1 + (a + a * a) ≤ 1 + (b + b * b) :=
  Nat.add_le_add_left (Nat.add_le_add h (Nat.mul_le_mul h h)) 1

/-- **Depth-2 MOD_6^{0} over MOD_2 bottom gates: 2^m <= 1 + K + K^2 for AND on m+1 inputs.** -/
theorem w53b_main (m c : Nat) (gs : List Gate) (hp2 : forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v)
    (hC : forall x, Nat.beq (md 6 (c + cnt (m + 1) x gs)) 0 = andB x (m + 1)) :
    2 ^ m ≤ 1 + (Kf gs.length (m + 1) + Kf gs.length (m + 1) * Kf gs.length (m + 1)) := by
  cases e : fo (aS gs) (m + 1) with
  | true =>
    obtain ⟨j, hj, hA⟩ := fo_true (aS gs) (m + 1) e
    exact Nat.le_trans (Found.Pnp2620.w53b_odd m c gs hp2 j hj hA hC) (sq_mono _ _ (Kf_mono gs.length m))
  | false =>
    have hev : forall x, ev (lsum (aS gs) x (m + 1)) = true := fun x => lsum_even (aS gs) x (m + 1) (fo_false (aS gs) (m + 1) e)
    have h := Found.Pnp2617.w53b_const (m + 1) c gs hp2 hev hC
    refine Nat.le_trans ?_ h
    show 2 ^ m ≤ 2 ^ m * 2
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos 1)

end Found.Pnp2622

#print axioms Found.Pnp2622.fo_true
#print axioms Found.Pnp2622.fo_false
#print axioms Found.Pnp2622.lsum_even
#print axioms Found.Pnp2622.Kf_mono
#print axioms Found.Pnp2622.sq_mono
#print axioms Found.Pnp2622.w53b_main

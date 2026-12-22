/-
  T330 piece 2612. found/Pnp2612 -- W53s: the exact statement of the corrected W53 target, and the IKK witness above it.
  Depth-2 MOD_6 circuits in the gate model of Pnp2590 (gates g with value g.2 (lsum g.1 x n), each of period 6, top
  [c + number of true gates = 0 mod 6]) compute AND_n with 2^{O(sqrt n log n)} gates (ikk_witness: IKK Prop. 3.1,
  arXiv:2106.02947, original checked; Pnp2608, Pnp2610), so the exponential target is false and the corrected target is
  superpolynomial: W53s k says that for large n every such circuit for AND_n has more than n^k gates. W53s is a
  definition here, used only as a hypothesis; Pago (arXiv:2604.04760, original checked) poses the polynomial-size
  question for this model. Also: W53s k implies W53s j for j <= k (w53s_mono).
    * Top6, W53s, ikk_witness, w53s_mono.
  CIC dependence: none.
-/
import found.Pnp2610
namespace Found.Pnp2612
set_option autoImplicit false
open LibMod (md)
open LibAccDagAnd (andB)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2595 (mm)
open Found.Pnp2602 (mm3)

/-- A depth-2 MOD_6 circuit with top set {0}: c + (number of true period-6 gates) = 0 mod 6 computes AND_n. -/
def Top6 (n c : Nat) (gs : List Gate) : Prop :=
  (forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v) /\
  forall x : Nat -> Bool, Nat.beq (md 6 (c + cnt n x gs)) 0 = andB x n

/-- **W53s k: for large n every depth-2 MOD_6 circuit (top {0}) for AND_n has more than n^k gates.** -/
def W53s (k : Nat) : Prop :=
  Exists fun n0 : Nat => forall n, n0 ≤ n -> forall (c : Nat) (gs : List Gate), Top6 n c gs -> n ^ k < gs.length

/-- **The IKK circuit is such a circuit, with 3 m1 B^m1 + 16 m2 B^m2 gates.** -/
theorem ikk_witness (n nu mu : Nat) (hn : n < 2 ^ nu * 3 ^ mu) :
    Exists fun gs : List Gate => Top6 n 0 gs /\
      gs.length ≤ 3 * (mm nu * (2 * (n + 1)) ^ mm nu) + 2 * (8 * mm3 mu * (2 * (n + 1)) ^ mm3 mu) :=
  ⟨Found.Pnp2608.ikk n nu mu, ⟨Found.Pnp2608.per_ikk n nu mu, Found.Pnp2608.and_ikk n nu mu hn⟩,
    Found.Pnp2610.len_ikk n nu mu⟩

theorem w53s_mono (j k : Nat) (hjk : j ≤ k) (h : W53s k) : W53s j := by
  obtain ⟨n0, hn0⟩ := h
  refine ⟨n0 + 1, fun n hn c gs ht => ?_⟩
  have h1 : 1 ≤ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n0)) hn
  exact Nat.lt_of_le_of_lt (Found.Pnp2610.pow_mono n h1 j k hjk) (hn0 n (Nat.le_trans (Nat.le_succ n0) hn) c gs ht)

end Found.Pnp2612

#print axioms Found.Pnp2612.ikk_witness
#print axioms Found.Pnp2612.w53s_mono

/-
  lib/acc/AccCircAF.lean — T46 shared library, P vs NP cell 5' (round 1595, route F12 step 2): a whole layered circuit
  of ACC gates of modulus 3 (the W5 model of AccW5SplitG) as AF formulas, layer by layer with AccGateAF.gF.
    gg, gg_spec   an ACC gate h of modulus 3 is read off its own values: h s = gg h (s mod 3) [s = 0]
                  (gg uses h 0, h 1, h 2, h 3 only, so no choice of the table g is needed)
    tr, tr_carry  the carriers of the inputs give carriers of the outputs of every layer
    circ_af       if L computes the 25 reachability bits of n-layer width-5 graphs, then the formula
                  (tr L inp).1 (5c + d) computes rch x n c d.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateAF
import lib.acc.AccW5SplitG

namespace LibAccCircAF
open Found.Pnp815 LibMod LibAccGateAF
open LibAccDep2Sep (gsum)
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (bI)
open LibAccW5SplitG (layG upG gok AccG)

/-- the gate table read off the gate itself. -/
def gg (hh : Nat → Nat) (r : Nat) (z : Bool) : Nat :=
  match r with
  | 0 => (match z with | true => hh 0 | false => hh 3)
  | 1 => hh 1
  | 2 => hh 2
  | _ + 3 => hh 0

theorem gg_spec (hh : Nat → Nat) (hA : AccG 3 hh) : ∀ s, hh s = gg hh (md 3 s) (Nat.beq s 0) := by
  obtain ⟨g, hg⟩ := hA
  intro s
  rw [hg s]
  match s with
  | 0 => show g 0 true = hh 0; rw [hg 0]; rfl
  | k + 1 =>
    show g (md 3 (k + 1)) false = gg hh (md 3 (k + 1)) false
    have hr := md_lt (Nat.zero_lt_succ 2) (k + 1)
    generalize md 3 (k + 1) = r at hr ⊢
    match r, hr with
    | 0, _ => show g 0 false = hh 3; rw [hg 3]; rfl
    | 1, _ => show g 1 false = hh 1; rw [hg 1]; rfl
    | 2, _ => show g 2 false = hh 2; rw [hg 2]; rfl
    | r + 3, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 r))

/-- three formulas per index carry the values v below K. -/
def Carry (x : Nat → Bool) (c : (Nat → AF) × (Nat → AF) × (Nat → AF)) (v : Nat → Nat) (K : Nat) : Prop :=
  ∀ t, t < K → evA x (c.1 t) = Nat.beq (md 3 (v t)) 1 ∧ evA x (c.2.1 t) = Nat.beq (md 3 (v t)) 2 ∧
    evA x (c.2.2 t) = !(Nat.beq (v t) 0)

def P1 (y : Nat) : Bool := Nat.beq (md 3 y) 1
def P2 (y : Nat) : Bool := Nat.beq (md 3 y) 2
def Pn (y : Nat) : Bool := !(Nat.beq y 0)

/-- one layer as formulas. -/
def trL (R : Nat) (w h : Nat → Nat → Nat) (c : (Nat → AF) × (Nat → AF) × (Nat → AF)) :
    (Nat → AF) × (Nat → AF) × (Nat → AF) :=
  (fun i => gF P1 (gg (h i)) c.1 c.2.1 c.2.2 (w i) R, fun i => gF P2 (gg (h i)) c.1 c.2.1 c.2.2 (w i) R,
    fun i => gF Pn (gg (h i)) c.1 c.2.1 c.2.2 (w i) R)

/-- the circuit as formulas. -/
def tr : List (Lay × Nat) → (Nat → AF) × (Nat → AF) × (Nat → AF) → (Nat → AF) × (Nat → AF) × (Nat → AF)
  | [], c => c
  | ((R, w, h), _) :: L, c => tr L (trL R w h c)

theorem trL_carry (x : Nat → Bool) (R Kp K : Nat) (w h : Nat → Nat → Nat) (c : (Nat → AF) × (Nat → AF) × (Nat → AF))
    (v : Nat → Nat) (hR : R ≤ Kp) (hG : ∀ i, i < K → AccG 3 (h i)) (hc : Carry x c v Kp) :
    Carry x (trL R w h c) (layG R w h v) K := by
  intro i hi
  have hN : ∀ t, t < R → evA x (c.1 t) = Nat.beq (md 3 (v t)) 1 ∧ evA x (c.2.1 t) = Nat.beq (md 3 (v t)) 2 ∧
      evA x (c.2.2 t) = !(Nat.beq (v t) 0) := fun t ht => hc t (Nat.lt_of_lt_of_le ht hR)
  have e : layG R w h v i = gg (h i) (md 3 (gsum (fun t => w i t * v t) R))
      (Nat.beq (gsum (fun t => w i t * v t) R) 0) := gg_spec (h i) (hG i hi) _
  rw [e]
  exact ⟨gate_af x P1 (gg (h i)) c.1 c.2.1 c.2.2 (w i) v R hN, gate_af x P2 (gg (h i)) c.1 c.2.1 c.2.2 (w i) v R hN,
    gate_af x Pn (gg (h i)) c.1 c.2.1 c.2.2 (w i) v R hN⟩

/-- **the carriers pass through every layer.** -/
theorem tr_carry (x : Nat → Bool) : ∀ (L : List (Lay × Nat)) (Kp : Nat) (c : (Nat → AF) × (Nat → AF) × (Nat → AF))
    (v : Nat → Nat), okC Kp L → gok (AccG 3) L → Carry x c v Kp → Carry x (tr L c) (upG (strip L) v) (lastK Kp L)
  | [], _, _, _, _, _, hc => hc
  | ((R, w, h), K) :: L, _, c, v, hok, hg, hc =>
    tr_carry x L K (trL R w h c) (layG R w h v) hok.2.2 hg.2 (trL_carry x R _ K w h c v hok.2.1 hg.1 hc)

/-- the input carriers. -/
def inp : (Nat → AF) × (Nat → AF) × (Nat → AF) := (fun t => .var t, fun _ => ffF, fun t => .var t)

theorem inp_carry (x : Nat → Bool) (K : Nat) : Carry x inp (fun t => bI (x t)) K := by
  intro t _
  show x t = Nat.beq (md 3 (bI (x t))) 1 ∧ false = Nat.beq (md 3 (bI (x t))) 2 ∧ x t = !(Nat.beq (bI (x t)) 0)
  cases x t <;> exact ⟨rfl, rfl, rfl⟩

/-- **a layered ACC circuit of modulus 3 for W5 gives AF formulas for every reachability bit.** -/
theorem circ_af (n : Nat) (L : List (Lay × Nat)) (hok : okC (25 * n) L) (hl : lastK (25 * n) L = 25)
    (hg : gok (AccG 3) L)
    (hc : ∀ (x : Nat → Bool) (c d : Nat), c < 5 → d < 5 →
      upG (strip L) (fun t => bI (x t)) (5 * c + d) = bI (LibAccW5Reach.rch x n c d))
    (x : Nat → Bool) (c d : Nat) (hc5 : c < 5) (hd5 : d < 5) :
    evA x ((tr L inp).1 (5 * c + d)) = LibAccW5Reach.rch x n c d := by
  have hi : 5 * c + d < lastK (25 * n) L := by
    rw [hl]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd5 (5 * c))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 5 c).symm) (Nat.mul_le_mul_left 5 hc5))
  have h1 := (tr_carry x L (25 * n) inp (fun t => bI (x t)) hok hg (inp_carry x _) (5 * c + d) hi).1
  rw [h1, hc x c d hc5 hd5]
  cases LibAccW5Reach.rch x n c d <;> rfl

end LibAccCircAF

#print axioms LibAccCircAF.gg_spec
#print axioms LibAccCircAF.trL_carry
#print axioms LibAccCircAF.tr_carry
#print axioms LibAccCircAF.inp_carry
#print axioms LibAccCircAF.circ_af

/-
  lib/acc/AccCircQ.lean — T46 shared library, P vs NP cell 5' (round 1601, route F12 for every modulus q): a whole
  layered circuit of ACC gates of modulus q (the W5 model of AccW5SplitG) as AF formulas, layer by layer with
  AccGateQ.gFQ. A carrier holds formulas c.1 r t (r < q) for [v t ≡ r mod q] and c.2 t for [v t ≠ 0].
    trQ_carry   the carriers of the inputs give carriers of the outputs of every layer
    inpQ_carry  input literals give carriers of the 0/1 inputs (q ≥ 2)
    circ_q      the formula (trQ q L (inpQ lit)).1 1 o computes [upG L (bI ∘ z) o ≡ 1 mod q].
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateQ

namespace LibAccCircQ
open Found.Pnp815 LibMod LibAccGateAF LibAccGateQ
open LibAccDep2Sep (gsum)
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (bI)
open LibAccW5SplitG (layG upG gok AccG)

abbrev Car := (Nat → Nat → AF) × (Nat → AF)

/-- the carrier c holds the values v below K. -/
def CarQ (x : Nat → Bool) (q : Nat) (c : Car) (v : Nat → Nat) (K : Nat) : Prop :=
  CarE x q c.1 v K ∧ ∀ t, t < K → evA x (c.2 t) = !(Nat.beq (v t) 0)

def PR (q r y : Nat) : Bool := Nat.beq (md q y) r
def PN (y : Nat) : Bool := !(Nat.beq y 0)

/-- one layer as formulas. -/
def trLQ (q R : Nat) (w h : Nat → Nat → Nat) (c : Car) : Car :=
  (fun r i => gFQ q (PR q r) (ggQ q (h i)) c.1 c.2 (w i) R, fun i => gFQ q PN (ggQ q (h i)) c.1 c.2 (w i) R)

def trQ (q : Nat) : List (Lay × Nat) → Car → Car
  | [], c => c
  | ((R, w, h), _) :: L, c => trQ q L (trLQ q R w h c)

theorem trLQ_carry (x : Nat → Bool) (q : Nat) (hq : 0 < q) (R Kp K : Nat) (w h : Nat → Nat → Nat) (c : Car)
    (v : Nat → Nat) (hR : R ≤ Kp) (hG : ∀ i, i < K → AccG q (h i)) (hc : CarQ x q c v Kp) :
    CarQ x q (trLQ q R w h c) (layG R w h v) K := by
  have hE : CarE x q c.1 v R := fun t ht => hc.1 t (Nat.lt_of_lt_of_le ht hR)
  have hn : ∀ t, t < R → evA x (c.2 t) = !(Nat.beq (v t) 0) := fun t ht => hc.2 t (Nat.lt_of_lt_of_le ht hR)
  have e : ∀ i, i < K → layG R w h v i = ggQ q (h i) (md q (gsum (fun t => w i t * v t) R))
      (Nat.beq (gsum (fun t => w i t * v t) R) 0) := fun i hi => ggQ_spec q hq (h i) (hG i hi) _
  refine ⟨fun i hi r _ => ?_, fun i hi => ?_⟩
  · show evA x (gFQ q (PR q r) (ggQ q (h i)) c.1 c.2 (w i) R) = Nat.beq (md q (layG R w h v i)) r
    rw [e i hi]
    exact gate_q x q hq (PR q r) (ggQ q (h i)) c.1 c.2 (w i) v R hE hn
  · show evA x (gFQ q PN (ggQ q (h i)) c.1 c.2 (w i) R) = !(Nat.beq (layG R w h v i) 0)
    rw [e i hi]
    exact gate_q x q hq PN (ggQ q (h i)) c.1 c.2 (w i) v R hE hn

theorem trQ_carry (x : Nat → Bool) (q : Nat) (hq : 0 < q) : ∀ (L : List (Lay × Nat)) (Kp : Nat) (c : Car)
    (v : Nat → Nat), okC Kp L → gok (AccG q) L → CarQ x q c v Kp → CarQ x q (trQ q L c) (upG (strip L) v) (lastK Kp L)
  | [], _, _, _, _, _, hc => hc
  | ((R, w, h), K) :: L, _, c, v, hok, hg, hc =>
    trQ_carry x q hq L K (trLQ q R w h c) (layG R w h v) hok.2.2 hg.2 (trLQ_carry x q hq R _ K w h c v hok.2.1 hg.1 hc)

/-- input literals as carriers. -/
def inpE (lit : Nat → AF) (r t : Nat) : AF :=
  match r with
  | 0 => .neg (lit t)
  | 1 => lit t
  | _ + 2 => ffF

def inpQ (lit : Nat → AF) : Car := (inpE lit, lit)

theorem inpQ_carry (x : Nat → Bool) (q : Nat) (hq : 2 ≤ q) (lit : Nat → AF) (z : Nat → Bool)
    (hl : ∀ t, evA x (lit t) = z t) (K : Nat) : CarQ x q (inpQ lit) (fun t => bI (z t)) K := by
  have hb : ∀ b : Bool, md q (bI b) = bI b := fun b => md_of_lt (Nat.lt_of_lt_of_le (by decide) hq)
    (Nat.lt_of_le_of_lt (by cases b <;> decide : bI b ≤ 1) (Nat.lt_of_lt_of_le (by decide) hq))
  refine ⟨fun t _ r _ => ?_, fun t _ => ?_⟩
  · show evA x (inpE lit r t) = Nat.beq (md q (bI (z t))) r
    rw [hb]
    match r with
    | 0 => show (!(evA x (lit t))) = _; rw [hl t]; cases z t <;> rfl
    | 1 => show evA x (lit t) = _; rw [hl t]; cases z t <;> rfl
    | r + 2 => show false = Nat.beq (bI (z t)) (r + 2); cases z t <;> rfl
  · show evA x (lit t) = !(Nat.beq (bI (z t)) 0)
    rw [hl t]; cases z t <;> rfl

/-- **the circuit as formulas over literal inputs.** -/
theorem circ_q (q : Nat) (hq : 2 ≤ q) (N : Nat) (L : List (Lay × Nat)) (hok : okC N L) (hg : gok (AccG q) L)
    (x : Nat → Bool) (lit : Nat → AF) (z : Nat → Bool) (hl : ∀ t, evA x (lit t) = z t) (o : Nat)
    (ho : o < lastK N L) :
    evA x ((trQ q L (inpQ lit)).1 1 o) = Nat.beq (md q (upG (strip L) (fun t => bI (z t)) o)) 1 :=
  (trQ_carry x q (Nat.lt_of_lt_of_le (by decide) hq) L N (inpQ lit) (fun t => bI (z t)) hok hg
    (inpQ_carry x q hq lit z hl N)).1 o ho 1 (Nat.lt_of_lt_of_le (by decide) hq)

end LibAccCircQ

#print axioms LibAccCircQ.trLQ_carry
#print axioms LibAccCircQ.trQ_carry
#print axioms LibAccCircQ.inpQ_carry
#print axioms LibAccCircQ.circ_q

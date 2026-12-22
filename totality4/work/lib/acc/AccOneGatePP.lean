/-
  lib/acc/AccOneGatePP.lean — T46 shared library, P vs NP cell 5' (round 478, wall W63: one MOD_6 gate cannot compute
  the product of two 3-bit parities). For weights a0..a5 < 6 and any phi : Nat -> Bool, phi of
  (a0 x0 + a1 x1 + a2 x2 + a3 y0 + a4 y1 + a5 y2) mod 6 is never (x0+x1+x2 odd) and (y0+y1+y2 odd) on all 64 inputs
  (one_gate_pp). Proof: a kernel-checked table (allW_true) over the 6^6 weight tuples: each 3-weight half must
  separate 3-bit parity by itself (admG, admH, shifted by mod_shift), and the surviving pairs collide on a fixed
  24-input set (uS, vS); a consistency invariant (seen_spec, sep_true) turns any phi into a certificate. With 2-bit parities the product is computable (weights 3,3,1,1), so 3 is the threshold.
    A3, p3, bq, seen, all6, sep, uS, vS, admG, admH, full, allW, sOK, allW_true, sOK_true, bq_eq, seen_spec, all6_of,
    all6_at, sep_true, mod_shift, mod_shift_r, A3_one, one_gate_pp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NatModBridge
namespace LibAccOneGatePP
set_option autoImplicit false

/-- A3 a0 a1 a2 u = a0 * bit0(u) + a1 * bit1(u) + a2 * bit2(u) for u < 8. -/
def A3 (a0 a1 a2 : Nat) : Nat → Nat
  | 0 => 0
  | 1 => a0
  | 2 => a1
  | 3 => a0 + a1
  | 4 => a2
  | 5 => a0 + a2
  | 6 => a1 + a2
  | 7 => a0 + a1 + a2
  | _ + 8 => 0

/-- parity of the 3 bits of u < 8. -/
def p3 : Nat → Bool
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => false
  | 6 => false
  | 7 => true
  | _ + 8 => false

def bq : Bool → Bool → Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

def seen (val : Nat → Nat) (lab : Nat → Bool) (b : Bool) : Nat → Nat → Bool
  | 0, _ => false
  | i + 1, L => seen val lab b i L || (Nat.beq (val i) L && bq (lab i) b)

def all6 (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => all6 p k && p k

def sep (val : Nat → Nat) (lab : Nat → Bool) (N : Nat) : Bool :=
  all6 (fun L => !(seen val lab false N L && seen val lab true N L)) 6

def uS : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 0
  | 5 => 4
  | 6 => 3
  | 7 => 1
  | 8 => 1
  | 9 => 7
  | 10 => 0
  | 11 => 5
  | 12 => 7
  | 13 => 2
  | 14 => 4
  | 15 => 5
  | 16 => 4
  | 17 => 6
  | 18 => 3
  | 19 => 6
  | 20 => 0
  | 21 => 1
  | 22 => 0
  | 23 => 1
  | _ + 24 => 0

def vS : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 0
  | 7 => 2
  | 8 => 4
  | 9 => 0
  | 10 => 7
  | 11 => 0
  | 12 => 7
  | 13 => 2
  | 14 => 4
  | 15 => 2
  | 16 => 3
  | 17 => 3
  | 18 => 1
  | 19 => 1
  | 20 => 5
  | 21 => 5
  | 22 => 6
  | 23 => 6
  | _ + 24 => 0

def admG (a0 a1 a2 : Nat) : Bool := sep (fun u => A3 a0 a1 a2 u % 6) p3 8
def admH (a3 a4 a5 : Nat) : Bool := sep (fun v => A3 a3 a4 a5 v % 6) p3 8
def full (a0 a1 a2 a3 a4 a5 : Nat) : Bool :=
  sep (fun i => (A3 a0 a1 a2 (uS i) + A3 a3 a4 a5 (vS i)) % 6) (fun i => p3 (uS i) && p3 (vS i)) 24

def allW : Bool :=
  all6 (fun a0 => all6 (fun a1 => all6 (fun a2 => !admG a0 a1 a2 ||
    all6 (fun a3 => all6 (fun a4 => all6 (fun a5 => !admH a3 a4 a5 || !full a0 a1 a2 a3 a4 a5) 6) 6) 6) 6) 6) 6

theorem allW_true : allW = true := by decide +kernel

def sOK : Bool := all6 (fun i => Nat.blt (uS i) 8 && Nat.blt (vS i) 8) 24
theorem sOK_true : sOK = true := by decide +kernel

theorem bq_eq : ∀ (x y : Bool), bq x y = true → x = y
  | true, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h
  | false, false, _ => rfl

theorem seen_spec (val : Nat → Nat) (lab : Nat → Bool) (φ : Nat → Bool) (b : Bool) (L : Nat) :
    ∀ N, (∀ i, i < N → φ (val i) = lab i) → seen val lab b N L = true → φ L = b
  | 0, _, h => Bool.noConfusion h
  | N + 1, hφ, h => by
    have w : (seen val lab b N L || (Nat.beq (val N) L && bq (lab N) b)) = true := h
    cases hs : seen val lab b N L
    · rw [hs, Bool.false_or] at w
      cases h1 : Nat.beq (val N) L
      · rw [h1, Bool.false_and] at w; exact Bool.noConfusion w
      · rw [h1, Bool.true_and] at w
        have e1 : val N = L := LibMod.beq_true h1
        rw [← e1, hφ N (Nat.lt_succ_self N)]
        exact bq_eq _ _ w
    · exact seen_spec val lab φ b L N (fun i hi => hφ i (Nat.lt_succ_of_lt hi)) hs

theorem all6_of (p : Nat → Bool) : ∀ k, (∀ j, j < k → p j = true) → all6 p k = true
  | 0, _ => rfl
  | k + 1, h => by
    show (all6 p k && p k) = true
    rw [all6_of p k (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]; rfl

theorem all6_at (p : Nat → Bool) : ∀ k, all6 p k = true → ∀ j, j < k → p j = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | k + 1, h, j, hj => by
    have w : (all6 p k && p k) = true := h
    cases h1 : all6 p k
    · rw [h1, Bool.false_and] at w; exact Bool.noConfusion w
    · rw [h1, Bool.true_and] at w
      match Nat.lt_or_ge j k with
      | .inl l => exact all6_at p k h1 j l
      | .inr g =>
        have e : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) g
        rw [e]; exact w

theorem sep_true (val : Nat → Nat) (lab : Nat → Bool) (φ : Nat → Bool) (N : Nat)
    (hφ : ∀ i, i < N → φ (val i) = lab i) : sep val lab N = true :=
  all6_of _ 6 (fun L _ => by
    cases h0 : seen val lab false N L
    · rfl
    · cases h1 : seen val lab true N L
      · rfl
      · have e0 := seen_spec val lab φ false L N hφ h0
        have e1 := seen_spec val lab φ true L N hφ h1
        rw [e0] at e1; exact Bool.noConfusion e1)

theorem mod_shift (x s : Nat) : (x % 6 + s) % 6 = (x + s) % 6 := by
  have h6 : (0 : Nat) < 6 := by decide
  rw [LibNatMod.mod_eq_md h6, LibNatMod.mod_eq_md h6, LibNatMod.mod_eq_md h6,
    LibMod.md_add h6 (LibMod.md 6 x) s, LibMod.md_md h6, ← LibMod.md_add h6 x s]

theorem mod_shift_r (x s : Nat) : (s + x % 6) % 6 = (s + x) % 6 := by
  rw [Nat.add_comm s, Nat.add_comm s]; exact mod_shift x s

theorem A3_one (a b c : Nat) : A3 a b c 1 = a := rfl

/-- **One MOD_6 gate cannot compute the product of two 3-bit parities.** -/
theorem one_gate_pp (a0 a1 a2 a3 a4 a5 : Nat) (h0 : a0 < 6) (h1 : a1 < 6) (h2 : a2 < 6) (h3 : a3 < 6) (h4 : a4 < 6)
    (h5 : a5 < 6) (φ : Nat → Bool)
    (h : ∀ u v, u < 8 → v < 8 → φ ((A3 a0 a1 a2 u + A3 a3 a4 a5 v) % 6) = (p3 u && p3 v)) : False := by
  have lev := all6_at _ 6 (all6_at _ 6 (all6_at _ 6 allW_true a0 h0) a1 h1) a2 h2
  have g1 : admG a0 a1 a2 = true := sep_true _ _ (fun L => φ ((L + a3) % 6)) 8 (fun u hu => by
    show φ ((A3 a0 a1 a2 u % 6 + a3) % 6) = p3 u
    rw [mod_shift, ← A3_one a3 a4 a5, h u 1 hu (by decide)]
    cases p3 u <;> rfl)
  have w1 : (!admG a0 a1 a2 || all6 (fun a3 => all6 (fun a4 => all6 (fun a5 =>
      !admH a3 a4 a5 || !full a0 a1 a2 a3 a4 a5) 6) 6) 6) = true := lev
  rw [g1, Bool.not_true, Bool.false_or] at w1
  have lev2 := all6_at _ 6 (all6_at _ 6 (all6_at _ 6 w1 a3 h3) a4 h4) a5 h5
  have g2 : admH a3 a4 a5 = true := sep_true _ _ (fun L => φ ((a0 + L) % 6)) 8 (fun v hv => by
    show φ ((a0 + A3 a3 a4 a5 v % 6) % 6) = p3 v
    rw [mod_shift_r, ← A3_one a0 a1 a2, h 1 v (by decide) hv]
    rfl)
  have g3 : full a0 a1 a2 a3 a4 a5 = true := sep_true _ _ φ 24 (fun i hi => by
    have hb := all6_at _ 24 sOK_true i hi
    have hu : Nat.blt (uS i) 8 = true := by
      cases q : Nat.blt (uS i) 8
      · rw [q, Bool.false_and] at hb; exact Bool.noConfusion hb
      · rfl
    have hv : Nat.blt (vS i) 8 = true := by
      cases q : Nat.blt (vS i) 8
      · rw [q, Bool.and_false] at hb; exact Bool.noConfusion hb
      · rfl
    exact h (uS i) (vS i) (Nat.le_of_ble_eq_true hu) (Nat.le_of_ble_eq_true hv))
  have w2 : (!admH a3 a4 a5 || !full a0 a1 a2 a3 a4 a5) = true := lev2
  rw [g2, g3] at w2
  exact Bool.noConfusion w2

end LibAccOneGatePP

#print axioms LibAccOneGatePP.allW_true
#print axioms LibAccOneGatePP.sOK_true
#print axioms LibAccOneGatePP.bq_eq
#print axioms LibAccOneGatePP.seen_spec
#print axioms LibAccOneGatePP.all6_of
#print axioms LibAccOneGatePP.all6_at
#print axioms LibAccOneGatePP.sep_true
#print axioms LibAccOneGatePP.mod_shift
#print axioms LibAccOneGatePP.mod_shift_r
#print axioms LibAccOneGatePP.A3_one
#print axioms LibAccOneGatePP.one_gate_pp

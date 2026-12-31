/-
  lib/TernaryCount2.lean — T46 shared library, cycle 133: representation numbers of ternary quadratic forms — triple sum = double sum (proof).

    sR r f             Σ_{i<r} f i
    cntN n b c r       Σ_{x,y,z<r} [x² + b y² + c z² = n] w x w y w z      (simple, form of totality2 Tunnell.cnt)
    cntF n b c r       Σ_{x,y<r} (x² + b y² ≤ n ? w x w y · innerF c (n − x² − b y²) r : 0)
    cnt_eq             c > 0 ⇒ cntN = cntF
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TernaryCount
import lib.NatSub

namespace LibTern2
open LibMod LibTern LibNatSub

def sR (r : Nat) (f : Nat → Nat) : Nat :=
  match r with
  | 0 => 0
  | r + 1 => sR r f + f r

theorem sR_ext (f g : Nat → Nat) (h : ∀ i, f i = g i) : ∀ r, sR r f = sR r g
  | 0 => rfl
  | r + 1 => by show sR r f + f r = sR r g + g r; rw [sR_ext f g h r, h r]

theorem sR_mul (k : Nat) (f : Nat → Nat) : ∀ r, sR r (fun i => k * f i) = k * sR r f
  | 0 => by show 0 = k * 0; lib_nat
  | r + 1 => by show sR r (fun i => k * f i) + k * f r = k * (sR r f + f r); rw [sR_mul k f r]; lib_nat

def ind (b : Bool) : Nat := cond b 1 0

def cntN (n b c r : Nat) : Nat :=
  sR r (fun x => sR r (fun y => sR r (fun z =>
    ind (Nat.beq (x * x + b * (y * y) + c * (z * z)) n) * (w x * w y * w z))))

def cntF (n b c r : Nat) : Nat :=
  sR r (fun x => sR r (fun y =>
    cond (Nat.ble (x * x + b * (y * y)) n) (w x * w y * innerF c (n - (x * x + b * (y * y))) r) 0))

/-- Sum over z: weighted sum for A + c z² = n. -/
theorem zsum (A c n : Nat) : ∀ r, sR r (fun z => ind (Nat.beq (A + c * (z * z)) n) * w z)
    = cond (Nat.ble A n) (innerN c (n - A) r) 0
  | 0 => by show 0 = cond (Nat.ble A n) 0 0; cases Nat.ble A n <;> rfl
  | r + 1 => by
    show sR r _ + ind (Nat.beq (A + c * (r * r)) n) * w r = cond (Nat.ble A n) (innerN c (n - A) r + cond (Nat.beq (c * (r * r)) (n - A)) (w r) 0) 0
    rw [zsum A c n r]
    cases hA : Nat.ble A n
    · -- A > n: A + c r² ≠ n
      have hb : Nat.beq (A + c * (r * r)) n = false := by
        cases hb : Nat.beq (A + c * (r * r)) n
        · rfl
        · exfalso
          have e := LibMod.beq_true hb
          have : A ≤ n := by rw [← e]; exact Nat.le_add_right _ _
          rw [Nat.ble_eq_true_of_le this] at hA; exact Bool.noConfusion hA
      rw [hb]; show 0 + 0 * w r = 0; lib_nat
    · have hle : A ≤ n := Nat.le_of_ble_eq_true hA
      show innerN c (n - A) r + ind (Nat.beq (A + c * (r * r)) n) * w r
        = innerN c (n - A) r + cond (Nat.beq (c * (r * r)) (n - A)) (w r) 0
      cases h1 : Nat.beq (c * (r * r)) (n - A)
      · have h2 : Nat.beq (A + c * (r * r)) n = false := by
          cases hb : Nat.beq (A + c * (r * r)) n
          · rfl
          · exfalso
            have e := LibMod.beq_true hb
            have : c * (r * r) = n - A := by rw [← e, add_sub_l]
            rw [this, LibMod.beq_self] at h1; exact Bool.noConfusion h1
        rw [h2]; show _ + 0 * w r = _ + 0; lib_nat
      · have e := LibMod.beq_true h1
        have h2 : Nat.beq (A + c * (r * r)) n = true := by
          rw [e, add_sub_of_le hle]; exact LibMod.beq_self n
        rw [h2]; show _ + 1 * w r = _ + w r; lib_nat

/-- **Triple sum = double sum.** -/
theorem cnt_eq (n b c r : Nat) (hc : 0 < c) : cntN n b c r = cntF n b c r := by
  unfold cntN cntF
  apply sR_ext; intro x
  apply sR_ext; intro y
  rw [sR_ext _ (fun z => (w x * w y) * (ind (Nat.beq (x * x + b * (y * y) + c * (z * z)) n) * w z))
    (fun z => by lib_nat), sR_mul, zsum, ← inner_eq c _ r hc]
  cases Nat.ble (x * x + b * (y * y)) n
  · show w x * w y * 0 = 0; lib_nat
  · rfl

example : cntN 41 2 8 7 = cntF 41 2 8 7 := by decide

end LibTern2

#print axioms LibTern2.zsum
#print axioms LibTern2.cnt_eq

#print axioms LibTern2.sR_ext
#print axioms LibTern2.sR_mul

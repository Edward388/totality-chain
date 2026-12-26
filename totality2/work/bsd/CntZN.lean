/-
  bsd/CntZN.lean — T39 goal BB-1c-3 (one point of the count, from the integer test to Z/n): for n = k + 1 and natural
  numbers x, y, the test of stmt/bsdf/Curve.cntMod for E32 : y^2 = x^3 - x agrees with the equation in ZN k
  (lib/ModN) used by bsd/CMLegSum:
      dvdB n (F e32 x y) = decide (y * y = x * x * x - x  in ZN k)            (pt_zn)
  Steps: F e32 x y = (y^2 + x) - x^3 as integers (f_eq), the test of a difference of naturals is equality of the
  remainders md (sub_test, with the cancellation md (B + d) = md B <-> md d = 0, md_cancel), and the value of the
  ZN expression is md n (x^3 + k x) (fc_val), which matches y^2 + x = x^3 after adding x (or k x).
  Lean 4 core plus bsd/DvdBMd, bsd/BB1Stmt, lib/EulerCrit (decZN). Proofs by hand.
-/
import bsd.DvdBMd
import bsd.BB1Stmt
import lib.EulerCrit

namespace CntZN
open Open.BSDF LibMod LibEulerCrit BB1Stmt

/-- x^3 - x in ZN k, written out (pw x 3 = ((1 x) x) x). -/
def fc (k : Nat) (u : ZN k) : ZN k :=
  (znR k).add ((znR k).mul ((znR k).mul ((znR k).mul (znR k).one u) u) u) ((znR k).neg u)

theorem bool_eq (b c : Bool) (h1 : b = true → c = true) (h2 : c = true → b = true) : b = c := by
  cases b with
  | true => exact (h1 rfl).symm
  | false =>
    cases c with
    | true => exact h2 rfl
    | false => rfl

/-- **md (B + d) = md B exactly when md d = 0.** -/
theorem md_cancel (k B d : Nat) : md (k + 1) (B + d) = md (k + 1) B ↔ md (k + 1) d = 0 := by
  have hn := pos k
  constructor
  · intro h
    calc md (k + 1) d = md (k + 1) (d + (k + 1) * B) := (md_add_mul hn d B).symm
      _ = md (k + 1) ((B + d) + k * B) := by rw [show d + (k + 1) * B = (B + d) + k * B by lib_nat]
      _ = md (k + 1) (md (k + 1) (B + d) + k * B) := (md_add_l hn _ _).symm
      _ = md (k + 1) (md (k + 1) B + k * B) := by rw [h]
      _ = md (k + 1) (B + k * B) := md_add_l hn _ _
      _ = md (k + 1) (0 + (k + 1) * B) := by rw [show B + k * B = 0 + (k + 1) * B by lib_nat]
      _ = md (k + 1) 0 := md_add_mul hn 0 B
      _ = 0 := rfl
  · intro h
    calc md (k + 1) (B + d) = md (k + 1) (B + md (k + 1) d) := (md_add_r hn _ _).symm
      _ = md (k + 1) (B + 0) := by rw [h]
      _ = md (k + 1) B := rfl

theorem abs_neg_nat : ∀ e : Nat, (Int.neg (Int.ofNat e)).natAbs = e
  | 0 => rfl
  | _ + 1 => rfl

/-- **The test of a difference of naturals.** -/
theorem sub_test (k A B : Nat) :
    dvdB (k + 1) (Int.ofNat A - Int.ofNat B) = Nat.beq (md (k + 1) A) (md (k + 1) B) := by
  rw [DvdBMd.dvdB_md (k + 1) (pos k)]
  cases Nat.lt_or_ge A B with
  | inl hl =>
    obtain ⟨e, he⟩ := NegKernel.le_ex (Nat.le_of_lt hl)
    subst he
    have z : Int.ofNat A - Int.ofNat (A + e) = Int.neg (Int.ofNat e) := by
      show Int.ofNat A - (Int.ofNat A + Int.ofNat e) = Int.neg (Int.ofNat e)
      show Int.ofNat A - (Int.ofNat A + Int.ofNat e) = - (Int.ofNat e)
      lib_int
    rw [z, abs_neg_nat]
    apply bool_eq
    · intro h
      rw [(md_cancel k A e).2 (beq_true h)]
      exact beq_self _
    · intro h
      rw [(md_cancel k A e).1 (beq_true h).symm]
      rfl
  | inr hg =>
    obtain ⟨d, hd⟩ := NegKernel.le_ex hg
    subst hd
    have z : Int.ofNat (B + d) - Int.ofNat B = Int.ofNat d := by
      show (Int.ofNat B + Int.ofNat d) - Int.ofNat B = Int.ofNat d
      lib_int
    rw [z]
    show Nat.beq (md (k + 1) d) 0 = Nat.beq (md (k + 1) (B + d)) (md (k + 1) B)
    apply bool_eq
    · intro h
      rw [(md_cancel k B d).2 (beq_true h)]
      exact beq_self _
    · intro h
      rw [(md_cancel k B d).1 (beq_true h)]
      rfl

/-- **F e32 x y = (y^2 + x) - x^3.** -/
theorem f_eq (x y : Nat) :
    F e32 (Int.ofNat x) (Int.ofNat y) = Int.ofNat (y * y + x) - Int.ofNat (x * x * x) := by
  have l : F e32 (Int.ofNat x) (Int.ofNat y) = Int.ofNat y * Int.ofNat y + 0 * Int.ofNat x * Int.ofNat y
      + 0 * Int.ofNat y - (Int.ofNat x * Int.ofNat x * Int.ofNat x + 0 * Int.ofNat x * Int.ofNat x
      + (-1) * Int.ofNat x + 0) := rfl
  have r : Int.ofNat (y * y + x) - Int.ofNat (x * x * x)
      = Int.ofNat y * Int.ofNat y + Int.ofNat x - Int.ofNat x * Int.ofNat x * Int.ofNat x := rfl
  rw [l, r]
  lib_int

theorem mul_mk (k a b : Nat) : (znR k).mul (mk k a) (mk k b) = mk k (a * b) :=
  ext k (by
    show md (k + 1) (md (k + 1) a * md (k + 1) b) = md (k + 1) (a * b)
    rw [md_mul_l (pos k), md_mul_r (pos k)])

theorem add_mk (k a b : Nat) : (znR k).add (mk k a) (mk k b) = mk k (a + b) :=
  ext k (by
    show md (k + 1) (md (k + 1) a + md (k + 1) b) = md (k + 1) (a + b)
    rw [md_add_l (pos k), md_add_r (pos k)])

theorem neg_mk (k a : Nat) : (znR k).neg (mk k a) = mk k (k * a) :=
  ext k (by
    show md (k + 1) (k * md (k + 1) a) = md (k + 1) (k * a)
    rw [md_mul_r (pos k)])

/-- **The value of x^3 - x in ZN k.** -/
theorem fc_val (k x : Nat) : (fc k (mk k x)).val = md (k + 1) (x * x * x + k * x) := by
  show ((znR k).add ((znR k).mul ((znR k).mul ((znR k).mul (mk k 1) (mk k x)) (mk k x)) (mk k x))
    ((znR k).neg (mk k x))).val = _
  rw [mul_mk, mul_mk, mul_mk, neg_mk, add_mk, show 1 * x * x * x = x * x * x by lib_nat]
  rfl

theorem sq_val (k y : Nat) : ((znR k).mul (mk k y) (mk k y)).val = md (k + 1) (y * y) := by
  have hn := pos k
  show md (k + 1) (md (k + 1) y * md (k + 1) y) = md (k + 1) (y * y)
  rw [md_mul_l hn, md_mul_r hn]

/-- **md (y^2) = md (x^3 + k x) exactly when md (y^2 + x) = md (x^3).** -/
theorem shift_iff (k x y : Nat) :
    md (k + 1) (y * y) = md (k + 1) (x * x * x + k * x) ↔ md (k + 1) (y * y + x) = md (k + 1) (x * x * x) := by
  have hn := pos k
  constructor
  · intro h
    calc md (k + 1) (y * y + x) = md (k + 1) (md (k + 1) (y * y) + x) := (md_add_l hn _ _).symm
      _ = md (k + 1) (md (k + 1) (x * x * x + k * x) + x) := by rw [h]
      _ = md (k + 1) (x * x * x + k * x + x) := md_add_l hn _ _
      _ = md (k + 1) (x * x * x + (k + 1) * x) := by rw [show x * x * x + k * x + x = x * x * x + (k + 1) * x by lib_nat]
      _ = md (k + 1) (x * x * x) := md_add_mul hn _ _
  · intro h
    calc md (k + 1) (y * y) = md (k + 1) (y * y + (k + 1) * x) := (md_add_mul hn _ _).symm
      _ = md (k + 1) ((y * y + x) + k * x) := by rw [show y * y + (k + 1) * x = (y * y + x) + k * x by lib_nat]
      _ = md (k + 1) (md (k + 1) (y * y + x) + k * x) := (md_add_l hn _ _).symm
      _ = md (k + 1) (md (k + 1) (x * x * x) + k * x) := by rw [h]
      _ = md (k + 1) (x * x * x + k * x) := md_add_l hn _ _

/-- **One point of the count.** -/
theorem pt_zn (k x y : Nat) :
    dvdB (k + 1) (F e32 (Int.ofNat x) (Int.ofNat y)) = decide ((znR k).mul (mk k y) (mk k y) = fc k (mk k x)) := by
  rw [f_eq, sub_test]
  apply bool_eq
  · intro h
    have e1 := (shift_iff k x y).2 (beq_true h)
    have e2 : (znR k).mul (mk k y) (mk k y) = fc k (mk k x) := ext k (by rw [sq_val, fc_val]; exact e1)
    exact decide_eq_true e2
  · intro h
    have e2 := of_decide_eq_true h
    have e1 : md (k + 1) (y * y) = md (k + 1) (x * x * x + k * x) := by
      rw [← sq_val, ← fc_val, e2]
    rw [(shift_iff k x y).1 e1]
    exact beq_self _

end CntZN

#print axioms CntZN.fc
#print axioms CntZN.bool_eq
#print axioms CntZN.md_cancel
#print axioms CntZN.abs_neg_nat
#print axioms CntZN.sub_test
#print axioms CntZN.f_eq
#print axioms CntZN.mul_mk
#print axioms CntZN.add_mk
#print axioms CntZN.neg_mk
#print axioms CntZN.fc_val
#print axioms CntZN.sq_val
#print axioms CntZN.shift_iff
#print axioms CntZN.pt_zn

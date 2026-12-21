/-
  lib/acc/AccPrgNextBit.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: Yao's next-bit step in
  exact count form. Fix the prefix and the tail of a hybrid; a0, a1 are the distinguisher values with bit i set to
  0 and 1, g is the generator bit. The predictor guesses c, keeps it when D says true and flips it otherwise. Over both
  guesses c its number of correct answers plus a0 + a1 is exactly 2·a_g + 1, so a hybrid gap (neighbour counts
  Σ (a0 + a1) versus Σ 2·a_g) larger than d makes the predictor correct on more than half the cases by more than d.
    sel, pred, beq'      a_g, the predictor, Boolean equality
    nb_id                bv[pred 0 = g] + bv[pred 1 = g] + bv a0 + bv a1 = 2·bv a_g + 1
    nb_sum               the same summed over a list of (g, a0, a1)
    nb_adv               Σ (a0 + a1) + d < 2·Σ a_g ⇒ |list| + d < Σ correct
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPrgHybStr

namespace LibAccPrgNextBit
open LibAccSmallBias LibAccEwProb

def sel (g a0 a1 : Bool) : Bool := match g with | false => a0 | true => a1

def pred (a0 a1 c : Bool) : Bool := match sel c a0 a1 with | true => c | false => !c

def beq' (x y : Bool) : Bool := match x, y with
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

def corr (t : Bool × Bool × Bool) : Nat := bv (beq' (pred t.2.1 t.2.2 false) t.1) + bv (beq' (pred t.2.1 t.2.2 true) t.1)

/-- **The next-bit identity.** -/
theorem nb_id (g a0 a1 : Bool) :
    bv (beq' (pred a0 a1 false) g) + bv (beq' (pred a0 a1 true) g) + (bv a0 + bv a1) = 2 * bv (sel g a0 a1) + 1 := by
  cases g <;> cases a0 <;> cases a1 <;> rfl

theorem nb_sum : ∀ l : List (Bool × Bool × Bool),
    sumS corr l + sumS (fun t => bv t.2.1 + bv t.2.2) l = 2 * sumS (fun t => bv (sel t.1 t.2.1 t.2.2)) l + l.length
  | [] => rfl
  | (g, a0, a1) :: l => by
    show corr (g, a0, a1) + sumS corr l + (bv a0 + bv a1 + sumS (fun t => bv t.2.1 + bv t.2.2) l) =
      2 * (bv (sel g a0 a1) + sumS (fun t => bv (sel t.1 t.2.1 t.2.2)) l) + (l.length + 1)
    have h1 := nb_id g a0 a1
    have h2 := nb_sum l
    generalize sumS corr l = C at h2 ⊢
    generalize sumS (fun t => bv t.2.1 + bv t.2.2) l = A at h2 ⊢
    generalize sumS (fun t => bv (sel t.1 t.2.1 t.2.2)) l = S at h2 ⊢
    generalize l.length = L at h2 ⊢
    show bv (beq' (pred a0 a1 false) g) + bv (beq' (pred a0 a1 true) g) + C + (bv a0 + bv a1 + A) = _
    generalize bv (beq' (pred a0 a1 false) g) = x at h1 ⊢
    generalize bv (beq' (pred a0 a1 true) g) = y at h1 ⊢
    generalize bv a0 + bv a1 = z at h1 ⊢
    generalize bv (sel g a0 a1) = w at h1 ⊢
    calc x + y + C + (z + A) = (x + y + z) + (C + A) := by lib_nat
      _ = (2 * w + 1) + (2 * S + L) := by rw [h1, h2]
      _ = 2 * (w + S) + (L + 1) := by lib_nat

/-- **Hybrid gap gives a next-bit predictor.** -/
theorem nb_adv (l : List (Bool × Bool × Bool)) (d : Nat)
    (h : sumS (fun t => bv t.2.1 + bv t.2.2) l + d < 2 * sumS (fun t => bv (sel t.1 t.2.1 t.2.2)) l) :
    l.length + d < sumS corr l := by
  have e := nb_sum l
  generalize sumS corr l = C at e ⊢
  generalize sumS (fun t => bv t.2.1 + bv t.2.2) l = A at e h
  generalize 2 * sumS (fun t => bv (sel t.1 t.2.1 t.2.2)) l = S at e h
  generalize l.length = L at e ⊢
  have h2 : A + (L + d) < A + C := by
    refine Nat.lt_of_lt_of_le ?_ (Nat.le_of_eq (show S + L = A + C by rw [← e]; lib_nat))
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (show A + (L + d) = A + d + L by lib_nat)) (Nat.add_lt_add_right h L)
  exact Nat.lt_of_add_lt_add_left h2

end LibAccPrgNextBit

#print axioms LibAccPrgNextBit.nb_id
#print axioms LibAccPrgNextBit.nb_sum
#print axioms LibAccPrgNextBit.nb_adv

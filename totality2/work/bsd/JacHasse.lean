/-
  bsd/JacHasse.lean — T39 goal BB-1f (the Hasse bound for E32: y^2 = x^3 - x): at every odd prime p = 2m + 3,
      a_p(E32)^2 <= 4 p                                                                                 (hasse32)
  with no Frobenius endomorphism, from Jacobsthal's second moment (bsd/JacMoment):
    (p - 1) phi(-1)^2 = sum_t phi(-t^2)^2              (phi(-t^2) = (t/p) phi(-1) for t /= 0, phi(0) = 0)
                      = sum_n phi(-n)^2 (1 + (n/p))     (number of square roots, lib/SqrtCount)
                      <= 2 sum_n phi(n)^2 = 2 p (p - 1)(1 + (-1/p)) <= 4 p (p - 1),
  and a_p = -phi(-1) (bsd/ApHasse32.ap_leg, x^3 - x = x (x^2 - 1)).
    nn_add, nn_mul, nn_sq, nn_sum, nn_one_sub, nn_cancel     hand lemmas on Int.NonNeg
    phi_zero, twist_sq, tw_sum, sq_reindex, ind_flip, hasse32
  Lean 4 core plus bsd/JacMoment, bsd/ApHasse32. Proofs by hand.
-/
import bsd.JacMoment
import bsd.ApHasse32

namespace JacHasse
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibQuadSum LibChar JacTwist

theorem nn_add {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) : Int.NonNeg (a + b) := by
  cases ha with
  | mk n => cases hb with
    | mk j => exact Int.NonNeg.mk (n + j)

theorem nn_mul {a b : Int} (ha : Int.NonNeg a) (hb : Int.NonNeg b) : Int.NonNeg (a * b) := by
  cases ha with
  | mk n => cases hb with
    | mk j => exact Int.NonNeg.mk (n * j)

theorem nn_sq (a : Int) : Int.NonNeg (a * a) := by
  cases a with
  | ofNat n => exact Int.NonNeg.mk (n * n)
  | negSucc n => exact Int.NonNeg.mk (Nat.succ n * Nat.succ n)

theorem nn_sum {A : Type} (f : A → Int) (hf : ∀ x, Int.NonNeg (f x)) : ∀ l : List A, Int.NonNeg (sum ZK f l)
  | [] => Int.NonNeg.mk 0
  | x :: l => nn_add (hf x) (nn_sum f hf l)

theorem nn_one_sub (m : Nat) (n : ZN (k m)) : Int.NonNeg (1 + -1 * leg m n) := by
  rcases leg_cases m n with h | h | h
  · rw [h]; exact Int.NonNeg.mk 1
  · rw [h]; exact Int.NonNeg.mk 0
  · rw [h]; exact Int.NonNeg.mk 2

theorem nn_cancel (n : Nat) (z : Int) (h : Int.NonNeg (Int.ofNat (Nat.succ n) * z)) : Int.NonNeg z := by
  cases z with
  | ofNat j => exact Int.NonNeg.mk j
  | negSucc j => cases h

/-- **phi(0) = 0.** -/
theorem phi_zero (m : Nat) (hp : Prime1 (k m)) : phi m (znR (k m)).zero = 0 := by
  have pt : ∀ x, leg m ((znR (k m)).mul x ((znR (k m)).add ((znR (k m)).mul x x) (znR (k m)).zero)) = leg m x := by
    intro x
    by_cases hx : x = (znR (k m)).zero
    · rw [hx, show (znR (k m)).mul (znR (k m)).zero ((znR (k m)).add ((znR (k m)).mul (znR (k m)).zero (znR (k m)).zero) (znR (k m)).zero) = (znR (k m)).zero by lib_ring]
    · rw [show (znR (k m)).mul x ((znR (k m)).add ((znR (k m)).mul x x) (znR (k m)).zero) = (znR (k m)).mul x ((znR (k m)).mul x x) by lib_ring,
        leg_mul m hp, leg_sq m hp x hx]
      generalize leg m x = a
      show a * 1 = a
      lib_int
  exact (sum_ext ZK _ _ pt (allZN m)).trans (leg_sum_zero m hp)

/-- **phi(-t^2)^2 = (1 - [t = 0]) phi(-1)^2.** -/
theorem twist_sq (m : Nat) (hp : Prime1 (k m)) (t : ZN (k m)) :
    ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul t t))) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul t t)))
      = ZK.mul (ZK.add 1 (ZK.mul (-1) (indK ZK (decide (t = (znR (k m)).zero))))) (ZK.mul (phi m ((znR (k m)).neg (znR (k m)).one)) (phi m ((znR (k m)).neg (znR (k m)).one))) := by
  by_cases ht : t = (znR (k m)).zero
  · rw [decide_eq_true ht, ht,
      show (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul (znR (k m)).zero (znR (k m)).zero) = (znR (k m)).zero by lib_ring, phi_zero m hp]
    generalize (phi m ((znR (k m)).neg (znR (k m)).one)) = c
    show (0 : Int) * 0 = (1 + -1 * 1) * (c * c)
    lib_int
  · rw [decide_eq_false ht, phi_twist m hp ((znR (k m)).neg (znR (k m)).one) t ht]
    have s := leg_sq m hp t ht
    rw [leg_mul m hp] at s
    revert s
    generalize leg m t = a
    generalize (phi m ((znR (k m)).neg (znR (k m)).one)) = c
    intro s
    show a * c * (a * c) = (1 + -1 * 0) * (c * c)
    have e : a * c * (a * c) = (a * a) * (c * c) := by lib_int
    rw [e, s]
    lib_int

/-- **sum_t phi(-t^2)^2 = (p - 1) phi(-1)^2.** -/
theorem tw_sum (m : Nat) (hp : Prime1 (k m)) :
    sum ZK (fun t => ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul t t))) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul t t)))) (allZN m)
      = ZK.mul (Int.ofNat (k m)) (ZK.mul (phi m ((znR (k m)).neg (znR (k m)).one)) (phi m ((znR (k m)).neg (znR (k m)).one))) := by
  rw [sum_ext ZK _ _ (twist_sq m hp), ← sum_mul, sum_add, ← mul_sum, LibSqrt.cnt_eq]
  have h1 : sum ZK (fun _ => (1 : Int)) (allZN m) = Int.ofNat (allZN m).length := by
    generalize allZN m = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      show (1 : Int) + sum ZK (fun _ => (1 : Int)) l = Int.ofNat (l.length + 1)
      rw [ih]; show (1 : Int) + Int.ofNat l.length = Int.ofNat l.length + 1; lib_int
  rw [h1, LibJac.len_allZN m]
  generalize ZK.mul (phi m ((znR (k m)).neg (znR (k m)).one)) (phi m ((znR (k m)).neg (znR (k m)).one)) = c
  show (Int.ofNat (k m) + 1 + -1 * 1) * c = Int.ofNat (k m) * c
  generalize Int.ofNat (k m) = z
  lib_int

theorem ind_flip (m : Nat) (n t : ZN (k m)) :
    indK ZK (decide (n = (znR (k m)).mul t t)) = indK ZK (decide ((znR (k m)).mul t t = n)) := by
  by_cases h : n = (znR (k m)).mul t t
  · rw [decide_eq_true h, decide_eq_true h.symm]
  · rw [decide_eq_false h, decide_eq_false (fun e => h e.symm)]

/-- **sum_t g(t^2) = sum_n g(n)(1 + (n/p)).** -/
theorem sq_reindex (m : Nat) (hp : Prime1 (k m)) (g : ZN (k m) → Int) :
    sum ZK (fun t => g ((znR (k m)).mul t t)) (allZN m) = sum ZK (fun n => ZK.mul (1 + leg m n) (g n)) (allZN m) := by
  have e1 : ∀ t, g ((znR (k m)).mul t t)
      = sum ZK (fun n => ZK.mul (indK ZK (decide (n = (znR (k m)).mul t t))) (g n)) (allZN m) :=
    fun t => (pickK ZK (allZN m) ((znR (k m)).mul t t) (onehot_allZN m ZK ((znR (k m)).mul t t)) g).symm
  rw [sum_ext ZK _ _ e1,
    sum_swap ZK (fun t n => ZK.mul (indK ZK (decide (n = (znR (k m)).mul t t))) (g n)) (allZN m) (allZN m)]
  apply sum_ext
  intro n
  rw [← sum_mul, sum_ext ZK _ _ (fun t => ind_flip m n t), sqrt_count m hp n]

/-- **The Hasse bound for E32: a_p^2 <= 4 p.** -/
theorem hasse32 (m : Nat) (hp : Prime1 (k m)) :
    Int.NonNeg (4 * Int.ofNat (k m + 1) - Open.BSDF.ap BB1Stmt.e32 (k m + 1) * Open.BSDF.ap BB1Stmt.e32 (k m + 1)) := by
  -- the four sums
  have E1 := tw_sum m hp
  have E2 := sq_reindex m hp (fun n => ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)))
  have E3 : sum ZK (fun n => ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n))) (allZN m)
      = ZK.mul (Int.ofNat (k m + 1)) (ZK.mul (Int.ofNat (k m)) (ZK.add 1 (leg m ((znR (k m)).neg (znR (k m)).one)))) :=
    (char_sum_unit m hp LibInt.intR ((znR (k m)).neg (znR (k m)).one) (CMLegSum.neg_one_ne_zero m) (fun n => ZK.mul (phi m n) (phi m n))).trans
      (JacMoment.moment m hp)
  have B1 : Int.NonNeg (sum ZK (fun n => ZK.mul (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n))) (ZK.add 1 (ZK.mul (-1) (leg m n)))) (allZN m)) :=
    nn_sum _ (fun n => nn_mul (nn_sq (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n))) (nn_one_sub m n)) (allZN m)
  have L1 : sum ZK (fun n => ZK.mul (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n))) (ZK.add 1 (ZK.mul (-1) (leg m n)))) (allZN m)
      = ZK.add (ZK.add (sum ZK (fun n => ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n))) (allZN m)) (sum ZK (fun n => ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n))) (allZN m)))
          (ZK.mul (-1) (sum ZK (fun n => ZK.mul (1 + leg m n) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)))) (allZN m))) := by
    rw [mul_sum, ← sum_add, ← sum_add]
    apply sum_ext
    intro n
    generalize ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) = G
    generalize leg m n = l
    show G * (1 + -1 * l) = G + G + -1 * ((1 + l) * G)
    lib_int
  rw [L1, E3, ← E2, E1] at B1
  have B2 := nn_one_sub m ((znR (k m)).neg (znR (k m)).one)
  -- a_p = -phi(-1)
  have fe : ∀ x, CMLegSum.fcm m x = (znR (k m)).mul x ((znR (k m)).add ((znR (k m)).mul x x) ((znR (k m)).neg (znR (k m)).one)) := by
    intro x
    rw [ApHasse32.fcm_legF]
    unfold LibLegHasse.legF sub
    lib_ring
  have ea : Open.BSDF.ap BB1Stmt.e32 (k m + 1) = -(phi m ((znR (k m)).neg (znR (k m)).one)) := by
    rw [ApHasse32.ap_leg m hp]
    unfold phi
    rw [sum_ext ZK _ _ (fun x => congrArg (leg m) (fe x))]
  rw [ea]
  apply nn_cancel (2 * m + 1)
  show Int.NonNeg (Int.ofNat (k m) * (4 * Int.ofNat (k m + 1) - -(phi m ((znR (k m)).neg (znR (k m)).one)) * -(phi m ((znR (k m)).neg (znR (k m)).one))))
  have hk : Int.NonNeg (Int.ofNat (k m)) := Int.NonNeg.mk _
  have hP : Int.NonNeg (Int.ofNat (k m + 1)) := Int.NonNeg.mk _
  have tot := nn_add B1 (nn_mul (nn_mul (nn_mul (Int.NonNeg.mk 2 : Int.NonNeg 2) hP) hk) B2)
  have hs : Int.ofNat (k m + 1) = Int.ofNat (k m) + 1 := rfl
  rw [hs] at tot ⊢
  revert tot
  generalize (phi m ((znR (k m)).neg (znR (k m)).one)) = c
  generalize leg m ((znR (k m)).neg (znR (k m)).one) = l
  generalize Int.ofNat (k m) = z
  intro tot
  have e : z * (4 * (z + 1) - -c * -c)
      = (z + 1) * (z * (1 + l)) + (z + 1) * (z * (1 + l)) + -1 * (z * (c * c)) + 2 * (z + 1) * z * (1 + -1 * l) := by
    lib_int
  rw [e]
  exact tot

end JacHasse

#print axioms JacHasse.nn_add
#print axioms JacHasse.nn_mul
#print axioms JacHasse.nn_sq
#print axioms JacHasse.nn_sum
#print axioms JacHasse.nn_one_sub
#print axioms JacHasse.nn_cancel
#print axioms JacHasse.phi_zero
#print axioms JacHasse.twist_sq
#print axioms JacHasse.tw_sum
#print axioms JacHasse.ind_flip
#print axioms JacHasse.sq_reindex
#print axioms JacHasse.hasse32

/-
  ym/NashSeq — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l15d1): the decay of a sequence from an inequality of Nash's kind at the scales 2^j, without roots.
  u_n ≥ 0 does not increase; X_j = 4^j X_0 and v_j = 16^(−j) v_0.  The inequality at the scale j is u_n ≤ X_j (u_n − u_(n+1)) + v_j.
    run      while u > 2 v_j, every step takes at least v_j / X_j away
    step     so after 32 X_j steps from a value ≤ 32 v_j the value is ≤ 2 v_j
    dec      **u_n ≤ 2 v_j for all n ≥ N_j**, when u_0 ≤ 2 v_0 and the inequality holds at the scales up to j
    nn_le    N_j ≤ 64 X_j
  So u_n is at most of the order 1/n² as long as 4^j ≤ L², which is the decay of the probability of return in four dimensions; the inequality itself is to come from averages over blocks of side 2^j
  (not here).  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ScaleSys

namespace NashSeq

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec
open YMChain (Pos)
open SU2Char (cN)
open ScaleSys (cn_0)

def db (n : Nat) : Nat := n + n
/-- 4^j X_0 -/
def xx (x0 : Nat) : Nat → Nat
  | 0 => x0
  | j + 1 => db (db (xx x0 j))
/-- 32 X -/
def t5 (x : Nat) : Nat := db (db (db (db (db x))))
/-- the times -/
def Nn (x0 : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => Nn x0 j + t5 (xx x0 (j + 1))

/-- **the times are at most 64 X_j** -/
theorem nn_le (x0 : Nat) : ∀ j, Nn x0 j ≤ db (t5 (xx x0 j))
  | 0 => Nat.zero_le _
  | j + 1 => by
    have a : db (t5 (xx x0 j)) ≤ t5 (xx x0 (j + 1)) := Nat.le_add_right (db (t5 (xx x0 j))) (db (t5 (xx x0 j)))
    exact Nat.add_le_add (Nat.le_trans (nn_le x0 j) a) (Nat.le_refl _)

theorem c_db (n : Nat) : cN ratR (db n) = ratR.add (cN ratR n) (cN ratR n) := SU2Char.cN_add ratR n n

theorem c_t5 (n : Nat) : cN ratR (t5 n) = ratR.mul (cN ratR 32) (cN ratR n) := by
  have e : cN ratR 32 = cN ratR (t5 1) := rfl
  unfold t5 at e ⊢
  rw [e]
  repeat rw [c_db]
  have o : cN ratR 1 = ratR.one := by
    show ratR.add ratR.one ratR.zero = ratR.one
    lib_ring
  rw [o]
  generalize cN ratR n = x
  lib_ring

section
variable (u : Nat → Q) (mo : ∀ n, ratO.le (u (n + 1)) (u n))

include mo in
theorem mono (n : Nat) : ∀ k, ratO.le (u (n + k)) (u n)
  | 0 => ratO.le_refl _
  | k + 1 => ratO.le_trans _ _ _ (mo (n + k)) (mono n k)

variable (X v : Q)

include mo in
/-- **every step takes v/X away** -/
theorem run (h : ∀ n, ratO.le (u n) (ratR.add (ratR.mul X (ratR.add (u n) (ratR.neg (u (n + 1))))) v)) (n : Nat) : ∀ k,
    ratO.le (u (n + k)) (ratR.add v v) ∨ ratO.le (ratR.add (ratR.mul X (u (n + k))) (ratR.mul (cN ratR k) v)) (ratR.mul X (u n))
  | 0 => Or.inr (R2aAbs.leq ratR ratO _ _ (by
      show ratR.add (ratR.mul X (u n)) (ratR.mul ratR.zero v) = ratR.mul X (u n)
      generalize u n = a
      lib_ring))
  | k + 1 => by
    cases run h n k with
    | inl a => exact Or.inl (ratO.le_trans _ _ _ (mo (n + k)) a)
    | inr a =>
      cases ratO.le_total (u (n + k)) (ratR.add v v) with
      | inl b => exact Or.inl (ratO.le_trans _ _ _ (mo (n + k)) b)
      | inr b =>
        refine Or.inr (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (h (n + k))) (to_sub ratR ratO _ _ b)) (to_sub ratR ratO _ _ a)) ?_)
        show ratR.add (ratR.mul X (u n)) (ratR.neg (ratR.add (ratR.mul X (u (n + k + 1))) (ratR.mul (ratR.add ratR.one (cN ratR k)) v))) = _
        generalize u (n + k + 1) = p
        generalize u (n + k) = q
        generalize u n = r
        generalize cN ratR k = c
        lib_ring

end

/-- 32 v -/
theorem c32 (v : Q) : ratR.mul (cN ratR 32) v = ratR.add v (ratR.mul (cN ratR 31) v) := by
  show ratR.mul (ratR.add ratR.one (cN ratR 31)) v = _
  generalize cN ratR 31 = c
  lib_ring

section
variable (u : Nat → Q) (mo : ∀ n, ratO.le (u (n + 1)) (u n))

include mo in
/-- **one scale** -/
theorem step (x : Nat) (v : Q) (v0 : ratO.le ratR.zero v) (px : Pos ratR ratO (cN ratR x))
    (h : ∀ n, ratO.le (u n) (ratR.add (ratR.mul (cN ratR x) (ratR.add (u n) (ratR.neg (u (n + 1))))) v))
    (n : Nat) (hn : ratO.le (u n) (ratR.mul (cN ratR 32) v)) : ratO.le (u (n + t5 x)) (ratR.add v v) := by
  cases run u mo (cN ratR x) v h n (t5 x) with
  | inl a => exact a
  | inr a =>
    refine ratO.le_trans _ ratR.zero _ ?_ (nn_add ratR ratO _ _ v0 v0)
    have b := ratO.mul_nonneg _ _ px.1 (to_sub ratR ratO _ _ hn)
    have c : ratO.le ratR.zero (ratR.mul (cN ratR x) (ratR.neg (u (n + t5 x)))) := by
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b (to_sub ratR ratO _ _ a)) ?_
      rw [c_t5]
      generalize cN ratR 32 = d
      lib_ring
    have e := B2Box.nn_cancel ratR ratO _ _ px c
    refine of_cert ratR ratO _ _ _ e ?_
    lib_ring

variable (x0 : Nat) (v : Nat → Q) (v0 : ∀ j, ratO.le ratR.zero (v j)) (hv : ∀ j, v j = ratR.mul (cN ratR 16) (v (j + 1)))
  (px : Pos ratR ratO (cN ratR x0))

include px in
theorem xx_p : ∀ j, Pos ratR ratO (cN ratR (xx x0 j))
  | 0 => px
  | j + 1 => by
    have a := xx_p j
    show Pos ratR ratO (cN ratR (db (db (xx x0 j))))
    rw [c_db, c_db]
    exact LimLe.pos_add _ _ (LimLe.pos_add _ _ a a.1) (nn_add ratR ratO _ _ a.1 a.1)

include mo v0 hv px in
/-- **the decay** -/
theorem dec (h0 : ratO.le (u 0) (ratR.add (v 0) (v 0))) : ∀ j,
    (∀ i, i ≤ j → ∀ n, ratO.le (u n) (ratR.add (ratR.mul (cN ratR (xx x0 i)) (ratR.add (u n) (ratR.neg (u (n + 1))))) (v i))) →
    ∀ k, ratO.le (u (Nn x0 j + k)) (ratR.add (v j) (v j))
  | 0, _, k => by
    have a := mono u mo 0 k
    exact ratO.le_trans _ _ _ a h0
  | j + 1, h, k => by
    have a := dec h0 j (fun i hi => h i (Nat.le_trans hi (Nat.le_succ j))) 0
    have e : ratR.add (v j) (v j) = ratR.mul (cN ratR 32) (v (j + 1)) := by
      rw [hv j]
      have c : cN ratR 32 = ratR.add (cN ratR 16) (cN ratR 16) := SU2Char.cN_add ratR 16 16
      rw [c]
      generalize cN ratR 16 = d
      lib_ring
    rw [e] at a
    have b := step u mo (xx x0 (j + 1)) (v (j + 1)) (v0 _) (xx_p x0 px (j + 1)) (h (j + 1) (Nat.le_refl _)) (Nn x0 j) a
    exact ratO.le_trans _ _ _ (mono u mo (Nn x0 j + t5 (xx x0 (j + 1))) k) b
end

end NashSeq
#print axioms NashSeq.nn_le
#print axioms NashSeq.c_db
#print axioms NashSeq.c_t5
#print axioms NashSeq.mono
#print axioms NashSeq.run
#print axioms NashSeq.c32
#print axioms NashSeq.step
#print axioms NashSeq.xx_p
#print axioms NashSeq.dec

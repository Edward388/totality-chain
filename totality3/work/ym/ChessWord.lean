/-
  ym/ChessWord — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14a): the chessboard inequality on a ring of 2^k slabs, for words.
  A word is a list of two letters, a slab with the insertion (true) and a slab without it (false); val is the trace of the product of the slabs of the word.
    Cy, Rf   the hypotheses: val (u v) = val (v u), and val (u v)² ≤ val (u u') val (v v'), u' the reflected word, for u and v not empty; both are meant for symmetric kernels
    stp      F(q, r + q + r)² ≤ F(2 q, 2 r) F(0, 2 (q + r)), F(q, r) = val of q slabs with and r slabs without the insertion
    chess    **F(1, 2^k − 1)^(2^k) F(0, 2^k) ≤ F(2^k, 0) F(0, 2^k)^(2^k)**: the mean with one insertion is at most the 2^k-th root of the mean with the insertion in every slab
  It is meant for the moments of one plaquette, bounded by those of the action of the whole box, one direction after the other.  That the slabs of the Wilson action satisfy Cy and Rf
  with a given insertion is not shown here.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LimLe
import ym.CurlOp

namespace ChessWord

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec
open YMChain (Pos)

theorem can (z x y : Q) (hz : Pos ratR ratO z) (h : ratO.le (ratR.mul z x) (ratR.mul z y)) : ratO.le x y := by
  have i : ratR.mul z (invQ z) = ratR.one := mul_invQ z hz.2
  have q := ratO.mul_nonneg _ _ (SphPos.inv_pos z hz).1 (UVRec.to_sub ratR ratO _ _ h)
  have e : ratR.mul (invQ z) (ratR.add (ratR.mul z y) (ratR.neg (ratR.mul z x))) = ratR.mul (ratR.mul z (invQ z)) (ratR.add y (ratR.neg x)) := by
    generalize invQ z = j
    lib_ring
  rw [e, i, ratR.one_mul] at q
  exact UVRec.of_sub ratR ratO _ _ q

theorem c_ne (a : Bool) (u : List Bool) : a :: u ≠ [] := fun h => by cases h

theorem ap_n : ∀ u : List Bool, u ++ [] = u
  | [] => rfl
  | a :: u => congrArg (List.cons a) (ap_n u)
theorem ap_s : ∀ u v w : List Bool, (u ++ v) ++ w = u ++ (v ++ w)
  | [], _, _ => rfl
  | a :: u, v, w => congrArg (List.cons a) (ap_s u v w)

/-- the reflected word -/
def rf : List Bool → List Bool
  | [] => []
  | a :: u => rf u ++ [a]
/-- n times the letter a -/
def rp (a : Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => a :: rp a n

theorem rf_ap : ∀ u v, rf (u ++ v) = rf v ++ rf u
  | [], v => (ap_n _).symm
  | a :: u, v => by
    show rf (u ++ v) ++ [a] = rf v ++ (rf u ++ [a])
    rw [rf_ap u v, ap_s]
theorem rp_1 (a : Bool) : ∀ n, rp a n ++ [a] = a :: rp a n
  | 0 => rfl
  | n + 1 => congrArg (List.cons a) (rp_1 a n)
theorem rf_rp (a : Bool) : ∀ n, rf (rp a n) = rp a n
  | 0 => rfl
  | n + 1 => by
    show rf (rp a n) ++ [a] = _
    rw [rf_rp a n, rp_1]
    rfl
theorem rp_ad (a : Bool) (m : Nat) : ∀ n, rp a (n + m) = rp a n ++ rp a m
  | 0 => by
    rw [Nat.zero_add]
    rfl
  | n + 1 => by
    rw [Nat.succ_add]
    exact congrArg (List.cons a) (rp_ad a m n)

/-- 2^j -/
def p2 : Nat → Nat
  | 0 => 1
  | j + 1 => p2 j + p2 j
/-- 2^(j+l) − 2^j -/
def rm (j : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => p2 (j + l) + rm j l

theorem rm_p (j : Nat) : ∀ l, p2 (j + l) = p2 j + rm j l
  | 0 => rfl
  | l + 1 => by
    show p2 (j + l) + p2 (j + l) = p2 j + (p2 (j + l) + rm j l)
    have h := rm_p j l
    calc p2 (j + l) + p2 (j + l) = p2 (j + l) + (p2 j + rm j l) := congrArg (fun t => p2 (j + l) + t) h
      _ = p2 j + (p2 (j + l) + rm j l) := Nat.add_left_comm _ _ _
theorem rm_d (j : Nat) : ∀ l, rm (j + 1) l = rm j l + rm j l
  | 0 => rfl
  | l + 1 => by
    show p2 (j + 1 + l) + rm (j + 1) l = (p2 (j + l) + rm j l) + (p2 (j + l) + rm j l)
    rw [rm_d j l, Nat.succ_add]
    show (p2 (j + l) + p2 (j + l)) + (rm j l + rm j l) = _
    generalize p2 (j + l) = a
    generalize rm j l = b
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm a b b]

theorem p2_s : ∀ j, ∃ m, p2 j = m + 1
  | 0 => ⟨0, rfl⟩
  | j + 1 => by
    obtain ⟨m, e⟩ := p2_s j
    exact ⟨p2 j + m, congrArg (fun t => p2 j + t) e⟩

section
variable (val : List Bool → Q)

/-- a trace -/
def Cy : Prop := ∀ u v, val (u ++ v) = val (v ++ u)
/-- **Cauchy and Schwarz with the reflection** -/
def Rf : Prop := ∀ u v, u ≠ [] → v ≠ [] → ratO.le (ratR.mul (val (u ++ v)) (val (u ++ v))) (ratR.mul (val (u ++ rf u)) (val (v ++ rf v)))

/-- q slabs with the insertion and r without -/
def F (q r : Nat) : Q := val (rp true q ++ rp false r)

variable (hc : Cy val) (hr : Rf val)

include hc hr in
theorem stp (q r : Nat) (hq : ∃ m, q = m + 1) : ratO.le (ratR.mul (F val q (r + (q + r))) (F val q (r + (q + r)))) (ratR.mul (F val (q + q) (r + r)) (F val 0 ((q + r) + (q + r)))) := by
  have h := hr (rp true q ++ rp false r) (rp false (q + r)) (by
    obtain ⟨m, e⟩ := hq
    rw [e]
    exact c_ne _ _) (by
    obtain ⟨m, e⟩ := hq
    rw [e, Nat.succ_add]
    exact c_ne _ _)
  have e1 : (rp true q ++ rp false r) ++ rp false (q + r) = rp true q ++ rp false (r + (q + r)) := by
    rw [ap_s, ← rp_ad]
  have e2 : val ((rp true q ++ rp false r) ++ rf (rp true q ++ rp false r)) = F val (q + q) (r + r) := by
    rw [rf_ap, rf_rp, rf_rp, ap_s, ← ap_s (rp false r), ← rp_ad, hc (rp true q), ap_s, ← rp_ad, hc]
    rfl
  have e3 : rp false (q + r) ++ rf (rp false (q + r)) = rp false ((q + r) + (q + r)) := by
    rw [rf_rp, ← rp_ad]
  rw [e1, e2, e3] at h
  exact h

/-- x^(2^j) -/
def sq (x : Q) : Nat → Q
  | 0 => x
  | j + 1 => ratR.mul (sq x j) (sq x j)

theorem sq_nn (x : Q) (h : ratO.le ratR.zero x) : ∀ j, ratO.le ratR.zero (sq x j)
  | 0 => h
  | j + 1 => ratO.mul_nonneg _ _ (sq_nn x h j) (sq_nn x h j)

variable (v0 : ∀ w, ratO.le ratR.zero (val w)) (k : Nat) (z0 : Pos ratR ratO (F val 0 (p2 k)))

include hc hr v0 z0 in
theorem go : ∀ j l, j + l = k → ratO.le (ratR.mul (sq (F val 1 (rm 0 k)) j) (F val 0 (p2 k))) (ratR.mul (F val (p2 j) (rm j l)) (sq (F val 0 (p2 k)) j))
  | 0, l, h => by
    have e : l = k := (Nat.zero_add l).symm.trans h
    rw [e]
    exact ratO.le_refl _
  | j + 1, l, h => by
    have h' : j + (l + 1) = k := (Nat.succ_add j l).symm.trans h
    have i := go j (l + 1) h'
    have s := stp val hc hr (p2 j) (rm j l) (p2_s j)
    have e1 : rm j l + (p2 j + rm j l) = rm j (l + 1) := by
      rw [← rm_p j l]
      exact Nat.add_comm _ _
    have e2 : (p2 j + rm j l) + (p2 j + rm j l) = p2 k := by
      rw [← rm_p j l, ← h']
      rfl
    rw [e1, e2, ← rm_d j l] at s
    have x0 := ratO.mul_nonneg _ _ (sq_nn _ (v0 (rp true 1 ++ rp false (rm 0 k))) j) z0.1
    have y0 := ratO.mul_nonneg _ _ (v0 (rp true (p2 j) ++ rp false (rm j (l + 1)))) (sq_nn _ z0.1 j)
    have m := UVRec.to_sub ratR ratO _ _ i
    have m1 := ratO.mul_nonneg _ _ m (nn_add ratR ratO _ _ x0 y0)
    have m2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (sq_nn _ z0.1 j) (sq_nn _ z0.1 j)) (UVRec.to_sub ratR ratO _ _ s)
    refine can (F val 0 (p2 k)) _ _ z0 ?_
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ m1 m2) ?_
    show ratR.add (ratR.mul (F val 0 (p2 k)) (ratR.mul (F val (p2 j + p2 j) (rm (j + 1) l)) (ratR.mul (sq (F val 0 (p2 k)) j) (sq (F val 0 (p2 k)) j))))
      (ratR.neg (ratR.mul (F val 0 (p2 k)) (ratR.mul (ratR.mul (sq (F val 1 (rm 0 k)) j) (sq (F val 1 (rm 0 k)) j)) (F val 0 (p2 k))))) =
      ratR.add (ratR.mul (ratR.add (ratR.mul (F val (p2 j) (rm j (l + 1))) (sq (F val 0 (p2 k)) j)) (ratR.neg (ratR.mul (sq (F val 1 (rm 0 k)) j) (F val 0 (p2 k)))))
        (ratR.add (ratR.mul (sq (F val 1 (rm 0 k)) j) (F val 0 (p2 k))) (ratR.mul (F val (p2 j) (rm j (l + 1))) (sq (F val 0 (p2 k)) j))))
      (ratR.mul (ratR.mul (sq (F val 0 (p2 k)) j) (sq (F val 0 (p2 k)) j)) (ratR.add (ratR.mul (F val (p2 j + p2 j) (rm (j + 1) l)) (F val 0 (p2 k))) (ratR.neg (ratR.mul (F val (p2 j) (rm j (l + 1))) (F val (p2 j) (rm j (l + 1)))))))
    generalize F val (p2 j + p2 j) (rm (j + 1) l) = a
    generalize F val (p2 j) (rm j (l + 1)) = b
    generalize sq (F val 0 (p2 k)) j = c
    generalize sq (F val 1 (rm 0 k)) j = d
    generalize F val 0 (p2 k) = z
    lib_ring

include hc hr v0 z0 in
/-- **the chessboard inequality in one direction** -/
theorem chess : ratO.le (ratR.mul (sq (F val 1 (rm 0 k)) k) (F val 0 (p2 k))) (ratR.mul (F val (p2 k) 0) (sq (F val 0 (p2 k)) k)) := go val hc hr v0 k z0 k 0 rfl
end

end ChessWord
#print axioms ChessWord.ap_n
#print axioms ChessWord.ap_s
#print axioms ChessWord.rf_ap
#print axioms ChessWord.rp_1
#print axioms ChessWord.rf_rp
#print axioms ChessWord.rp_ad
#print axioms ChessWord.rm_p
#print axioms ChessWord.rm_d
#print axioms ChessWord.stp
#print axioms ChessWord.sq_nn
#print axioms ChessWord.go
#print axioms ChessWord.chess
#print axioms ChessWord.can
#print axioms ChessWord.p2_s
#print axioms ChessWord.c_ne

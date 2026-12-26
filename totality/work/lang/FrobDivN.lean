/-
  lang/FrobDivN — LGL Shimura step, piece E9 (#E(F_q) divides #E(F_(q^n))). With G_n = I + M + ⋯ + M^(n−1) (gs),
      I − M^n = (I − M) G_n                    entrywise                      (fac_entries)
  so det (I − M^n) = det (I − M) · det G_n (det_div, by lang/WeilPairDet.det_mul2), and the Lefschetz counts of
  lang/FrobDetN satisfy N_n = det (I − F) · det G_n (count_div): the count over F_q, det (I − F), divides the count
  over every extension F_(q^n), as the isogeny 1 − π factors 1 − π^n.
    add2, gs, step_entry, fac_entries, det_div, count_div
  Lean 4 core plus lang/FrobDetN; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobDetN

namespace FrobDivN

open DetChain LibRing FrobTrace2 WeilPairDet FrobDetN

section
variable {R : Type} (K : CRing R)

/-- the entrywise sum of two matrices. -/
def add2 (A B : M2 R) : M2 R := ⟨K.add A.a B.a, K.add A.b B.b, K.add A.c B.c, K.add A.d B.d⟩

/-- G_n = I + M + ⋯ + M^(n−1). -/
def gs (M : M2 R) : Nat → M2 R
  | 0 => ⟨K.zero, K.zero, K.zero, K.zero⟩
  | n + 1 => add2 K (gs M n) (pow2 K M n)

theorem step_entry (x y g1 g2 p1 p2 s : R) (h : K.add (K.mul x g1) (K.mul y g2) = s) :
    K.add (K.mul x (K.add g1 p1)) (K.mul y (K.add g2 p2)) = K.add s (K.add (K.mul x p1) (K.mul y p2)) := by
  rw [← h]
  lib_ring

/-- **I − M^n = (I − M) G_n, entrywise.** -/
theorem fac_entries (M : M2 R) : ∀ n,
    (mul2 K (sub2 K M) (gs K M n)).a = (sub2 K (pow2 K M n)).a ∧ (mul2 K (sub2 K M) (gs K M n)).b = (sub2 K (pow2 K M n)).b
    ∧ (mul2 K (sub2 K M) (gs K M n)).c = (sub2 K (pow2 K M n)).c ∧ (mul2 K (sub2 K M) (gs K M n)).d = (sub2 K (pow2 K M n)).d
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show K.add (K.mul (K.add K.one (K.neg M.a)) K.zero) (K.mul (K.neg M.b) K.zero) = K.add K.one (K.neg K.one)
      lib_ring
    · show K.add (K.mul (K.add K.one (K.neg M.a)) K.zero) (K.mul (K.neg M.b) K.zero) = K.neg K.zero
      lib_ring
    · show K.add (K.mul (K.neg M.c) K.zero) (K.mul (K.add K.one (K.neg M.d)) K.zero) = K.neg K.zero
      lib_ring
    · show K.add (K.mul (K.neg M.c) K.zero) (K.mul (K.add K.one (K.neg M.d)) K.zero) = K.add K.one (K.neg K.one)
      lib_ring
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := fac_entries M n
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (step_entry K (K.add K.one (K.neg M.a)) (K.neg M.b) (gs K M n).a (gs K M n).c
        (pow2 K M n).a (pow2 K M n).c _ h1).trans ?_
      show K.add (K.add K.one (K.neg (pow2 K M n).a))
          (K.add (K.mul (K.add K.one (K.neg M.a)) (pow2 K M n).a) (K.mul (K.neg M.b) (pow2 K M n).c))
        = K.add K.one (K.neg (K.add (K.mul M.a (pow2 K M n).a) (K.mul M.b (pow2 K M n).c)))
      lib_ring
    · refine (step_entry K (K.add K.one (K.neg M.a)) (K.neg M.b) (gs K M n).b (gs K M n).d
        (pow2 K M n).b (pow2 K M n).d _ h2).trans ?_
      show K.add (K.neg (pow2 K M n).b)
          (K.add (K.mul (K.add K.one (K.neg M.a)) (pow2 K M n).b) (K.mul (K.neg M.b) (pow2 K M n).d))
        = K.neg (K.add (K.mul M.a (pow2 K M n).b) (K.mul M.b (pow2 K M n).d))
      lib_ring
    · refine (step_entry K (K.neg M.c) (K.add K.one (K.neg M.d)) (gs K M n).a (gs K M n).c
        (pow2 K M n).a (pow2 K M n).c _ h3).trans ?_
      show K.add (K.neg (pow2 K M n).c)
          (K.add (K.mul (K.neg M.c) (pow2 K M n).a) (K.mul (K.add K.one (K.neg M.d)) (pow2 K M n).c))
        = K.neg (K.add (K.mul M.c (pow2 K M n).a) (K.mul M.d (pow2 K M n).c))
      lib_ring
    · refine (step_entry K (K.neg M.c) (K.add K.one (K.neg M.d)) (gs K M n).b (gs K M n).d
        (pow2 K M n).b (pow2 K M n).d _ h4).trans ?_
      show K.add (K.add K.one (K.neg (pow2 K M n).d))
          (K.add (K.mul (K.neg M.c) (pow2 K M n).b) (K.mul (K.add K.one (K.neg M.d)) (pow2 K M n).d))
        = K.add K.one (K.neg (K.add (K.mul M.c (pow2 K M n).b) (K.mul M.d (pow2 K M n).d)))
      lib_ring

/-- **det (I − M^n) = det (I − M) · det G_n.** -/
theorem det_div (M : M2 R) (n : Nat) : det K (sub2 K (pow2 K M n)) = K.mul (det K (sub2 K M)) (det K (gs K M n)) := by
  obtain ⟨h1, h2, h3, h4⟩ := fac_entries K M n
  have e : det K (sub2 K (pow2 K M n)) = det K (mul2 K (sub2 K M) (gs K M n)) := by
    show K.add (K.mul (sub2 K (pow2 K M n)).a (sub2 K (pow2 K M n)).d)
        (K.neg (K.mul (sub2 K (pow2 K M n)).b (sub2 K (pow2 K M n)).c))
      = K.add (K.mul (mul2 K (sub2 K M) (gs K M n)).a (mul2 K (sub2 K M) (gs K M n)).d)
        (K.neg (K.mul (mul2 K (sub2 K M) (gs K M n)).b (mul2 K (sub2 K M) (gs K M n)).c))
    rw [h1, h2, h3, h4]
  rw [e, det_mul2 K (sub2 K M) (gs K M n)]

/-- **N_n = det (I − F) · det G_n: the count over F_q divides the count over F_(q^n).** -/
theorem count_div (M : M2 R) (q : R) (hq : det K M = q) (N : Nat → R)
    (hN : ∀ n, N n = K.add (K.add K.one (powR K q n)) (K.neg (tr K (pow2 K M n)))) (n : Nat) :
    N n = K.mul (det K (sub2 K M)) (det K (gs K M n)) :=
  (count_is_det K M q hq N hN n).trans (det_div K M n)

end

end FrobDivN

#print axioms FrobDivN.add2
#print axioms FrobDivN.gs
#print axioms FrobDivN.step_entry
#print axioms FrobDivN.fac_entries
#print axioms FrobDivN.det_div
#print axioms FrobDivN.count_div

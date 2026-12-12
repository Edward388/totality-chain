/-
  stmt/clay/RExpE — T45C-b5a (algebraic half): the n-th approximation of exp(r X) (GaugeGrp.rmExp) for X in the
  Lie algebra of SU(2) (Ent X) is ci C_n + X S_n entrywise, with the scalar partial sums
      C_n = sum_{e <= n} r_n^e p_e / e!,   S_n = sum_{e <= n} r_n^e q_e / e!
  and X^e = p_e I + q_e X (stmt/clay/PowSU2).  For delta = det X = 1 these are the cos and sin partial sums.
  Lean 4 core only, no axioms.
-/
import stmt.clay.PowSU2

namespace Open.YangMillsC.RExpE

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.TanSU2 Open.YangMillsC.PowSU2 LibRing

/-- the scalar series of exp(r X) at step n: (C_n, S_n) -/
def cS (X : LM) (r : RS) (n : Nat) : Q :=
  qsumR (fun e => qdiv (mulQ (qpow (r n) e) (pq X e).1) (qN (factN e))) (n + 1)
def sS (X : LM) (r : RS) (n : Nat) : Q :=
  qsumR (fun e => qdiv (mulQ (qpow (r n) e) (pq X e).2) (qN (factN e))) (n + 1)

theorem sum_re (X : LM) (e : Ent X) (x : Q) (i j : Nat) (hi : i < 2) (hj : j < 2) : ∀ m,
    qsumR (fun e => qdiv (mulQ (qpow x e) (lmPow 2 X e i j).1) (qN (factN e))) m =
      ratR.add (ratR.mul (ci i j) (qsumR (fun e => qdiv (mulQ (qpow x e) (pq X e).1) (qN (factN e))) m))
        (ratR.mul (X i j).1 (qsumR (fun e => qdiv (mulQ (qpow x e) (pq X e).2) (qN (factN e))) m))
  | 0 => by show ratR.zero = ratR.add (ratR.mul (ci i j) ratR.zero) (ratR.mul (X i j).1 ratR.zero); lib_ring
  | m + 1 => by
    show ratR.add (qsumR _ m) (ratR.mul (ratR.mul (qpow x m) (lmPow 2 X m i j).1) (invQ (qN (factN m)))) =
      ratR.add (ratR.mul (ci i j) (ratR.add (qsumR _ m) (ratR.mul (ratR.mul (qpow x m) (pq X m).1) (invQ (qN (factN m))))))
        (ratR.mul (X i j).1 (ratR.add (qsumR _ m) (ratR.mul (ratR.mul (qpow x m) (pq X m).2) (invQ (qN (factN m))))))
    rw [sum_re X e x i j hi hj m, (pow_form X e m i j hi hj).1]
    lib_ring

theorem sum_im (X : LM) (e : Ent X) (x : Q) (i j : Nat) (hi : i < 2) (hj : j < 2) : ∀ m,
    qsumR (fun e => qdiv (mulQ (qpow x e) (lmPow 2 X e i j).2) (qN (factN e))) m =
      ratR.mul (X i j).2 (qsumR (fun e => qdiv (mulQ (qpow x e) (pq X e).2) (qN (factN e))) m)
  | 0 => by show ratR.zero = ratR.mul (X i j).2 ratR.zero; lib_ring
  | m + 1 => by
    show ratR.add (qsumR _ m) (ratR.mul (ratR.mul (qpow x m) (lmPow 2 X m i j).2) (invQ (qN (factN m)))) =
      ratR.mul (X i j).2 (ratR.add (qsumR _ m) (ratR.mul (ratR.mul (qpow x m) (pq X m).2) (invQ (qN (factN m)))))
    rw [sum_im X e x i j hi hj m, (pow_form X e m i j hi hj).2]
    lib_ring

/-- **the entries of exp(r X), step by step** -/
theorem rmExp_form (X : LM) (e : Ent X) (r : RS) (i j : Nat) (hi : i < 2) (hj : j < 2) (n : Nat) :
    (rmExp 2 r X i j).1 n = ratR.add (ratR.mul (ci i j) (cS X r n)) (ratR.mul (X i j).1 (sS X r n)) ∧
    (rmExp 2 r X i j).2 n = ratR.mul (X i j).2 (sS X r n) :=
  ⟨sum_re X e (r n) i j hi hj (n + 1), sum_im X e (r n) i j hi hj (n + 1)⟩

end Open.YangMillsC.RExpE

#print axioms Open.YangMillsC.RExpE.sum_re
#print axioms Open.YangMillsC.RExpE.sum_im
#print axioms Open.YangMillsC.RExpE.rmExp_form

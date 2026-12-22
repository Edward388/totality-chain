/-
  lang/FrobCount1 — LGL Shimura step, piece E9 (curve case): for genus one the count over F_q determines the counts
  over every F_(q^n). If N_n = 1 + q^n − tr(M^n) and N'_n = 1 + q^n − tr(M'^n) with det M = det M' = q (the Lefschetz
  form of lang/FrobTrace2) and N_1 = N'_1, then tr M = tr M' (tr_of_count) and N_n = N'_n for every n (count_det).
    tr_of_count, count_det
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace FrobCount1

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- **N_1 = N'_1 forces tr M = tr M'.** -/
theorem tr_of_count (M M' : M2 R) (q : R) (N N' : Nat → R)
    (hN : ∀ n, N n = K.add (K.add K.one (powR K q n)) (K.neg (tr K (pow2 K M n))))
    (hN' : ∀ n, N' n = K.add (K.add K.one (powR K q n)) (K.neg (tr K (pow2 K M' n))))
    (h1 : N 1 = N' 1) : tr K M = tr K M' := by
  have e1 : tr K M = K.add (K.add K.one (powR K q 1)) (K.neg (N 1)) := by
    rw [hN 1, tr_pow K M 1]
    show tr K M = K.add (K.add K.one (powR K q 1)) (K.neg (K.add (K.add K.one (powR K q 1)) (K.neg (tr K M))))
    lib_ring
  have e2 : tr K M' = K.add (K.add K.one (powR K q 1)) (K.neg (N' 1)) := by
    rw [hN' 1, tr_pow K M' 1]
    show tr K M' = K.add (K.add K.one (powR K q 1)) (K.neg (K.add (K.add K.one (powR K q 1)) (K.neg (tr K M'))))
    lib_ring
  rw [e1, e2, h1]

/-- **equal counts over F_q give equal counts over every F_(q^n).** -/
theorem count_det (M M' : M2 R) (q : R) (hq : det K M = q) (hq' : det K M' = q) (N N' : Nat → R)
    (hN : ∀ n, N n = K.add (K.add K.one (powR K q n)) (K.neg (tr K (pow2 K M n))))
    (hN' : ∀ n, N' n = K.add (K.add K.one (powR K q n)) (K.neg (tr K (pow2 K M' n))))
    (h1 : N 1 = N' 1) (n : Nat) : N n = N' n := by
  rw [hN n, hN' n, tr_pow_eq K M M' (tr_of_count K M M' q N N' hN hN' h1) (hq.trans hq'.symm) n]

end

end FrobCount1

#print axioms FrobCount1.tr_of_count
#print axioms FrobCount1.count_det

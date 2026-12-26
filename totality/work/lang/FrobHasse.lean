/-
  lang/FrobHasse — LGL Shimura step, piece E9 (Hasse's bound from positivity of the degree form). For the Frobenius
  matrix F (tr F = a, det F = q) and scalars m, n,
      det (m I − n F) = m² − m n a + n² q                                    (det_lin)
  is the degree of the isogeny m − n π, a number of points (a natural number). If every such degree is the image
  of a natural number, then at (m, n) = (a, 2)
      4 q = a² + d   for a natural number d                                  (hasse_disc)
  i.e. a² ≤ 4q, the Hasse–Weil bound |a| ≤ 2√q, by the structural route (the curve-free statement of lang/HasseBoundP,
  which proves the bound for the CM curves from character sums).
    lin2, det_lin, hasse_disc
  Lean 4 core plus lang/FrobTrace2 and lang/GalCohVan (natural numbers in R); proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2
import lang.GalCohVan

namespace FrobHasse

open DetChain LibRing FrobTrace2 GalCohVan

section
variable {R : Type} (K : CRing R)

/-- m I − n M. -/
def lin2 (m n : R) (M : M2 R) : M2 R :=
  ⟨K.add m (K.neg (K.mul n M.a)), K.neg (K.mul n M.b), K.neg (K.mul n M.c), K.add m (K.neg (K.mul n M.d))⟩

/-- **det (m I − n M) = m² − m n tr M + n² det M.** -/
theorem det_lin (m n : R) (M : M2 R) :
    det K (lin2 K m n M) = K.add (K.add (K.mul m m) (K.neg (K.mul (K.mul m n) (tr K M)))) (K.mul (K.mul n n) (det K M)) := by
  show K.add (K.mul (K.add m (K.neg (K.mul n M.a))) (K.add m (K.neg (K.mul n M.d))))
      (K.neg (K.mul (K.neg (K.mul n M.b)) (K.neg (K.mul n M.c))))
    = K.add (K.add (K.mul m m) (K.neg (K.mul (K.mul m n) (K.add M.a M.d))))
      (K.mul (K.mul n n) (K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c))))
  lib_ring

/-- **if every degree det (m I − n F) is a natural number, then 4q = a² + d with d natural.** -/
theorem hasse_disc (M : M2 R) (a q : R) (ha : tr K M = a) (hq : det K M = q)
    (hpos : ∀ m n : R, Exists fun d : Nat => det K (lin2 K m n M) = nR K d) :
    Exists fun d : Nat => K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) q = K.add (K.mul a a) (nR K d) := by
  obtain ⟨d, hd⟩ := hpos a (K.add K.one K.one)
  rw [det_lin K a (K.add K.one K.one) M, ha, hq] at hd
  refine ⟨d, ?_⟩
  rw [← hd]
  lib_ring

end

end FrobHasse

#print axioms FrobHasse.lin2
#print axioms FrobHasse.det_lin
#print axioms FrobHasse.hasse_disc

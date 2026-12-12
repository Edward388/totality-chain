/-
  ym/SReal — T45, G35b-2 (step D2k): the Chebyshev sum with real data is real, S_n((y,0), (z,0)) = (S_n(y,z), 0) in
  CxRing, and with z = −1 it is the SU(2) character polynomial: S_n(y, −1) = ChiBound.c y n. Lean 4 core only, no axioms.
-/
import ym.TraceCheb
import ym.ChiBound

namespace SReal

open DetChain LibRing LibSum CxPair ChebSum

variable {R : Type} (K : CRing R)

abbrev CK := CxRing.ring K

theorem S_real (y z : R) : ∀ n, S (CK K) (y, K.zero) (z, K.zero) n = (S K y z n, K.zero)
  | 0 => by rw [S_zero, S_zero]; rfl
  | 1 => by rw [S_one, S_one]
  | n + 2 => by
    rw [S_rec, S_rec, S_real y z (n + 1), S_real y z n]
    show cadd K (cmul K (y, K.zero) (S K y z (n + 1), K.zero)) (cmul K (z, K.zero) (S K y z n, K.zero)) = _
    dsimp only [cadd, cmul]; congr 1 <;> lib_ring

theorem S_chi (y : R) : ∀ n, S K y (K.neg K.one) n = ChiBound.c K y n
  | 0 => by rw [S_zero, ChiBound.c0]
  | 1 => by rw [S_one, ChiBound.c1]
  | n + 2 => by
    rw [S_rec, ChiBound.c_rec, S_chi y (n + 1), S_chi y n]; lib_ring

end SReal

#print axioms SReal.S_real
#print axioms SReal.S_chi

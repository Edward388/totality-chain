/-
  lib/PtMapCheb.lean — T46 shared library: the Chebyshev polynomials over the integers map to those over
  any commutative ring K with decidable equality under castZ : Int → K (lib/CastZ), via lib/PtMap:
    castZ_one'           castZ 1 = 1
    mapT_twoT            φ 2 = 2
    mapZ_T               castZ (T_n over Int) = T_n over K
    mapZ_U               castZ (U_n over Int) = U_n over K
  So integer computations of T_n, U_n (by decide) transfer to every ring.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtMapMonic
import lib.CastZ

namespace LibPtMapCheb
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtCheb LibPtCG LibPtMap
  LibInt

variable {R : Type} [DecidableEq R] (K : CRing R)

omit [DecidableEq R] in
theorem castZ_one' : castZ K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring

omit [DecidableEq R] in
theorem hZadd (a b : Int) : castZ K (intR.add a b) = K.add (castZ K a) (castZ K b) := LibCastZ.castZ_add K a b
omit [DecidableEq R] in
theorem hZmul (a b : Int) : castZ K (intR.mul a b) = K.mul (castZ K a) (castZ K b) := LibCastZ.castZ_mul K a b
omit [DecidableEq R] in
theorem hZneg (a : Int) : castZ K (intR.neg a) = K.neg (castZ K a) := LibCastZ.castZ_neg K a
omit [DecidableEq R] in
theorem hZzero : castZ K intR.zero = K.zero := rfl
omit [DecidableEq R] in
theorem hZone : castZ K intR.one = K.one := castZ_one' K

theorem mapT_twoT : mapT intR K (castZ K) (twoT intR) = twoT K := by
  show mapT intR K (castZ K) ((polyR intR).add (polyR intR).one (polyR intR).one) = (polyR K).add (polyR K).one (polyR K).one
  rw [mapT_add intR K _ (hZadd K) (hZzero K), mapT_one intR K _ (hZzero K) (hZone K)]

theorem mapT_step (A B : Pt intR) :
    mapT intR K (castZ K) ((polyR intR).add ((polyR intR).mul (Xp intR) ((polyR intR).mul (twoT intR) A)) ((polyR intR).neg B))
      = (polyR K).add ((polyR K).mul (Xp K) ((polyR K).mul (twoT K) (mapT intR K (castZ K) A)))
          ((polyR K).neg (mapT intR K (castZ K) B)) := by
  rw [mapT_add intR K _ (hZadd K) (hZzero K), mapT_neg intR K _ (hZneg K) (hZzero K),
    mapT_mul intR K _ (hZadd K) (hZmul K) (hZzero K), mapT_mul intR K _ (hZadd K) (hZmul K) (hZzero K),
    mapT_X intR K _ (hZzero K) (hZone K), mapT_twoT]

theorem mapZ_T_pair : ∀ n : Nat, mapT intR K (castZ K) (Tt intR n) = Tt K n ∧
    mapT intR K (castZ K) (Tt intR (n + 1)) = Tt K (n + 1)
  | 0 => ⟨mapT_one intR K _ (hZzero K) (hZone K), mapT_X intR K _ (hZzero K) (hZone K)⟩
  | n + 1 => by
    have ih := mapZ_T_pair n
    refine ⟨ih.2, ?_⟩
    rw [Tt_rec intR n, Tt_rec K n, mapT_step, ih.1, ih.2]

/-- **castZ (T_n over Int) = T_n.** -/
theorem mapZ_T (n : Nat) : mapT intR K (castZ K) (Tt intR n) = Tt K n := (mapZ_T_pair K n).1

theorem mapZ_U_pair : ∀ n : Nat, mapT intR K (castZ K) (Ut intR n) = Ut K n ∧
    mapT intR K (castZ K) (Ut intR (n + 1)) = Ut K (n + 1)
  | 0 => by
    refine ⟨mapT_one intR K _ (hZzero K) (hZone K), ?_⟩
    rw [Ut_one, Ut_one, mapT_mul intR K _ (hZadd K) (hZmul K) (hZzero K), mapT_X intR K _ (hZzero K) (hZone K),
      mapT_twoT]
  | n + 1 => by
    have ih := mapZ_U_pair n
    refine ⟨ih.2, ?_⟩
    rw [Ut_rec intR n, Ut_rec K n, mapT_step, ih.1, ih.2]

/-- **castZ (U_n over Int) = U_n.** -/
theorem mapZ_U (n : Nat) : mapT intR K (castZ K) (Ut intR n) = Ut K n := (mapZ_U_pair K n).1

end LibPtMapCheb

#print axioms LibPtMapCheb.castZ_one'
#print axioms LibPtMapCheb.hZadd
#print axioms LibPtMapCheb.hZmul
#print axioms LibPtMapCheb.hZneg
#print axioms LibPtMapCheb.hZzero
#print axioms LibPtMapCheb.hZone
#print axioms LibPtMapCheb.mapT_twoT
#print axioms LibPtMapCheb.mapT_step
#print axioms LibPtMapCheb.mapZ_T_pair
#print axioms LibPtMapCheb.mapZ_T
#print axioms LibPtMapCheb.mapZ_U_pair
#print axioms LibPtMapCheb.mapZ_U

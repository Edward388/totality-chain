/-
  lib/PtFrob.lean — T46 shared library: the Frobenius on the polynomial ring R[x] of lib/PolyCRing when
  castN K p = 0 (p = k + 1 prime).
    castN_polyR    castN (R[x]) n = Cp (castN n)
    char_polyR     castN (R[x]) p = 0
    frobT_add      (f + g)^p = f^p + g^p   in R[x]
    frob_neg       (−a)^p = −a^p           in R   (every p, including p = 2)
    frobT_sub      (f − g)^p = f^p − g^p   in R[x]
    frobT          f^p = f^φ(x^p),  φ a = a^p coefficientwise (mapT of lib/PtMap)
    frobT_fixed    if every coefficient is fixed by a ↦ a^p then f^p = f(x^p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtMapCheb
import lib.Frob

namespace LibPtFrob
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyEv LibPtComp LibPtMap LibPtMapComp LibPtPow

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem castN_polyR : ∀ n : Nat, castN (polyR K) n = Cp K (castN K n)
  | 0 => (Cp_zero K).symm
  | n + 1 => by
    show (polyR K).add (polyR K).one (castN (polyR K) n) = Cp K (castN K (n + 1))
    rw [castN_polyR n, Cp_castN_succ]

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hc in
theorem char_polyR : castN (polyR K) (k + 1) = (polyR K).zero := by
  rw [castN_polyR, hc, Cp_zero]

include hp hc in
/-- **(f + g)^p = f^p + g^p in R[x].** -/
theorem frobT_add (f g : Pt K) :
    pw (polyR K) ((polyR K).add f g) (k + 1) = (polyR K).add (pw (polyR K) f (k + 1)) (pw (polyR K) g (k + 1)) :=
  LibFrob.frob_add (polyR K) k hp (char_polyR K k hc) f g

omit [DecidableEq R] in
include hp hc in
/-- (−a)^p = −a^p, from (a + (−a))^p = 0. -/
theorem frob_neg (a : R) : pw K (K.neg a) (k + 1) = K.neg (pw K a (k + 1)) := by
  have h := LibFrob.frob_add K k hp hc a (K.neg a)
  have h0 : pw K (K.add a (K.neg a)) (k + 1) = K.zero := by
    show K.mul (pw K (K.add a (K.neg a)) k) (K.add a (K.neg a)) = K.zero
    generalize pw K (K.add a (K.neg a)) k = u; lib_ring
  rw [h0] at h
  have e : K.neg (pw K a (k + 1)) = K.add (K.neg (pw K a (k + 1))) (K.add (pw K a (k + 1)) (pw K (K.neg a) (k + 1))) := by
    rw [← h]; generalize pw K a (k + 1) = u; lib_ring
  rw [e]; generalize pw K a (k + 1) = u; generalize pw K (K.neg a) (k + 1) = v; lib_ring

include hp hc in
theorem frobT_neg (f : Pt K) : pw (polyR K) ((polyR K).neg f) (k + 1) = (polyR K).neg (pw (polyR K) f (k + 1)) :=
  frob_neg (polyR K) k hp (char_polyR K k hc) f

include hp hc in
/-- (f − g)^p = f^p − g^p in R[x]. -/
theorem frobT_sub (f g : Pt K) :
    pw (polyR K) (sub (polyR K) f g) (k + 1) = sub (polyR K) (pw (polyR K) f (k + 1)) (pw (polyR K) g (k + 1)) := by
  show pw (polyR K) ((polyR K).add f ((polyR K).neg g)) (k + 1) = (polyR K).add _ ((polyR K).neg _)
  rw [frobT_add K k hp hc, frobT_neg K k hp hc]

/-- The coefficient map a ↦ a^p. -/
def fr (a : R) : R := pw K a (k + 1)

omit [DecidableEq R] in
theorem fr_zero : fr K k K.zero = K.zero := by
  show K.mul (pw K K.zero k) K.zero = K.zero; generalize pw K K.zero k = u; lib_ring

theorem Cp_pw (c : R) : ∀ n : Nat, pw (polyR K) (Cp K c) n = Cp K (pw K c n)
  | 0 => rfl
  | n + 1 => by
    show (polyR K).mul (pw (polyR K) (Cp K c) n) (Cp K c) = Cp K (K.mul (pw K c n) c)
    rw [Cp_pw c n, LibPtChebDemo.Cp_mul]

include hp hc in
theorem frobT_list : ∀ l : List R,
    pw (polyR K) (emb K l) (k + 1) = compT K (pw (polyR K) (Xp K) (k + 1)) (emb K (l.map (fr K k)))
  | [] => by
    show pw (polyR K) (polyR K).zero (k + 1) = (polyR K).zero
    show (polyR K).mul (pw (polyR K) (polyR K).zero k) (polyR K).zero = (polyR K).zero
    generalize pw (polyR K) (polyR K).zero k = u; lib_ring
  | c :: l => by
    rw [LibPtFactor.emb_cons, frobT_add K k hp hc, LibEuler.mul_pw_r, frobT_list l, Cp_pw,
      show (c :: l).map (fr K k) = fr K k c :: l.map (fr K k) from rfl, LibPtCompMonic.compT_cons]
    rfl

include hp hc in
/-- **Frobenius on R[x]: f^p = f^φ(x^p),** φ a = a^p on the coefficients. -/
theorem frobT (f : Pt K) :
    pw (polyR K) f (k + 1) = compT K (pw (polyR K) (Xp K) (k + 1)) (mapT K K (fr K k) f) := by
  rw [← LibPtDomain.emb_self K f, frobT_list K k hp hc, mapT_emb K K (fr K k) (fr_zero K k)]

include hp hc in
/-- If every coefficient a of f satisfies a^p = a (e.g. coefficients in 𝔽_p) then f^p = f(x^p). -/
theorem frobT_fixed (f : Pt K) (hf : ∀ j, fr K k (cf K f.1 j) = cf K f.1 j) :
    pw (polyR K) f (k + 1) = compT K (pw (polyR K) (Xp K) (k + 1)) f := by
  have e : mapT K K (fr K k) f = f := by
    show emb K (f.1.map (fr K k)) = f
    exact (emb_ext K _ f.1 (fun j => by rw [LibResMap.cf_map K K (fr K k) (fr_zero K k)]; exact hf j)).trans
      (LibPtDomain.emb_self K f)
  rw [frobT K k hp hc, e]

end LibPtFrob

#print axioms LibPtFrob.castN_polyR
#print axioms LibPtFrob.char_polyR
#print axioms LibPtFrob.frobT_add
#print axioms LibPtFrob.frob_neg
#print axioms LibPtFrob.frobT_neg
#print axioms LibPtFrob.frobT_sub
#print axioms LibPtFrob.fr_zero
#print axioms LibPtFrob.Cp_pw
#print axioms LibPtFrob.frobT_list
#print axioms LibPtFrob.frobT
#print axioms LibPtFrob.frobT_fixed

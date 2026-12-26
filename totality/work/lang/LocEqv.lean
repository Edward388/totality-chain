/-
  lang/LocEqv — LGL Shimura step, piece E2 (sections over a basic open D(f) as fractions x / f^n). Two fractions are
  equal on D(f) when
      LocEq (x, n) (y, m)  :⇔  ∃ k, f^k (x f^m − y f^n) = 0.
  This is an equivalence relation (loc_refl, loc_symm, loc_trans; for transitivity the witness is k + l + m with
      f^(k+l) f^m (x f^p − z f^n) = f^l f^p · f^k (x f^m − y f^n) + f^k f^n · f^l (y f^p − z f^m)),
  and multiplying numerator and denominator by f does not change the section (loc_shift): the structure sheaf on
  D(f) is the localization R_f, the object the gluing lemmas lang/ZarGlueN and lang/CechHpN are about.
    LocEq, loc_refl, loc_symm, key, loc_trans, loc_shift
  Lean 4 core plus lang/FrobBase (powers); proofs by hand (lib_ring), no axioms.
-/
import lang.FrobBase

namespace LocEqv

open DetChain LibRing FrobTrace2 FrobBase

section
variable {R : Type} (K : CRing R)

/-- x / f^n = y / f^m on D(f). -/
def LocEq (f x y : R) (n m : Nat) : Prop :=
  Exists fun k : Nat => K.mul (powR K f k) (K.add (K.mul x (powR K f m)) (K.neg (K.mul y (powR K f n)))) = K.zero

theorem loc_refl (f x : R) (n : Nat) : LocEq K f x x n n :=
  ⟨0, by
    show K.mul K.one (K.add (K.mul x (powR K f n)) (K.neg (K.mul x (powR K f n)))) = K.zero
    lib_ring⟩

theorem loc_symm (f x y : R) (n m : Nat) (h : LocEq K f x y n m) : LocEq K f y x m n := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have e : K.mul (powR K f k) (K.add (K.mul y (powR K f n)) (K.neg (K.mul x (powR K f m))))
      = K.neg (K.mul (powR K f k) (K.add (K.mul x (powR K f m)) (K.neg (K.mul y (powR K f n))))) := by lib_ring
  rw [e, hk]
  lib_ring

/-- the transitivity identity, with the powers as atoms. -/
theorem key (fk fl fm fn fp x y z : R) :
    K.mul (K.mul (K.mul fk fl) fm) (K.add (K.mul x fp) (K.neg (K.mul z fn)))
      = K.add (K.mul (K.mul fl fp) (K.mul fk (K.add (K.mul x fm) (K.neg (K.mul y fn)))))
          (K.mul (K.mul fk fn) (K.mul fl (K.add (K.mul y fp) (K.neg (K.mul z fm))))) := by
  lib_ring

theorem loc_trans (f x y z : R) (n m p : Nat) (h1 : LocEq K f x y n m) (h2 : LocEq K f y z m p) :
    LocEq K f x z n p := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  refine ⟨k + l + m, ?_⟩
  rw [pow_addR K f (k + l) m, pow_addR K f k l,
    key K (powR K f k) (powR K f l) (powR K f m) (powR K f n) (powR K f p) x y z, hk, hl]
  lib_ring

/-- **x / f^n = (f x) / f^(n+1).** -/
theorem loc_shift (f x : R) (n : Nat) : LocEq K f x (K.mul f x) n (n + 1) :=
  ⟨0, by
    show K.mul K.one (K.add (K.mul x (K.mul f (powR K f n))) (K.neg (K.mul (K.mul f x) (powR K f n)))) = K.zero
    lib_ring⟩

end

end LocEqv

#print axioms LocEqv.LocEq
#print axioms LocEqv.loc_refl
#print axioms LocEqv.loc_symm
#print axioms LocEqv.key
#print axioms LocEqv.loc_trans
#print axioms LocEqv.loc_shift

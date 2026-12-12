/-
  lang/PolyEv — evaluation of an integer polynomial at an element x of ℤ[y] (Horner form), as a ring map ℤ[y] → ℤ[y],
  and the composition numerator hcomp f s 1 as the evaluation f(s) (P1j tool J3a).
    evT, cst_zero, cst_one                         f(x) = c₀ + x (c₁ + x (…))
    ev_add, ev_sc, ev_mul, ev_zero_list, ev_peq    evaluation respects addZ, scZ, mulZ and coefficientwise equality
    E, E_nz, E_add, E_mul, E_one, E_Y, E_pw, E_gs  the ring map a ↦ a(x) on ℤ[y]; y ↦ x
    hcomp_ev1, hcomp_E                             nz (hcomp f s 1) = f(s)
  Lean 4 core plus lang/FpPoly, lang/CycAut; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.FpPoly
import lang.CycAut

namespace PolyEv

open NumField ZPDeg ZPRing PDiv CycAut GalFin

/-- f(x), Horner form. -/
def evT (x : T) : ZP → T
  | [] => polyR.zero
  | c :: f => polyR.add (cst c) (polyR.mul x (evT x f))

theorem cst_zero : cst 0 = polyR.zero := rfl

theorem cst_one : cst 1 = polyR.one := rfl

theorem ev_add (x : T) : ∀ f g : ZP, evT x (addZ f g) = polyR.add (evT x f) (evT x g)
  | [], g => by
    show evT x g = polyR.add polyR.zero (evT x g)
    lib_ring
  | a :: f, [] => by
    show evT x (a :: f) = polyR.add (evT x (a :: f)) polyR.zero
    lib_ring
  | a :: f, b :: g => by
    show polyR.add (cst (a + b)) (polyR.mul x (evT x (addZ f g)))
      = polyR.add (polyR.add (cst a) (polyR.mul x (evT x f))) (polyR.add (cst b) (polyR.mul x (evT x g)))
    rw [ev_add x f g, FpPoly.cst_addF]
    lib_ring

theorem ev_sc (x : T) (c : Int) : ∀ f : ZP, evT x (scZ c f) = polyR.mul (cst c) (evT x f)
  | [] => by
    show polyR.zero = polyR.mul (cst c) polyR.zero
    lib_ring
  | a :: f => by
    show polyR.add (cst (c * a)) (polyR.mul x (evT x (scZ c f)))
      = polyR.mul (cst c) (polyR.add (cst a) (polyR.mul x (evT x f)))
    rw [ev_sc x c f, cst_mul]
    lib_ring

theorem ev_mul (x : T) (g : ZP) : ∀ f : ZP, evT x (mulZ f g) = polyR.mul (evT x f) (evT x g)
  | [] => by
    show polyR.zero = polyR.mul polyR.zero (evT x g)
    lib_ring
  | a :: f => by
    show evT x (addZ (scZ a g) (0 :: mulZ f g)) = polyR.mul (polyR.add (cst a) (polyR.mul x (evT x f))) (evT x g)
    rw [ev_add, ev_sc]
    show polyR.add (polyR.mul (cst a) (evT x g)) (polyR.add (cst 0) (polyR.mul x (evT x (mulZ f g)))) = _
    rw [ev_mul x g f, cst_zero]
    lib_ring

theorem ev_zero_list (x : T) : ∀ f : ZP, (∀ i, cf f i = 0) → evT x f = polyR.zero
  | [], _ => rfl
  | a :: f, h => by
    have ha : a = 0 := h 0
    show polyR.add (cst a) (polyR.mul x (evT x f)) = polyR.zero
    rw [ha, cst_zero, ev_zero_list x f (fun i => h (i + 1))]
    lib_ring

theorem ev_peq (x : T) : ∀ f g : ZP, PEq f g → evT x f = evT x g
  | [], g, h => (ev_zero_list x g (fun i => (h i).symm.trans (cf_nil i))).symm
  | a :: f, [], h => ev_zero_list x (a :: f) (fun i => (h i).trans (cf_nil i))
  | a :: f, b :: g, h => by
    have hab : a = b := h 0
    show polyR.add (cst a) (polyR.mul x (evT x f)) = polyR.add (cst b) (polyR.mul x (evT x g))
    rw [hab, ev_peq x f g (fun i => h (i + 1))]

/-- the ring map a ↦ a(x). -/
def E (x a : T) : T := evT x a.1

theorem E_nz (x : T) (p : ZP) : E x (nz p) = evT x p := ev_peq x _ _ (cf_nz p)

theorem E_add (x a b : T) : E x (polyR.add a b) = polyR.add (E x a) (E x b) :=
  (ev_peq x _ _ (cf_nz (addZ a.1 b.1))).trans (ev_add x a.1 b.1)

theorem E_mul (x a b : T) : E x (polyR.mul a b) = polyR.mul (E x a) (E x b) :=
  (ev_peq x _ _ (cf_nz (mulZ a.1 b.1))).trans (ev_mul x b.1 a.1)

theorem E_one (x : T) : E x polyR.one = polyR.one := by
  show polyR.add (cst 1) (polyR.mul x polyR.zero) = polyR.one
  rw [cst_one]
  lib_ring

theorem E_Y (x : T) : E x Y = x := by
  show polyR.add (cst 0) (polyR.mul x (polyR.add (cst 1) (polyR.mul x polyR.zero))) = x
  rw [cst_zero, cst_one]
  lib_ring

theorem E_zero (x : T) : E x polyR.zero = polyR.zero := rfl

theorem E_pw (x f : T) : ∀ n, E x (Frobenius.pw polyR f n) = Frobenius.pw polyR (E x f) n
  | 0 => E_one x
  | n + 1 => by
    show E x (polyR.mul (Frobenius.pw polyR f n) f) = polyR.mul (Frobenius.pw polyR (E x f) n) (E x f)
    rw [E_mul, E_pw x f n]

theorem E_gs (x f : T) : ∀ n, E x (gs polyR f n) = gs polyR (E x f) n
  | 0 => E_zero x
  | n + 1 => by
    show E x (polyR.add (gs polyR f n) (Frobenius.pw polyR f n)) = polyR.add (gs polyR (E x f) n) (Frobenius.pw polyR (E x f) n)
    rw [E_add, E_gs x f n, E_pw]

/-- **nz (hcompAux s 1 f i) = s^i · f(s)**. -/
theorem hcomp_ev1 (s : ZP) : ∀ (f : ZP) (i : Nat), nz (hcompAux s (Int.ofNat 1) f i)
    = polyR.mul (Frobenius.pw polyR (nz s) i) (evT (nz s) f)
  | [], i => by
    show polyR.zero = polyR.mul (Frobenius.pw polyR (nz s) i) polyR.zero
    lib_ring
  | c :: f, i => by
    show nz (addZ (scZ (c * Int.ofNat 1 ^ f.length) (powZ s i)) (hcompAux s (Int.ofNat 1) f (i + 1)))
      = polyR.mul (Frobenius.pw polyR (nz s) i) (polyR.add (cst c) (polyR.mul (nz s) (evT (nz s) f)))
    rw [nz_add, nz_sc, nz_pow, hcomp_ev1 s f (i + 1), CycAut.ipow1, (by lib_int : c * 1 = c)]
    show polyR.add (polyR.mul (cst c) (Frobenius.pw polyR (nz s) i))
        (polyR.mul (polyR.mul (Frobenius.pw polyR (nz s) i) (nz s)) (evT (nz s) f)) = _
    lib_ring

/-- **nz (hcomp f s 1) = f(s)**. -/
theorem hcomp_E (f : ZP) (s : ZP) : nz (hcomp f s (Int.ofNat 1)) = evT (nz s) f :=
  (hcomp_ev1 s f 0).trans (by
    show polyR.mul polyR.one (evT (nz s) f) = _
    lib_ring)

end PolyEv

#print axioms PolyEv.evT
#print axioms PolyEv.cst_zero
#print axioms PolyEv.cst_one
#print axioms PolyEv.ev_add
#print axioms PolyEv.ev_sc
#print axioms PolyEv.ev_mul
#print axioms PolyEv.ev_zero_list
#print axioms PolyEv.ev_peq
#print axioms PolyEv.E
#print axioms PolyEv.E_nz
#print axioms PolyEv.E_add
#print axioms PolyEv.E_mul
#print axioms PolyEv.E_one
#print axioms PolyEv.E_Y
#print axioms PolyEv.E_zero
#print axioms PolyEv.E_pw
#print axioms PolyEv.E_gs
#print axioms PolyEv.hcomp_ev1
#print axioms PolyEv.hcomp_E

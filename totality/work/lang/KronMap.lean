/-
  lang/KronMap — integer polynomial arithmetic as ring-list arithmetic, and division by a monic polynomial along a
  ring map (Kronecker's factorisation over ℤ, TowerExists step T4, number-field route, step K6b-1). The division
  lang/MonicDiv.divM only adds, multiplies and negates, so it commutes with any ring map φ (RHom of found/Mot55);
  with φ the cast ℤ → ℚ, the remainder of f by an integer monic g over ℚ is the cast of the remainder over ℤ.
    addZ_eq, scZ_eq, mulZ_eq    NumField.addZ, scZ, mulZ are Mot58 addR, scal, mulR over intR
    cf_eq, peq_ext, ext_peq     NumField.cf is Mot57 coef over intR; PEq is Ext over intR
    len_map                     map keeps the length
    lastD_map, zerosL_map, redL_map
                                φ commutes with the pieces of divM
    divM_map                    divM (φ g) (φ p) = (φ q, φ r) for divM g p = (q, r)
    rem_map                     the remainder part of divM_map
  Lean 4 core plus lang/MonicDiv, lang/NumField and found/Mot55; proofs by hand, no axioms.
-/
import lang.MonicDiv
import lang.NumField
import found.Mot55
import lib.IntRing

namespace KronMap

open DetChain (CRing)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR)
open MonicDiv (lastD redL zerosL divM)
open NumField (ZP cf PEq addZ scZ mulZ)
open LibInt (intR)

theorem addZ_eq : ∀ p q : ZP, addZ p q = addR intR p q
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => congrArg (List.cons (a + b)) (addZ_eq p q)

theorem scZ_eq (c : Int) (p : ZP) : scZ c p = scal intR c p := rfl

theorem mulZ_eq : ∀ p q : ZP, mulZ p q = mulR intR p q
  | [], _ => rfl
  | a :: p, q => (addZ_eq (scZ a q) (0 :: mulZ p q)).trans
      (congrArg (fun t => addR intR (scZ a q) (0 :: t)) (mulZ_eq p q))

theorem cf_eq : ∀ (p : ZP) (i : Nat), cf p i = coef intR p i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: p, i + 1 => cf_eq p i

theorem peq_ext (p q : ZP) (h : PEq p q) : Ext intR p q := fun i =>
  (cf_eq p i).symm.trans ((h i).trans (cf_eq q i))

theorem ext_peq (p q : ZP) (h : Ext intR p q) : PEq p q := fun i =>
  (cf_eq p i).trans ((h i).trans (cf_eq q i).symm)

theorem len_map {A B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

section
variable {R S : Type} (K : CRing R) (L : CRing S) (φ : RHom K L)

theorem lastD_map : ∀ (d : R) (l : List R), φ.f (lastD d l) = lastD (φ.f d) (l.map φ.f)
  | _, [] => rfl
  | _, a :: l => lastD_map a l

theorem zerosL_map : ∀ n : Nat, (zerosL K n).map φ.f = zerosL L n
  | 0 => rfl
  | n + 1 => by
    show φ.f K.zero :: (zerosL K n).map φ.f = L.zero :: zerosL L n
    rw [φ.zero, zerosL_map n]

theorem redL_map (t : R) : ∀ s g : List R, (redL K t s g).map φ.f = redL L (φ.f t) (s.map φ.f) (g.map φ.f)
  | s0 :: s, g0 :: g => by
    show φ.f (K.add s0 (K.neg (K.mul t g0))) :: (redL K t s g).map φ.f
      = L.add (φ.f s0) (L.neg (L.mul (φ.f t) (φ.f g0))) :: redL L (φ.f t) (s.map φ.f) (g.map φ.f)
    rw [φ.add, φ.neg, φ.mul, redL_map t s g]
  | [], g0 :: g => by
    show φ.f (K.neg (K.mul t g0)) :: (redL K t [] g).map φ.f
      = L.neg (L.mul (φ.f t) (φ.f g0)) :: redL L (φ.f t) (([] : List R).map φ.f) (g.map φ.f)
    rw [φ.neg, φ.mul, redL_map t [] g]
  | [], [] => rfl
  | _ :: _, [] => rfl

/-- **division by a monic polynomial commutes with ring maps**. -/
theorem divM_map (g : List R) : ∀ p : List R,
    divM L (g.map φ.f) (p.map φ.f) = ((divM K g p).1.map φ.f, (divM K g p).2.map φ.f)
  | [] => by
    show ([], zerosL L (g.map φ.f).length) = ([], (zerosL K g.length).map φ.f)
    rw [zerosL_map K L φ, len_map]
  | c :: p => by
    have ih := divM_map g p
    show (lastD (φ.f c) (divM L (g.map φ.f) (p.map φ.f)).2 :: (divM L (g.map φ.f) (p.map φ.f)).1,
        redL L (lastD (φ.f c) (divM L (g.map φ.f) (p.map φ.f)).2)
          (φ.f c :: (divM L (g.map φ.f) (p.map φ.f)).2) (g.map φ.f)) = _
    rw [ih]
    show (lastD (φ.f c) ((divM K g p).2.map φ.f) :: (divM K g p).1.map φ.f,
        redL L (lastD (φ.f c) ((divM K g p).2.map φ.f)) ((c :: (divM K g p).2).map φ.f) (g.map φ.f))
      = (φ.f (lastD c (divM K g p).2) :: (divM K g p).1.map φ.f,
        (redL K (lastD c (divM K g p).2) (c :: (divM K g p).2) g).map φ.f)
    rw [redL_map K L φ, lastD_map K L φ]

theorem rem_map (g p : List R) : (divM L (g.map φ.f) (p.map φ.f)).2 = (divM K g p).2.map φ.f :=
  congrArg Prod.snd (divM_map K L φ g p)

end

end KronMap

#print axioms KronMap.addZ_eq
#print axioms KronMap.scZ_eq
#print axioms KronMap.mulZ_eq
#print axioms KronMap.cf_eq
#print axioms KronMap.peq_ext
#print axioms KronMap.ext_peq
#print axioms KronMap.len_map
#print axioms KronMap.lastD_map
#print axioms KronMap.zerosL_map
#print axioms KronMap.redL_map
#print axioms KronMap.divM_map
#print axioms KronMap.rem_map

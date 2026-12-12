/-
  lang/KronDivZ — the divisibility test of an integer candidate factor (Kronecker's factorisation over ℤ, TowerExists
  step T4, number-field route, step K6b-3). For a monic G = g ++ [1] with integer coefficients, divTest g f checks
  that the remainder of f by G over ℤ (lang/MonicDiv.divM) is zero. It is sound (the quotient times G is f) and
  complete (if h·G = f then the test passes: cast to ℚ, lang/KronRemQ.rem_zero over the field ℚ, cast back).
    castH                  the cast ℤ → ℚ as a ring map (found/Mot55.RHom)
    map_app1               (g ++ [a]).map φ = g.map φ ++ [φ a]
    allZB, allZB_of, of_allZB
                           the zero test of all entries, and its meaning Ext l []
    rem_zero_Z             h·G = f (PEq) ⇒ the remainder of f by G over ℤ has all coefficients 0
    divTest                allZB of the remainder
    divTest_sound          divTest g f ⇒ (quotient)·G = f (PEq)
    divTest_complete       h·G = f (PEq) ⇒ divTest g f
  Lean 4 core plus lang/KronCast, lang/KronMap, lang/KronRemQ and lang/FactorRoot; proofs by hand, no axioms.
-/
import lang.KronCast
import lang.KronMap
import lang.KronRemQ
import lang.FactorRoot
import lib.RingTac

namespace KronDivZ

open DetChain (CRing)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_trans)
open Found.Mot58 (addR mulR coef_add)
open MonicDiv (divM divM_ext)
open NumField (ZP cf PEq mulZ)
open LibInt (intR)
open LibRat (Q ratR)
open KronCast (castQ castQ_add castQ_mul castQ_neg castQ_zero castQ_inj and_tt and_left and_right)
open KronMap (mulZ_eq cf_eq)
open RatFieldT (isZI isZI_sound ratFT)

/-- the cast ℤ → ℚ as a ring map. -/
def castH : RHom intR ratR where
  f := castQ
  add := castQ_add
  mul := castQ_mul
  neg := castQ_neg
  zero := castQ_zero
  one := rfl

theorem map_app1 {A B : Type} (f : A → B) (a : A) : ∀ g : List A, (g ++ [a]).map f = g.map f ++ [f a]
  | [] => rfl
  | b :: g => congrArg (List.cons (f b)) (map_app1 f a g)

/-- all entries are 0 (zero test isZI). -/
def allZB : List Int → Bool
  | [] => true
  | a :: l => isZI a && allZB l

theorem allZB_of : ∀ l : List Int, Ext intR l [] → allZB l = true
  | [], _ => rfl
  | a :: l, h =>
    have ha : a = 0 := h 0
    and_tt (isZI a) (allZB l) ((congrArg isZI ha).trans rfl) (allZB_of l (fun i => h (i + 1)))

theorem of_allZB : ∀ l : List Int, allZB l = true → Ext intR l []
  | [], _ => fun _ => rfl
  | a :: l, h => fun i => match i with
    | 0 => isZI_sound a (and_left (isZI a) (allZB l) h)
    | j + 1 => of_allZB l (and_right (isZI a) (allZB l) h) j

/-- **the remainder of a multiple of a monic integer polynomial is 0 over ℤ**. -/
theorem rem_zero_Z (g h f : ZP) (e : PEq (mulZ h (g ++ [1])) f) : Ext intR (divM intR g f).2 [] := by
  have e1 : Ext intR (mulR intR h (g ++ [1])) f := fun i =>
    (congrArg (fun t => coef intR t i) (mulZ_eq h (g ++ [1]))).symm.trans
      ((cf_eq _ i).symm.trans ((e i).trans (cf_eq f i)))
  have e2 : Ext ratR ((mulR intR h (g ++ [1])).map castQ) (f.map castQ) :=
    FactorRoot.map_ext intR ratR castH _ _ e1
  have e3 : Ext ratR (mulR ratR (h.map castQ) (g.map castQ ++ [ratR.one])) (f.map castQ) := by
    have m := FactorRoot.map_mulR intR ratR castH (g ++ [1]) h
    rw [map_app1] at m
    exact ext_trans ratR _ _ _ (ext_symm ratR _ _ m) e2
  have e4 := KronRemQ.rem_zero ratR ratFT (g.map castQ) (h.map castQ) (f.map castQ) e3
  have e5 : (divM ratR (g.map castQ) (f.map castQ)).2 = (divM intR g f).2.map castQ :=
    KronMap.rem_map intR ratR castH g f
  rw [e5] at e4
  exact fun i => castQ_inj _ 0 ((FactorRoot.coef_mapH intR ratR castH _ i).symm.trans (e4 i))

/-- the divisibility test: the remainder of f by g ++ [1] is zero. -/
def divTest (g f : ZP) : Bool := allZB (divM intR g f).2

theorem add_zero_i (x : Int) : intR.add x intR.zero = x := by lib_ring

/-- **soundness**: a passed test gives f = q·(g ++ [1]). -/
theorem divTest_sound (g f : ZP) (ht : divTest g f = true) : PEq (mulZ (divM intR g f).1 (g ++ [1])) f := by
  have hr := of_allZB _ ht
  have E : Ext intR (mulR intR (divM intR g f).1 (g ++ [1])) f := fun i => by
    have d := divM_ext intR g f i
    rw [coef_add, hr i] at d
    exact (add_zero_i _).symm.trans d.symm
  exact fun i => (cf_eq _ i).trans ((congrArg (fun t => coef intR t i) (mulZ_eq _ (g ++ [1]))).trans
    ((E i).trans (cf_eq f i).symm))

/-- **completeness**: if h·(g ++ [1]) = f then the test passes. -/
theorem divTest_complete (g h f : ZP) (e : PEq (mulZ h (g ++ [1])) f) : divTest g f = true :=
  allZB_of _ (rem_zero_Z g h f e)

end KronDivZ

#print axioms KronDivZ.castH
#print axioms KronDivZ.map_app1
#print axioms KronDivZ.allZB
#print axioms KronDivZ.allZB_of
#print axioms KronDivZ.of_allZB
#print axioms KronDivZ.rem_zero_Z
#print axioms KronDivZ.divTest
#print axioms KronDivZ.add_zero_i
#print axioms KronDivZ.divTest_sound
#print axioms KronDivZ.divTest_complete

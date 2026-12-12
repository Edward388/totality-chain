/-
  T333 piece Mot15. found/Mot15 -- ideals are closed under sums and polynomial multiples, and
  equality in the local ring is transitive (definition ladder toward intersection numbers, the
  standard conjectures and motives).

  Products of polynomials can be rearranged up to equal coefficients (pc commutativity, pa
  associativity, pl left exchange, with congruences cl, cr). An ideal is closed under sums
  (inId_add, combining coefficient lists entrywise) and under multiples by any polynomial
  (inId_mul). For fractions a, b, c regular at pt with s1 (a b' - b a') and s2 (b c' - c b') in the
  ideal of V, the polynomial s1 s2 b' (a c' - c a') has the same coefficients as
  (s2 c') s1 (a b' - b a') + (s1 a') s2 (b c' - c b') (trans_identity), so it lies in the ideal and
  LocEq is transitive (locEq_trans). With Mot13, LocEq is an equivalence relation on the fractions.
    * addL;
    * pc, pa, pl, g1, g2, g3, split_coeff, app_assoc', mulP_app_l, comb_addL, inId_add, mulP_nil,
      comb_mul, inId_mul, trans_identity, locEq_trans.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot14

namespace Found.Mot15

open DetChain (CRing)
open Found.Mot1 (Fld Mon Pol coeff PEq addP mulT mulP coeff_add peq_trans peq_symm)
open Found.Mot2 (InId)
open Found.Mot8 (AffVar)
open Found.Mot9 (evalP)
open Found.Mot10 (negP Frac fld_nozd evalP_mulP)
open Found.Mot12 (LocEq)
open Found.Mot13 (coeff_negP coeff_mulP_appR coeff_mulP_negR inId_peq)
open Found.Mot14 (coeff_mulP_comm coeff_mulP_assoc mul_congr_l mul_congr_r)

section
variable {R : Type} (K : CRing R)

theorem pc (x y : Pol R) : PEq K (mulP K x y) (mulP K y x) := fun e => coeff_mulP_comm K e x y
theorem pa (x y z : Pol R) : PEq K (mulP K (mulP K x y) z) (mulP K x (mulP K y z)) := fun e => coeff_mulP_assoc K e x y z

theorem pl (x y z : Pol R) : PEq K (mulP K x (mulP K y z)) (mulP K y (mulP K x z)) :=
  peq_trans K _ _ _ (peq_symm K _ _ (pa K x y z))
    (peq_trans K _ _ _ (mul_congr_l K _ _ z (pc K x y)) (pa K y x z))

theorem g1 (s1 s2 u w : Pol R) : PEq K (mulP K (mulP K s2 u) (mulP K s1 w)) (mulP K s1 (mulP K s2 (mulP K u w))) :=
  peq_trans K _ _ _ (pa K s2 u (mulP K s1 w))
    (peq_trans K _ _ _ (mul_congr_r K s2 _ _ (pl K u s1 w)) (pl K s2 s1 (mulP K u w)))

theorem g2 (s1 s2 b w : Pol R) : PEq K (mulP K (mulP K (mulP K s1 s2) b) w) (mulP K s1 (mulP K s2 (mulP K b w))) :=
  peq_trans K _ _ _ (pa K (mulP K s1 s2) b w) (pa K s1 s2 (mulP K b w))

theorem g3 (s1 a s2 w : Pol R) : PEq K (mulP K (mulP K s1 a) (mulP K s2 w)) (mulP K s1 (mulP K s2 (mulP K a w))) :=
  peq_trans K _ _ _ (pa K s1 a (mulP K s2 w)) (mul_congr_r K s1 _ _ (pl K a s2 w))

/-- Both sides brought to s1 (s2 w) with w rearranged. -/
theorem ss (s1 s2 w w' : Pol R) (h : PEq K w w') : PEq K (mulP K s1 (mulP K s2 w)) (mulP K s1 (mulP K s2 w')) :=
  mul_congr_r K s1 _ _ (mul_congr_r K s2 _ _ h)

/-- A product with a difference, split at the level of coefficients. -/
theorem split_coeff (e : Mon) (U s x y : Pol R) :
    coeff K e (mulP K U (mulP K s (addP x (negP K y)))) =
      K.add (coeff K e (mulP K U (mulP K s x))) (K.neg (coeff K e (mulP K U (mulP K s y)))) := by
  have h : PEq K (mulP K s (addP x (negP K y))) (addP (mulP K s x) (negP K (mulP K s y))) := fun m => by
    rw [coeff_mulP_appR, coeff_mulP_negR, coeff_add, coeff_negP]
  rw [mul_congr_r K U _ _ h e, coeff_mulP_appR, coeff_mulP_negR]

theorem app_assoc' {A : Type} : forall (a b c : List A), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc' a b c)

theorem mulP_app_l (g : Pol R) : forall c d : Pol R, mulP K (c ++ d) g = mulP K c g ++ mulP K d g
  | [], _ => rfl
  | t :: c, d => by
    show mulT K t g ++ mulP K (c ++ d) g = (mulT K t g ++ mulP K c g) ++ mulP K d g
    rw [mulP_app_l g c d, app_assoc']

/-- Entrywise sum of two coefficient lists. -/
def addL : List (Pol R) -> List (Pol R) -> List (Pol R)
  | [], [] => []
  | [], d :: ds => d :: ds
  | c :: cs, [] => c :: cs
  | c :: cs, d :: ds => addP c d :: addL cs ds

theorem comb_addL (e : Mon) : forall (gs cs ds : List (Pol R)),
    coeff K e (InId.comb K (addL cs ds) gs) = K.add (coeff K e (InId.comb K cs gs)) (coeff K e (InId.comb K ds gs))
  | [], [], [] => (K.zero_add K.zero).symm
  | [], [], _ :: _ => (K.zero_add K.zero).symm
  | [], _ :: _, [] => (K.zero_add K.zero).symm
  | [], _ :: _, _ :: _ => (K.zero_add K.zero).symm
  | _ :: _, [], [] => (K.zero_add K.zero).symm
  | _ :: _, [], _ :: _ => (K.zero_add _).symm
  | _ :: _, _ :: _, [] => (DetChain.add_zero' K _).symm
  | g :: gs, c :: cs, d :: ds => by
    show coeff K e (addP (mulP K (addP c d) g) (InId.comb K (addL cs ds) gs)) =
      K.add (coeff K e (addP (mulP K c g) (InId.comb K cs gs))) (coeff K e (addP (mulP K d g) (InId.comb K ds gs)))
    have hm : coeff K e (mulP K (addP c d) g) = K.add (coeff K e (mulP K c g)) (coeff K e (mulP K d g)) := by
      have q : mulP K (addP c d) g = addP (mulP K c g) (mulP K d g) := mulP_app_l K g c d
      rw [q, coeff_add]
    rw [coeff_add, comb_addL e gs cs ds, coeff_add, coeff_add, hm, DetChain.add_mid4 K]

theorem inId_add (gs : List (Pol R)) (f g : Pol R) (hf : InId K gs f) (hg : InId K gs g) : InId K gs (addP f g) := by
  have ⟨cs, ef⟩ := hf
  have ⟨ds, eg⟩ := hg
  exact Exists.intro (addL cs ds) (fun e => by rw [coeff_add, ef e, eg e, comb_addL])

theorem mulP_nil : forall h : Pol R, mulP K h [] = []
  | [] => rfl
  | _ :: h => mulP_nil h

theorem comb_mul (e : Mon) (h : Pol R) : forall (cs gs : List (Pol R)),
    coeff K e (mulP K h (InId.comb K cs gs)) = coeff K e (InId.comb K (cs.map (mulP K h)) gs)
  | [], _ => by show coeff K e (mulP K h []) = coeff K e []; rw [mulP_nil]
  | _ :: _, [] => by show coeff K e (mulP K h []) = coeff K e []; rw [mulP_nil]
  | c :: cs, g :: gs => by
    show coeff K e (mulP K h (addP (mulP K c g) (InId.comb K cs gs))) =
      coeff K e (addP (mulP K (mulP K h c) g) (InId.comb K (cs.map (mulP K h)) gs))
    rw [coeff_mulP_appR, coeff_add, comb_mul e h cs gs, coeff_mulP_assoc]

theorem inId_mul (gs : List (Pol R)) (h f : Pol R) (hf : InId K gs f) : InId K gs (mulP K h f) := by
  have ⟨cs, e⟩ := hf
  exact Exists.intro (cs.map (mulP K h)) (fun m => by rw [<- comb_mul, mul_congr_r K h _ _ e m])

/-- s1 s2 b' (a c' - c a') = (s2 c') s1 (a b' - b a') + (s1 a') s2 (b c' - c b'), coefficientwise. -/
theorem trans_identity (s1 s2 a a' b b' c c' : Pol R) :
    PEq K (mulP K (mulP K (mulP K s1 s2) b') (addP (mulP K a c') (negP K (mulP K c a'))))
      (addP (mulP K (mulP K s2 c') (mulP K s1 (addP (mulP K a b') (negP K (mulP K b a')))))
            (mulP K (mulP K s1 a') (mulP K s2 (addP (mulP K b c') (negP K (mulP K c b')))))) := by
  intro e
  -- the three rearrangements
  have i1 : coeff K e (mulP K (mulP K s2 c') (mulP K s1 (mulP K b a'))) =
      coeff K e (mulP K (mulP K s1 a') (mulP K s2 (mulP K b c'))) := by
    have l := peq_trans K _ _ _ (g1 K s1 s2 c' (mulP K b a'))
      (ss K s1 s2 _ _ (peq_trans K _ _ _ (pl K c' b a') (mul_congr_r K b _ _ (pc K c' a'))))
    have r := peq_trans K _ _ _ (g3 K s1 a' s2 (mulP K b c')) (ss K s1 s2 _ _ (pl K a' b c'))
    exact (l e).trans (r e).symm
  have i2 : coeff K e (mulP K (mulP K s2 c') (mulP K s1 (mulP K a b'))) =
      coeff K e (mulP K (mulP K (mulP K s1 s2) b') (mulP K a c')) := by
    have l := peq_trans K _ _ _ (g1 K s1 s2 c' (mulP K a b'))
      (ss K s1 s2 _ _ (peq_trans K _ _ _ (pl K c' a b') (mul_congr_r K a _ _ (pc K c' b'))))
    have r := peq_trans K _ _ _ (g2 K s1 s2 b' (mulP K a c')) (ss K s1 s2 _ _ (pl K b' a c'))
    exact (l e).trans (r e).symm
  have i3 : coeff K e (mulP K (mulP K s1 a') (mulP K s2 (mulP K c b'))) =
      coeff K e (mulP K (mulP K (mulP K s1 s2) b') (mulP K c a')) := by
    have l := peq_trans K _ _ _ (g3 K s1 a' s2 (mulP K c b')) (ss K s1 s2 _ _ (pl K a' c b'))
    have r := peq_trans K _ _ _ (g2 K s1 s2 b' (mulP K c a'))
      (ss K s1 s2 _ _ (peq_trans K _ _ _ (pl K b' c a') (mul_congr_r K c _ _ (pc K b' a'))))
    exact (l e).trans (r e).symm
  rw [coeff_mulP_appR, coeff_mulP_negR, coeff_add, split_coeff, split_coeff, i1, i2, i3]
  -- (L1 - X) + (X - L2) = L1 - L2
  generalize coeff K e (mulP K (mulP K (mulP K s1 s2) b') (mulP K a c')) = L1
  generalize coeff K e (mulP K (mulP K (mulP K s1 s2) b') (mulP K c a')) = L2
  generalize coeff K e (mulP K (mulP K s1 a') (mulP K s2 (mulP K b c'))) = X
  rw [K.add_assoc, <- K.add_assoc (K.neg X) X, DetChain.add_neg' K, K.zero_add]

end

section
variable {R : Type} (F : Fld R)

theorem locEq_trans (V : AffVar (R := R)) (pt : List R) (a b c : Frac F pt)
    (h1 : LocEq F V pt a b) (h2 : LocEq F V pt b c) : LocEq F V pt a c := by
  have ⟨s1, hs1, I1⟩ := h1
  have ⟨s2, hs2, I2⟩ := h2
  refine Exists.intro (mulP F.toCRing (mulP F.toCRing s1 s2) b.den) (And.intro ?_ ?_)
  · rw [evalP_mulP, evalP_mulP]
    exact fld_nozd F _ _ (fld_nozd F _ _ hs1 hs2) b.den_ne
  · apply inId_peq F.toCRing _ _ _ (trans_identity F.toCRing s1 s2 a.num a.den b.num b.den c.num c.den)
    exact inId_add F.toCRing _ _ _ (inId_mul F.toCRing _ _ _ I1) (inId_mul F.toCRing _ _ _ I2)

end

end Found.Mot15

#print axioms Found.Mot15.pc
#print axioms Found.Mot15.pa
#print axioms Found.Mot15.pl
#print axioms Found.Mot15.g1
#print axioms Found.Mot15.g2
#print axioms Found.Mot15.g3
#print axioms Found.Mot15.ss
#print axioms Found.Mot15.split_coeff
#print axioms Found.Mot15.app_assoc'
#print axioms Found.Mot15.mulP_app_l
#print axioms Found.Mot15.comb_addL
#print axioms Found.Mot15.inId_add
#print axioms Found.Mot15.mulP_nil
#print axioms Found.Mot15.comb_mul
#print axioms Found.Mot15.inId_mul
#print axioms Found.Mot15.trans_identity
#print axioms Found.Mot15.locEq_trans

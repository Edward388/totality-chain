/-
  T333 piece Mot18. found/Mot18 -- moving a point to the origin is a ring map up to equal
  coefficients, and it carries ideals to ideals (definition ladder toward intersection numbers,
  the standard conjectures and motives).

  A coefficient of a polynomial with its exponents renamed by g is a linear form in the polynomial
  (coeff_map), so lifting variables respects equal coefficients (lift_congr); lifting commutes with
  products on the nose (lift_mul). Powers add (pow_add), the shifted monomial of m + m' is the
  product of the shifted monomials (shM_add), and so the shift sends products to products
  (shP_mul), sums to sums (shP_app) and respects equal coefficients (shP_congr, a coefficient of
  shP c p being a linear form in p). Hence an element of the ideal of V, shifted, lies in the ideal
  of the shifted variety (inId_shift).
    * sel_scal, coeff_map, lift_congr, lift_mulT, lift_app, lift_mul, one_l, one_r, pow_add,
      const_mul, shM_add, coeff_scal, shP_mulT, shP_app, shP_mul, coeff_shP, shP_congr,
      shP_comb, inId_shift.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot17

namespace Found.Mot18

open DetChain (CRing)
open Found.Mot1 (Mon Pol coeff PEq addP addV mulT mulP coeff_add peq_trans peq_symm natEqL)
open Found.Mot2 (InId)
open Found.Mot8 (AffVar)
open Found.Mot13 (onePol coeff_one_mul coeff_mulT_one coeff_mulP_appR)
open Found.Mot14 (linP dlt linP_peq mul_congr_l mul_congr_r coeff_mulT_scale)
open Found.Mot15 (pc pa mulP_app_l mulP_nil app_assoc')
open Found.Mot16 (r4)
open Found.Mot17 (liftP powP shM shP shV linX hd0 tl mul_one')

section
variable {R : Type} (K : CRing R)

theorem sel_scal (c : Bool) (a : R) :
    Found.Mot1.coeff.selC c a K.zero = K.mul a (Found.Mot1.coeff.selC c K.one K.zero) := by
  cases c with
  | true => exact (mul_one' K a).symm
  | false => exact (DetChain.mul_zero K a).symm

theorem coeff_map (g : Mon -> Mon) (e : Mon) : forall S : Pol R,
    coeff K e (S.map (fun t => (t.1, g t.2))) = linP K (fun m => dlt K e (g m)) S
  | [] => rfl
  | t :: S => by
    show K.add (Found.Mot1.coeff.selC (natEqL (g t.2) e) t.1 K.zero) (coeff K e (S.map (fun t => (t.1, g t.2)))) =
      K.add (K.mul t.1 (Found.Mot1.coeff.selC (natEqL (g t.2) e) K.one K.zero)) (linP K (fun m => dlt K e (g m)) S)
    rw [sel_scal, coeff_map g e S]

theorem lift_congr (S S' : Pol R) (h : PEq K S S') : PEq K (liftP S) (liftP S') := fun e =>
  (coeff_map K (fun m => 0 :: m) e S).trans
    ((linP_peq K _ S S' h).trans (coeff_map K (fun m => 0 :: m) e S').symm)

theorem lift_mulT (t : R × Mon) : forall Y : Pol R, liftP (mulT K t Y) = mulT K (t.1, 0 :: t.2) (liftP Y)
  | [] => rfl
  | _ :: Y => congrArg (List.cons _) (lift_mulT t Y)

theorem lift_app : forall A B : Pol R, liftP (A ++ B) = liftP A ++ liftP B
  | [], _ => rfl
  | _ :: A, B => congrArg (List.cons _) (lift_app A B)

theorem lift_mul (Y : Pol R) : forall X : Pol R, liftP (mulP K X Y) = mulP K (liftP X) (liftP Y)
  | [] => rfl
  | t :: X => by
    show liftP (mulT K t Y ++ mulP K X Y) = mulT K (t.1, 0 :: t.2) (liftP Y) ++ mulP K (liftP X) (liftP Y)
    rw [lift_app, lift_mulT, lift_mul Y X]

theorem one_l (X : Pol R) : PEq K (mulP K (onePol K) X) X := fun e => coeff_one_mul K e X

theorem one_r (X : Pol R) : PEq K (mulP K X (onePol K)) X := peq_trans K _ _ _ (pc K X _) (one_l K X)

theorem pow_add (L : Pol R) (b : Nat) : forall a : Nat, PEq K (powP K L (a + b)) (mulP K (powP K L a) (powP K L b))
  | 0 => by
    rw [Nat.zero_add]
    exact peq_symm K _ _ (one_l K _)
  | a + 1 => by
    rw [Nat.succ_add]
    show PEq K (mulP K L (powP K L (a + b))) (mulP K (mulP K L (powP K L a)) (powP K L b))
    exact peq_trans K _ _ _ (mul_congr_r K L _ _ (pow_add L b a)) (peq_symm K _ _ (pa K L _ _))

theorem const_mul (a b : R) : PEq K (mulP K [(a, [])] [(b, [])]) [(K.mul a b, [])] := by
  intro e
  show coeff K e (addP [(K.mul a b, [])] []) = _
  rw [coeff_add]
  exact DetChain.add_zero' K _

theorem shM_add : forall (m m' : Mon) (cs : List R),
    PEq K (shM K (addV m m') cs) (mulP K (shM K m cs) (shM K m' cs))
  | [], m', cs => peq_symm K _ _ (one_l K (shM K m' cs))
  | a :: v, [], cs => peq_symm K _ _ (one_r K (shM K (a :: v) cs))
  | a :: v, b :: w, cs => by
    show PEq K (mulP K (powP K (linX K (hd0 K cs)) (a + b)) (liftP (shM K (addV v w) (tl cs))))
      (mulP K (mulP K (powP K (linX K (hd0 K cs)) a) (liftP (shM K v (tl cs))))
        (mulP K (powP K (linX K (hd0 K cs)) b) (liftP (shM K w (tl cs)))))
    have h1 := mul_congr_l K _ _ (liftP (shM K (addV v w) (tl cs))) (pow_add K (linX K (hd0 K cs)) b a)
    have h2 := mul_congr_r K (mulP K (powP K (linX K (hd0 K cs)) a) (powP K (linX K (hd0 K cs)) b)) _ _
      (lift_congr K _ _ (shM_add v w (tl cs)))
    rw [lift_mul] at h2
    have h3 := r4 K (powP K (linX K (hd0 K cs)) a) (liftP (shM K v (tl cs)))
      (powP K (linX K (hd0 K cs)) b) (liftP (shM K w (tl cs)))
    exact peq_trans K _ _ _ h1 (peq_trans K _ _ _ h2
      (peq_trans K _ _ _ (pc K _ _) (peq_symm K _ _ h3)))

theorem coeff_scal (c : R) (e : Mon) (X : Pol R) : coeff K e (mulP K [(c, [])] X) = K.mul c (coeff K e X) := by
  show coeff K e (addP (mulT K (c, []) X) []) = _
  rw [coeff_add, coeff_mulT_scale, coeff_mulT_one]
  exact DetChain.add_zero' K _

theorem shP_mulT (cs : List R) (t : R × Mon) : forall q : Pol R,
    PEq K (shP K cs (mulT K t q)) (mulP K (mulP K [(t.1, [])] (shM K t.2 cs)) (shP K cs q))
  | [] => fun e => by
    show coeff K e [] = coeff K e (mulP K (mulP K [(t.1, [])] (shM K t.2 cs)) [])
    rw [mulP_nil]
  | s :: q => by
    intro e
    show coeff K e (addP (mulP K [(K.mul t.1 s.1, [])] (shM K (addV t.2 s.2) cs)) (shP K cs (mulT K t q))) =
      coeff K e (mulP K (mulP K [(t.1, [])] (shM K t.2 cs)) (addP (mulP K [(s.1, [])] (shM K s.2 cs)) (shP K cs q)))
    rw [coeff_add, coeff_mulP_appR, shP_mulT cs t q e]
    have c1 : PEq K (mulP K (mulP K [(t.1, [])] (shM K t.2 cs)) (mulP K [(s.1, [])] (shM K s.2 cs)))
        (mulP K [(K.mul t.1 s.1, [])] (shM K (addV t.2 s.2) cs)) :=
      peq_trans K _ _ _ (r4 K [(t.1, [])] (shM K t.2 cs) [(s.1, [])] (shM K s.2 cs))
        (peq_trans K _ _ _ (pc K _ _)
          (peq_trans K _ _ _ (mul_congr_l K _ _ _ (const_mul K t.1 s.1))
            (mul_congr_r K _ _ _ (peq_symm K _ _ (shM_add K t.2 s.2 cs)))))
    rw [c1 e]

theorem shP_app (cs : List R) : forall A B : Pol R, shP K cs (A ++ B) = shP K cs A ++ shP K cs B
  | [], _ => rfl
  | t :: A, B => by
    show addP (mulP K [(t.1, [])] (shM K t.2 cs)) (shP K cs (A ++ B)) =
      addP (mulP K [(t.1, [])] (shM K t.2 cs)) (shP K cs A) ++ shP K cs B
    rw [shP_app cs A B]
    exact (app_assoc' _ _ _).symm

theorem shP_mul (cs : List R) (q : Pol R) : forall p : Pol R,
    PEq K (shP K cs (mulP K p q)) (mulP K (shP K cs p) (shP K cs q))
  | [] => fun _ => rfl
  | t :: p => by
    intro e
    show coeff K e (shP K cs (mulT K t q ++ mulP K p q)) =
      coeff K e (mulP K (addP (mulP K [(t.1, [])] (shM K t.2 cs)) (shP K cs p)) (shP K cs q))
    have q1 : mulP K (addP (mulP K [(t.1, [])] (shM K t.2 cs)) (shP K cs p)) (shP K cs q) =
        addP (mulP K (mulP K [(t.1, [])] (shM K t.2 cs)) (shP K cs q)) (mulP K (shP K cs p) (shP K cs q)) :=
      mulP_app_l K _ _ _
    have q2 : shP K cs (mulT K t q ++ mulP K p q) = addP (shP K cs (mulT K t q)) (shP K cs (mulP K p q)) :=
      shP_app K cs _ _
    rw [q1, q2, coeff_add, coeff_add, shP_mulT K cs t q e, shP_mul cs q p e]

theorem coeff_shP (cs : List R) (e : Mon) : forall p : Pol R,
    coeff K e (shP K cs p) = linP K (fun m => coeff K e (shM K m cs)) p
  | [] => rfl
  | t :: p => by
    show coeff K e (addP (mulP K [(t.1, [])] (shM K t.2 cs)) (shP K cs p)) = _
    rw [coeff_add, coeff_scal, coeff_shP cs e p]
    rfl

theorem shP_congr (cs : List R) (p q : Pol R) (h : PEq K p q) : PEq K (shP K cs p) (shP K cs q) := fun e => by
  rw [coeff_shP, coeff_shP, linP_peq K _ p q h]

theorem shP_comb (cs : List R) : forall (ds gs : List (Pol R)),
    PEq K (shP K cs (InId.comb K ds gs)) (InId.comb K (ds.map (shP K cs)) (gs.map (shP K cs)))
  | [], _ => fun _ => rfl
  | _ :: _, [] => fun _ => rfl
  | d :: ds, g :: gs => by
    intro e
    show coeff K e (shP K cs (mulP K d g ++ InId.comb K ds gs)) =
      coeff K e (addP (mulP K (shP K cs d) (shP K cs g)) (InId.comb K (ds.map (shP K cs)) (gs.map (shP K cs))))
    have q : shP K cs (mulP K d g ++ InId.comb K ds gs) = addP (shP K cs (mulP K d g)) (shP K cs (InId.comb K ds gs)) :=
      shP_app K cs _ _
    rw [q, coeff_add, coeff_add, shP_mul K cs g d e, shP_comb cs ds gs e]

/-- A shifted element of the ideal of V lies in the ideal of the shifted variety. -/
theorem inId_shift (V : AffVar (R := R)) (cs : List R) (f : Pol R) (h : InId K V.gens f) :
    InId K (shV K V cs).gens (shP K cs f) := by
  have ⟨ds, e⟩ := h
  exact Exists.intro (ds.map (shP K cs))
    (peq_trans K _ _ _ (shP_congr K cs _ _ e) (shP_comb K cs ds V.gens))

end

end Found.Mot18

#print axioms Found.Mot18.sel_scal
#print axioms Found.Mot18.coeff_map
#print axioms Found.Mot18.lift_congr
#print axioms Found.Mot18.lift_mulT
#print axioms Found.Mot18.lift_app
#print axioms Found.Mot18.lift_mul
#print axioms Found.Mot18.one_l
#print axioms Found.Mot18.one_r
#print axioms Found.Mot18.pow_add
#print axioms Found.Mot18.const_mul
#print axioms Found.Mot18.shM_add
#print axioms Found.Mot18.coeff_scal
#print axioms Found.Mot18.shP_mulT
#print axioms Found.Mot18.shP_app
#print axioms Found.Mot18.shP_mul
#print axioms Found.Mot18.coeff_shP
#print axioms Found.Mot18.shP_congr
#print axioms Found.Mot18.shP_comb
#print axioms Found.Mot18.inId_shift

/-
  T333 piece Mot14. found/Mot14 -- the product of polynomials is commutative, associative and
  respects equality, up to equal coefficients (definition ladder toward intersection numbers, the
  standard conjectures and motives).

  linP phi p is the linear form sum over the terms of p of coefficient times phi(exponent). Over a
  list of exponent vectors without repetition covering p it is sum of coeff m p * phi m
  (lin_sumD), so polynomials with equal coefficients give equal linear forms (linP_peq). Every
  coefficient of a product is such a form in the first factor (coeff_mulP_lin), and a double form
  in both factors (coeff_mulP_dbl); swapping the two sums gives commutativity (coeff_mulP_comm),
  and unfolding both sides of (p q) r and p (q r) to one double form gives associativity
  (coeff_mulP_assoc). Products respect PEq on both sides (mul_congr_l, mul_congr_r).
    * linP, dlt;
    * addV_comm, addV_assoc, linP_ext, linP_app, linP_lin, linP_zero, linP_swap, sum_sel_one_g,
      lin_sumD, linP_peq, coeff_mulT_unit, coeff_mulT_scale, coeff_mulP_lin, coeff_mulP_dbl,
      coeff_mulP_comm, mul_congr_l, mul_congr_r, linP_mulT, linP_mulP, coeff_mulT_mulT,
      coeff_unit_mulP, coeff_mulP_assoc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot13

namespace Found.Mot14

open DetChain (CRing)
open Found.Mot1 (Mon Pol coeff PEq addP addV mulT mulP coeff_add natEqL)
open Found.Mot11 (sumD Dist memB CovP dist_dd cov_app_l cov_app_r cov_exps exps natEqL_eq)
open Found.Mot13 (mulT_app)

theorem addV_comm : forall a b : Mon, addV a b = addV b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: l, y :: m => by
    show (x + y) :: addV l m = (y + x) :: addV m l
    rw [Nat.add_comm x y, addV_comm l m]

theorem addV_assoc : forall a b c : Mon, addV (addV a b) c = addV a (addV b c)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: l, y :: m, z :: n => by
    show (x + y + z) :: addV (addV l m) n = (x + (y + z)) :: addV l (addV m n)
    rw [Nat.add_assoc, addV_assoc l m n]

section
variable {R : Type} (K : CRing R)

/-- The linear form sum over the terms t of p of t.1 * phi t.2. -/
def linP (phi : Mon -> R) : Pol R -> R
  | [] => K.zero
  | t :: p => K.add (K.mul t.1 (phi t.2)) (linP phi p)

/-- The unit selector of the exponent e. -/
def dlt (e x : Mon) : R := Found.Mot1.coeff.selC (natEqL x e) K.one K.zero

theorem linP_ext (phi psi : Mon -> R) (h : forall m, phi m = psi m) : forall p : Pol R, linP K phi p = linP K psi p
  | [] => rfl
  | t :: p => by
    show K.add (K.mul t.1 (phi t.2)) (linP K phi p) = K.add (K.mul t.1 (psi t.2)) (linP K psi p)
    rw [h t.2, linP_ext phi psi h p]

theorem linP_app (phi : Mon -> R) : forall A B : Pol R, linP K phi (A ++ B) = K.add (linP K phi A) (linP K phi B)
  | [], B => (K.zero_add _).symm
  | t :: A, B => by
    show K.add (K.mul t.1 (phi t.2)) (linP K phi (A ++ B)) = K.add (K.add (K.mul t.1 (phi t.2)) (linP K phi A)) (linP K phi B)
    rw [linP_app phi A B, K.add_assoc]

theorem mul_swap (s a f : R) : K.mul s (K.mul a f) = K.mul a (K.mul s f) := by
  rw [<- K.mul_assoc, K.mul_comm s a, K.mul_assoc]

theorem linP_lin (a : R) (f g : Mon -> R) : forall q : Pol R,
    linP K (fun m => K.add (K.mul a (f m)) (g m)) q = K.add (K.mul a (linP K f q)) (linP K g q)
  | [] => by
    show K.zero = K.add (K.mul a K.zero) K.zero
    rw [DetChain.mul_zero K, K.zero_add]
  | s :: q => by
    show K.add (K.mul s.1 (K.add (K.mul a (f s.2)) (g s.2))) (linP K (fun m => K.add (K.mul a (f m)) (g m)) q) =
      K.add (K.mul a (K.add (K.mul s.1 (f s.2)) (linP K f q))) (K.add (K.mul s.1 (g s.2)) (linP K g q))
    rw [linP_lin a f g q, K.distrib, K.distrib, DetChain.add_mid4 K, mul_swap K]

theorem linP_zero : forall q : Pol R, linP K (fun _ => K.zero) q = K.zero
  | [] => rfl
  | s :: q => by
    show K.add (K.mul s.1 K.zero) (linP K (fun _ => K.zero) q) = K.zero
    rw [linP_zero q, DetChain.mul_zero K, K.zero_add]

theorem linP_swap (G : Mon -> Mon -> R) (q : Pol R) : forall p : Pol R,
    linP K (fun m => linP K (G m) q) p = linP K (fun m2 => linP K (fun m => G m m2) p) q
  | [] => (linP_zero K q).symm
  | t :: p => by
    show K.add (K.mul t.1 (linP K (G t.2) q)) (linP K (fun m => linP K (G m) q) p) = _
    rw [linP_swap G q p]
    have e := linP_lin K t.1 (G t.2) (fun m2 => linP K (fun m => G m m2) p) q
    exact e.symm

theorem sum_sel_zero_g (phi : Mon -> R) (t : Mon) (a : R) : forall D : List Mon, memB t D = false ->
    sumD K (fun e => K.mul (Found.Mot1.coeff.selC (natEqL t e) a K.zero) (phi e)) D = K.zero
  | [], _ => rfl
  | d :: D, h => by
    have h' : (natEqL t d || memB t D) = false := h
    cases hd : natEqL t d with
    | true => rw [hd] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hd] at h'
      show K.add (K.mul (Found.Mot1.coeff.selC (natEqL t d) a K.zero) (phi d)) _ = K.zero
      rw [hd, sum_sel_zero_g phi t a D h']
      exact (congrArg (fun u => K.add u K.zero) (DetChain.zero_mul' K (phi d))).trans (K.zero_add K.zero)

theorem sum_sel_one_g (phi : Mon -> R) (t : Mon) (a : R) : forall D : List Mon, Dist D -> memB t D = true ->
    sumD K (fun e => K.mul (Found.Mot1.coeff.selC (natEqL t e) a K.zero) (phi e)) D = K.mul a (phi t)
  | [], _, h => Bool.noConfusion h
  | d :: D, hD, h => by
    show K.add (K.mul (Found.Mot1.coeff.selC (natEqL t d) a K.zero) (phi d)) _ = _
    cases hd : natEqL t d with
    | true =>
      have e := natEqL_eq t d hd
      subst e
      have hz := sum_sel_zero_g K phi t a D hD.1
      exact (congrArg (fun u => K.add (K.mul a (phi t)) u) hz).trans (DetChain.add_zero' K _)
    | false =>
      have h' : (natEqL t d || memB t D) = true := h
      rw [hd] at h'
      rw [sum_sel_one_g phi t a D hD.2 h']
      exact (congrArg (fun u => K.add u (K.mul a (phi t))) (DetChain.zero_mul' K (phi d))).trans (K.zero_add _)

theorem lin_sumD (phi : Mon -> R) (D : List Mon) (hD : Dist D) : forall p : Pol R, CovP D p ->
    linP K phi p = sumD K (fun e => K.mul (coeff K e p) (phi e)) D
  | [], _ => by
    show K.zero = _
    have z : forall D : List Mon, sumD K (fun e => K.mul (coeff K e ([] : Pol R)) (phi e)) D = K.zero := by
      intro D
      induction D with
      | nil => rfl
      | cons d D ih =>
        show K.add (K.mul K.zero (phi d)) _ = K.zero
        rw [ih, DetChain.zero_mul' K, K.zero_add]
    exact (z D).symm
  | t :: p, hc => by
    show K.add (K.mul t.1 (phi t.2)) (linP K phi p) =
      sumD K (fun e => K.mul (K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p)) (phi e)) D
    have hs : forall D' : List Mon,
        sumD K (fun e => K.mul (K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p)) (phi e)) D' =
        sumD K (fun e => K.add (K.mul (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (phi e))
          (K.mul (coeff K e p) (phi e))) D' := by
      intro D'
      induction D' with
      | nil => rfl
      | cons d D' ih =>
        show K.add (K.mul (K.add (Found.Mot1.coeff.selC (natEqL t.2 d) t.1 K.zero) (coeff K d p)) (phi d))
            (sumD K (fun e => K.mul (K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p)) (phi e)) D') =
          K.add (K.add (K.mul (Found.Mot1.coeff.selC (natEqL t.2 d) t.1 K.zero) (phi d)) (K.mul (coeff K d p) (phi d)))
            (sumD K (fun e => K.add (K.mul (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (phi e))
              (K.mul (coeff K e p) (phi e))) D')
        rw [ih, DetChain.right_distrib K]
    rw [hs, Found.Mot11.sumD_add, sum_sel_one_g K phi t.2 t.1 D hD hc.1, lin_sumD phi D hD p hc.2]

/-- Polynomials with equal coefficients give equal linear forms. -/
theorem linP_peq (phi : Mon -> R) (p q : Pol R) (h : PEq K p q) : linP K phi p = linP K phi q := by
  let D := Found.Mot11.dd (exps p ++ exps q)
  rw [lin_sumD K phi D (dist_dd _) p (cov_app_l _ _ p (cov_exps p)),
    lin_sumD K phi D (dist_dd _) q (cov_app_r _ _ q (cov_exps q))]
  have hs : forall D' : List Mon, sumD K (fun e => K.mul (coeff K e p) (phi e)) D' =
      sumD K (fun e => K.mul (coeff K e q) (phi e)) D' := by
    intro D'
    induction D' with
    | nil => rfl
    | cons d D' ih =>
      show K.add (K.mul (coeff K d p) (phi d)) (sumD K (fun e => K.mul (coeff K e p) (phi e)) D') =
        K.add (K.mul (coeff K d q) (phi d)) (sumD K (fun e => K.mul (coeff K e q) (phi e)) D')
      rw [ih, h d]
  exact hs D

theorem sel_unit (c : Bool) (s : R) :
    Found.Mot1.coeff.selC c (K.mul K.one s) K.zero = K.mul s (Found.Mot1.coeff.selC c K.one K.zero) := by
  cases c with
  | true => show K.mul K.one s = K.mul s K.one; rw [K.mul_comm]
  | false => exact (DetChain.mul_zero K s).symm

theorem coeff_mulT_unit (e m : Mon) : forall q : Pol R, coeff K e (mulT K (K.one, m) q) = linP K (fun m2 => dlt K e (addV m m2)) q
  | [] => rfl
  | s :: q => by
    show K.add (Found.Mot1.coeff.selC (natEqL (addV m s.2) e) (K.mul K.one s.1) K.zero) (coeff K e (mulT K (K.one, m) q)) =
      K.add (K.mul s.1 (Found.Mot1.coeff.selC (natEqL (addV m s.2) e) K.one K.zero)) _
    rw [sel_unit, coeff_mulT_unit e m q]

theorem sel_scale (c : Bool) (a s : R) :
    Found.Mot1.coeff.selC c (K.mul a s) K.zero = K.mul a (Found.Mot1.coeff.selC c (K.mul K.one s) K.zero) := by
  cases c with
  | true => show K.mul a s = K.mul a (K.mul K.one s); rw [K.one_mul]
  | false => exact (DetChain.mul_zero K a).symm

theorem coeff_mulT_scale (e : Mon) (t : R × Mon) : forall q : Pol R,
    coeff K e (mulT K t q) = K.mul t.1 (coeff K e (mulT K (K.one, t.2) q))
  | [] => (DetChain.mul_zero K _).symm
  | s :: q => by
    show K.add (Found.Mot1.coeff.selC (natEqL (addV t.2 s.2) e) (K.mul t.1 s.1) K.zero) (coeff K e (mulT K t q)) =
      K.mul t.1 (K.add (Found.Mot1.coeff.selC (natEqL (addV t.2 s.2) e) (K.mul K.one s.1) K.zero) (coeff K e (mulT K (K.one, t.2) q)))
    rw [sel_scale, coeff_mulT_scale e t q, K.distrib]

/-- A coefficient of a product is a linear form in the first factor. -/
theorem coeff_mulP_lin (e : Mon) (q : Pol R) : forall p : Pol R,
    coeff K e (mulP K p q) = linP K (fun m => coeff K e (mulT K (K.one, m) q)) p
  | [] => rfl
  | t :: p => by
    show coeff K e (addP (mulT K t q) (mulP K p q)) = _
    rw [coeff_add, coeff_mulT_scale, coeff_mulP_lin e q p]
    rfl

theorem coeff_mulP_dbl (e : Mon) (p q : Pol R) :
    coeff K e (mulP K p q) = linP K (fun m => linP K (fun m2 => dlt K e (addV m m2)) q) p := by
  rw [coeff_mulP_lin]
  exact linP_ext K _ _ (fun m => coeff_mulT_unit K e m q) p

theorem coeff_mulP_comm (e : Mon) (p q : Pol R) : coeff K e (mulP K p q) = coeff K e (mulP K q p) := by
  rw [coeff_mulP_dbl, coeff_mulP_dbl, linP_swap]
  apply linP_ext
  intro m2
  apply linP_ext
  intro m
  rw [addV_comm]

theorem mul_congr_l (p p' q : Pol R) (h : PEq K p p') : PEq K (mulP K p q) (mulP K p' q) :=
  fun e => by rw [coeff_mulP_lin, coeff_mulP_lin, linP_peq K _ p p' h]

theorem mul_congr_r (p q q' : Pol R) (h : PEq K q q') : PEq K (mulP K p q) (mulP K p q') :=
  fun e => by rw [coeff_mulP_comm, mul_congr_l K q q' p h e, coeff_mulP_comm]

theorem linP_mulT (phi : Mon -> R) (t : R × Mon) : forall q : Pol R,
    linP K phi (mulT K t q) = K.mul t.1 (linP K (fun m2 => phi (addV t.2 m2)) q)
  | [] => (DetChain.mul_zero K _).symm
  | s :: q => by
    show K.add (K.mul (K.mul t.1 s.1) (phi (addV t.2 s.2))) (linP K phi (mulT K t q)) =
      K.mul t.1 (K.add (K.mul s.1 (phi (addV t.2 s.2))) (linP K (fun m2 => phi (addV t.2 m2)) q))
    rw [linP_mulT phi t q, K.distrib, K.mul_assoc]

theorem linP_mulP (phi : Mon -> R) (q : Pol R) : forall p : Pol R,
    linP K phi (mulP K p q) = linP K (fun m => linP K (fun m2 => phi (addV m m2)) q) p
  | [] => rfl
  | t :: p => by
    show linP K phi (mulT K t q ++ mulP K p q) = _
    rw [linP_app, linP_mulT, linP_mulP phi q p]
    rfl

theorem coeff_mulT_mulT (e m : Mon) (s : R × Mon) : forall r : Pol R,
    coeff K e (mulT K (K.one, m) (mulT K s r)) = K.mul s.1 (coeff K e (mulT K (K.one, addV m s.2) r))
  | [] => (DetChain.mul_zero K _).symm
  | u :: r => by
    show K.add (Found.Mot1.coeff.selC (natEqL (addV m (addV s.2 u.2)) e) (K.mul K.one (K.mul s.1 u.1)) K.zero)
        (coeff K e (mulT K (K.one, m) (mulT K s r))) =
      K.mul s.1 (K.add (Found.Mot1.coeff.selC (natEqL (addV (addV m s.2) u.2) e) (K.mul K.one u.1) K.zero)
        (coeff K e (mulT K (K.one, addV m s.2) r)))
    rw [coeff_mulT_mulT e m s r, K.distrib, addV_assoc, K.one_mul, sel_scale]

theorem coeff_unit_mulP (e m : Mon) (r : Pol R) : forall q : Pol R,
    coeff K e (mulT K (K.one, m) (mulP K q r)) = linP K (fun m2 => coeff K e (mulT K (K.one, addV m m2) r)) q
  | [] => rfl
  | s :: q => by
    show coeff K e (mulT K (K.one, m) (mulT K s r ++ mulP K q r)) = _
    rw [mulT_app]
    show coeff K e (addP (mulT K (K.one, m) (mulT K s r)) (mulT K (K.one, m) (mulP K q r))) = _
    rw [coeff_add, coeff_mulT_mulT, coeff_unit_mulP e m r q]
    rfl

theorem coeff_mulP_assoc (e : Mon) (p q r : Pol R) :
    coeff K e (mulP K (mulP K p q) r) = coeff K e (mulP K p (mulP K q r)) := by
  rw [coeff_mulP_lin, linP_mulP, coeff_mulP_lin]
  exact linP_ext K _ _ (fun m => (coeff_unit_mulP K e m r q).symm) p

end

end Found.Mot14

#print axioms Found.Mot14.addV_comm
#print axioms Found.Mot14.addV_assoc
#print axioms Found.Mot14.linP_ext
#print axioms Found.Mot14.linP_app
#print axioms Found.Mot14.mul_swap
#print axioms Found.Mot14.linP_lin
#print axioms Found.Mot14.linP_zero
#print axioms Found.Mot14.linP_swap
#print axioms Found.Mot14.sum_sel_zero_g
#print axioms Found.Mot14.sum_sel_one_g
#print axioms Found.Mot14.lin_sumD
#print axioms Found.Mot14.linP_peq
#print axioms Found.Mot14.sel_unit
#print axioms Found.Mot14.coeff_mulT_unit
#print axioms Found.Mot14.sel_scale
#print axioms Found.Mot14.coeff_mulT_scale
#print axioms Found.Mot14.coeff_mulP_lin
#print axioms Found.Mot14.coeff_mulP_dbl
#print axioms Found.Mot14.coeff_mulP_comm
#print axioms Found.Mot14.mul_congr_l
#print axioms Found.Mot14.mul_congr_r
#print axioms Found.Mot14.linP_mulT
#print axioms Found.Mot14.linP_mulP
#print axioms Found.Mot14.coeff_mulT_mulT
#print axioms Found.Mot14.coeff_unit_mulP
#print axioms Found.Mot14.coeff_mulP_assoc

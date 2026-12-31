/-
  T333 piece Mot11. found/Mot11 -- evaluation respects equality of polynomials (definition ladder
  toward intersection numbers, the standard conjectures and motives).

  Polynomials are lists of terms, equal (PEq) when every exponent vector has the same coefficient.
  Over a list D of exponent vectors without repetition that contains every exponent of p, the value
  of p at a point is the sum over D of coefficient times monomial value (eval_sumD). The list
  dd (exps p ++ exps q) has no repetition and contains every exponent of p and of q, so polynomials
  with equal coefficients have equal values at every point (peq_eval). Hence every polynomial of an
  ideal vanishes at the common zeros of its generators (inId_eval, in Mot12 with the ideal).
    * beqR, natEqL_eq, natEqL_refl, memB, dd, Dist, sumD, exps, CovP;
    * memB_dd, memB_app_l, memB_app_r, dist_dd, sum_sel_one, sum_sel_zero, eval_sumD, cov_exps,
      peq_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot10

namespace Found.Mot11

open DetChain (CRing)
open Found.Mot1 (Mon Pol coeff PEq natEqL)
open Found.Mot9 (evalM evalP)

theorem beqR : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqR n

theorem natEqL_eq : forall a b : Mon, natEqL a b = true -> a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: l, y :: m, h => by
    cases hb : Nat.beq x y with
    | false =>
      have h' : (Nat.beq x y && natEqL l m) = true := h
      rw [hb] at h'
      exact Bool.noConfusion h'
    | true =>
      have h' : (Nat.beq x y && natEqL l m) = true := h
      rw [hb] at h'
      rw [Found.Pnp2.beq_eq x y hb, natEqL_eq l m h']

theorem natEqL_refl : forall a : Mon, natEqL a a = true
  | [] => rfl
  | x :: l => by
    show (Nat.beq x x && natEqL l l) = true
    rw [beqR x, natEqL_refl l]
    rfl

/-- e matches some vector of D. -/
def memB (e : Mon) : List Mon -> Bool
  | [] => false
  | d :: D => natEqL e d || memB e D

def ddc : Bool -> Mon -> List Mon -> List Mon
  | true, _, D => D
  | false, e, D => e :: D

/-- Remove repetitions (keep the last copy). -/
def dd : List Mon -> List Mon
  | [] => []
  | e :: l => ddc (memB e (dd l)) e (dd l)

/-- No two vectors of D match. -/
def Dist : List Mon -> Prop
  | [] => True
  | e :: D => memB e D = false /\ Dist D

theorem or_true_l (a : Bool) : (true || a) = true := rfl
theorem or_true_r : forall a : Bool, (a || true) = true
  | true => rfl
  | false => rfl

theorem memB_ddc (e : Mon) : forall (b : Bool) (x : Mon) (D : List Mon), memB e D = true -> memB e (ddc b x D) = true
  | true, _, _, h => h
  | false, x, D, h => by
    show (natEqL e x || memB e D) = true
    rw [h]; exact or_true_r _

theorem memB_dd (e : Mon) : forall l : List Mon, memB e l = true -> memB e (dd l) = true
  | [], h => h
  | x :: l, h => by
    cases hx : natEqL e x with
    | false =>
      have h' : (natEqL e x || memB e l) = true := h
      rw [hx] at h'
      exact memB_ddc e _ x _ (memB_dd e l h')
    | true =>
      have ex := natEqL_eq e x hx
      show memB e (ddc (memB x (dd l)) x (dd l)) = true
      cases hm : memB x (dd l) with
      | true => rw [ex]; exact hm
      | false =>
        show (natEqL e x || memB e (dd l)) = true
        rw [hx]; rfl

theorem memB_app_l (e : Mon) : forall (l m : List Mon), memB e l = true -> memB e (l ++ m) = true
  | [], _, h => Bool.noConfusion h
  | x :: l, m, h => by
    cases hx : natEqL e x with
    | true =>
      show (natEqL e x || memB e (l ++ m)) = true
      rw [hx]; rfl
    | false =>
      have h' : (natEqL e x || memB e l) = true := h
      rw [hx] at h'
      show (natEqL e x || memB e (l ++ m)) = true
      rw [hx, memB_app_l e l m h']; rfl

theorem memB_app_r (e : Mon) : forall (l m : List Mon), memB e m = true -> memB e (l ++ m) = true
  | [], _, h => h
  | x :: l, m, h => by
    show (natEqL e x || memB e (l ++ m)) = true
    rw [memB_app_r e l m h]; exact or_true_r _

theorem dist_ddc : forall (b : Bool) (x : Mon) (D : List Mon), memB x D = b -> Dist D -> Dist (ddc b x D)
  | true, _, _, _, hD => hD
  | false, _, _, hb, hD => And.intro hb hD

theorem dist_dd : forall l : List Mon, Dist (dd l)
  | [] => True.intro
  | x :: l => dist_ddc _ x _ rfl (dist_dd l)

section
variable {R : Type} (K : CRing R)

def sumD (f : Mon -> R) : List Mon -> R
  | [] => K.zero
  | e :: D => K.add (f e) (sumD f D)

theorem sumD_add (f g : Mon -> R) : forall D : List Mon,
    sumD K (fun e => K.add (f e) (g e)) D = K.add (sumD K f D) (sumD K g D)
  | [] => (K.zero_add K.zero).symm
  | e :: D => by
    show K.add (K.add (f e) (g e)) (sumD K (fun e => K.add (f e) (g e)) D) =
      K.add (K.add (f e) (sumD K f D)) (K.add (g e) (sumD K g D))
    rw [sumD_add f g D, DetChain.add_mid4 K]

theorem sel_mul (b : Bool) (a m : R) :
    K.mul (Found.Mot1.coeff.selC b a K.zero) m = Found.Mot1.coeff.selC b (K.mul a m) K.zero := by
  cases b with
  | true => rfl
  | false => exact DetChain.zero_mul' K m

/-- No match of t in D: the selected terms sum to zero. -/
theorem sum_sel_zero (t : Mon) (a : R) (pt : List R) : forall D : List Mon, memB t D = false ->
    sumD K (fun e => K.mul (Found.Mot1.coeff.selC (natEqL t e) a K.zero) (evalM K e pt)) D = K.zero
  | [], _ => rfl
  | d :: D, h => by
    have h' : (natEqL t d || memB t D) = false := h
    cases hd : natEqL t d with
    | true => rw [hd] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hd] at h'
      show K.add (K.mul (Found.Mot1.coeff.selC (natEqL t d) a K.zero) (evalM K d pt)) _ = K.zero
      rw [hd, sum_sel_zero t a pt D h']
      exact (congrArg (fun u => K.add u K.zero) (DetChain.zero_mul' K (evalM K d pt))).trans (K.zero_add K.zero)

/-- Exactly one match of t in a list without repetition: the selected terms sum to a t(pt). -/
theorem sum_sel_one (t : Mon) (a : R) (pt : List R) : forall D : List Mon, Dist D -> memB t D = true ->
    sumD K (fun e => K.mul (Found.Mot1.coeff.selC (natEqL t e) a K.zero) (evalM K e pt)) D = K.mul a (evalM K t pt)
  | [], _, h => Bool.noConfusion h
  | d :: D, hD, h => by
    show K.add (K.mul (Found.Mot1.coeff.selC (natEqL t d) a K.zero) (evalM K d pt)) _ = _
    cases hd : natEqL t d with
    | true =>
      have e := natEqL_eq t d hd
      subst e
      have hz := sum_sel_zero K t a pt D hD.1
      exact (congrArg (fun u => K.add (K.mul a (evalM K t pt)) u) hz).trans (DetChain.add_zero' K _)
    | false =>
      have h' : (natEqL t d || memB t D) = true := h
      rw [hd] at h'
      rw [sum_sel_one t a pt D hD.2 h']
      exact (congrArg (fun u => K.add u (K.mul a (evalM K t pt))) (DetChain.zero_mul' K (evalM K d pt))).trans (K.zero_add _)

def exps (p : Pol R) : List Mon := p.map (fun t => t.2)

/-- Every exponent vector of p matches some vector of D. -/
def CovP (D : List Mon) : Pol R -> Prop
  | [] => True
  | t :: p => memB t.2 D = true /\ CovP D p

theorem eval_sumD (pt : List R) (D : List Mon) (hD : Dist D) : forall p : Pol R, CovP D p ->
    evalP K p pt = sumD K (fun e => K.mul (coeff K e p) (evalM K e pt)) D
  | [], _ => by
    show K.zero = _
    have z : forall D : List Mon, sumD K (fun e => K.mul (coeff K e ([] : Pol R)) (evalM K e pt)) D = K.zero := by
      intro D
      induction D with
      | nil => rfl
      | cons d D ih =>
        show K.add (K.mul K.zero (evalM K d pt)) _ = K.zero
        rw [ih, DetChain.zero_mul' K, K.zero_add]
    exact (z D).symm
  | t :: p, hc => by
    show K.add (K.mul t.1 (evalM K t.2 pt)) (evalP K p pt) =
      sumD K (fun e => K.mul (K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p)) (evalM K e pt)) D
    have hs : forall D' : List Mon,
        sumD K (fun e => K.mul (K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p)) (evalM K e pt)) D' =
        sumD K (fun e => K.add (K.mul (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (evalM K e pt))
          (K.mul (coeff K e p) (evalM K e pt))) D' := by
      intro D'
      induction D' with
      | nil => rfl
      | cons d D' ih =>
        show K.add (K.mul (K.add (Found.Mot1.coeff.selC (natEqL t.2 d) t.1 K.zero) (coeff K d p)) (evalM K d pt))
            (sumD K (fun e => K.mul (K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p)) (evalM K e pt)) D') =
          K.add (K.add (K.mul (Found.Mot1.coeff.selC (natEqL t.2 d) t.1 K.zero) (evalM K d pt)) (K.mul (coeff K d p) (evalM K d pt)))
            (sumD K (fun e => K.add (K.mul (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (evalM K e pt))
              (K.mul (coeff K e p) (evalM K e pt))) D')
        rw [ih, DetChain.right_distrib K]
    rw [hs, sumD_add, sum_sel_one K t.2 t.1 pt D hD hc.1, eval_sumD pt D hD p hc.2]

theorem cov_app_l (l m : List Mon) : forall p : Pol R, CovP l p -> CovP (dd (l ++ m)) p
  | [], _ => True.intro
  | _ :: p, h => And.intro (memB_dd _ _ (memB_app_l _ _ _ h.1)) (cov_app_l l m p h.2)

theorem cov_app_r (l m : List Mon) : forall p : Pol R, CovP m p -> CovP (dd (l ++ m)) p
  | [], _ => True.intro
  | _ :: p, h => And.intro (memB_dd _ _ (memB_app_r _ _ _ h.1)) (cov_app_r l m p h.2)

theorem cov_cons (e : Mon) (D : List Mon) : forall p : Pol R, CovP D p -> CovP (e :: D) p
  | [], _ => True.intro
  | t :: p, h => And.intro (by
      show (natEqL t.2 e || memB t.2 D) = true
      rw [h.1]; exact or_true_r _) (cov_cons e D p h.2)

theorem cov_exps : forall p : Pol R, CovP (exps p) p
  | [] => True.intro
  | t :: p => And.intro (by
      show (natEqL t.2 t.2 || memB t.2 (exps p)) = true
      rw [natEqL_refl]; rfl) (cov_cons t.2 _ p (cov_exps p))

/-- Equal coefficients give equal values at every point. -/
theorem peq_eval (pt : List R) (p q : Pol R) (h : PEq K p q) : evalP K p pt = evalP K q pt := by
  let D := dd (exps p ++ exps q)
  rw [eval_sumD K pt D (dist_dd _) p (cov_app_l _ _ p (cov_exps p)),
    eval_sumD K pt D (dist_dd _) q (cov_app_r _ _ q (cov_exps q))]
  have hs : forall D' : List Mon, sumD K (fun e => K.mul (coeff K e p) (evalM K e pt)) D' =
      sumD K (fun e => K.mul (coeff K e q) (evalM K e pt)) D' := by
    intro D'
    induction D' with
    | nil => rfl
    | cons d D' ih =>
      show K.add (K.mul (coeff K d p) (evalM K d pt)) (sumD K (fun e => K.mul (coeff K e p) (evalM K e pt)) D') =
        K.add (K.mul (coeff K d q) (evalM K d pt)) (sumD K (fun e => K.mul (coeff K e q) (evalM K e pt)) D')
      rw [ih, h d]
  exact hs D

end

end Found.Mot11

#print axioms Found.Mot11.natEqL_eq
#print axioms Found.Mot11.natEqL_refl
#print axioms Found.Mot11.memB_dd
#print axioms Found.Mot11.memB_app_l
#print axioms Found.Mot11.memB_app_r
#print axioms Found.Mot11.dist_dd
#print axioms Found.Mot11.sumD_add
#print axioms Found.Mot11.sum_sel_zero
#print axioms Found.Mot11.sum_sel_one
#print axioms Found.Mot11.eval_sumD
#print axioms Found.Mot11.cov_exps
#print axioms Found.Mot11.peq_eval
#print axioms Found.Mot11.beqR
#print axioms Found.Mot11.or_true_l
#print axioms Found.Mot11.or_true_r
#print axioms Found.Mot11.memB_ddc
#print axioms Found.Mot11.dist_ddc
#print axioms Found.Mot11.sel_mul
#print axioms Found.Mot11.cov_app_l
#print axioms Found.Mot11.cov_app_r
#print axioms Found.Mot11.cov_cons

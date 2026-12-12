/-
  T333 piece Mot23. found/Mot23 -- at the origin every polynomial is a constant plus an element of
  the ideal of the variables (definition ladder toward intersection numbers, the standard
  conjectures and motives).

  G N is the list of the variables x_0, ..., x_(N-1) (x_0 = [(1,[1])], the others lifted). An ideal
  contains its generators (inId_gen), its lift is the ideal of the lifted generators (inId_lift), and
  an ideal is contained in any ideal containing its generators (inId_sub). A monomial with a
  nonzero exponent and at most N variables lies in the ideal of G N (mono_in: split off x_0, or
  lift). zp p collects the terms of p whose exponents are all zero; every p whose monomials have at
  most N variables is q + zp p with q in the ideal of the variables (decomp). The variables vanish
  at the origin (vars_zero), the terms of zp p have value their coefficient everywhere (eval_zp),
  so the value of p at the origin is the sum csum (zp p) of those coefficients (eval_origin_split):
  the residue field of the origin is the base field.
    * allZ, fits, allFit, G, zpC, zp, csum;
    * band_l, band_r, inId_gen, lift_comb, inId_lift, comb_in, inId_sub, mono_x0, mono_in, decomp,
      vars_zero, allZ_one, eval_zp, eval_origin_split.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot22

namespace Found.Mot23

open DetChain (CRing)
open Found.Mot1 (Mon Pol PEq addP addV mulP coeff_add peq_trans)
open Found.Mot2 (InId)
open Found.Mot9 (powR evalM evalP evalP_add)
open Found.Mot11 (peq_eval)
open Found.Mot12 (inId_eval)
open Found.Mot13 (onePol coeff_one_mul inId_peq)
open Found.Mot15 (inId_add inId_mul)
open Found.Mot16 (inId_zero)
open Found.Mot17 (liftP hd0 tl mul_one' evalM_ht eval_lift mem_map_of of_mem_map)
open Found.Mot18 (lift_congr lift_app lift_mul)
open Found.Mot19 (addV_nil_r)

def allZ : Mon -> Bool
  | [] => true
  | a :: v => Nat.beq a 0 && allZ v

/-- The monomial has at most N variables. -/
def fits : Mon -> Nat -> Bool
  | [], _ => true
  | _ :: _, 0 => false
  | _ :: v, N + 1 => fits v N

theorem band_l : forall {a b : Bool}, (a && b) = true -> a = true
  | true, _, _ => rfl
  | false, _, h => h

theorem band_r : forall {a b : Bool}, (a && b) = true -> b = true
  | true, _, h => h
  | false, _, h => Bool.noConfusion h

section
variable {R : Type} (K : CRing R)

def allFit (N : Nat) : Pol R -> Bool
  | [] => true
  | t :: p => fits t.2 N && allFit N p

/-- The variables x_0, ..., x_(N-1). -/
def G : Nat -> List (Pol R)
  | 0 => []
  | N + 1 => [(K.one, [1])] :: (G N).map liftP

def zpC : Bool -> R × Mon -> Pol R -> Pol R
  | true, t, r => t :: r
  | false, _, r => r

/-- The terms whose exponents are all zero. -/
def zp : Pol R -> Pol R
  | [] => []
  | t :: p => zpC (allZ t.2) t (zp p)

def csum : Pol R -> R
  | [] => K.zero
  | t :: p => K.add t.1 (csum p)

theorem inId_gen (g : Pol R) : forall gs : List (Pol R), g ∈ gs -> InId K gs g
  | [], h => nomatch h
  | h :: gs, hm => by
    cases hm with
    | head =>
      refine Exists.intro [onePol K] (fun e => ?_)
      show Found.Mot1.coeff K e g = Found.Mot1.coeff K e (addP (mulP K (onePol K) g) [])
      rw [coeff_add, coeff_one_mul]
      exact (DetChain.add_zero' K _).symm
    | tail _ hm' =>
      have ⟨cs, e⟩ := inId_gen g gs hm'
      exact Exists.intro ([] :: cs) e

theorem lift_comb : forall (cs gs : List (Pol R)),
    liftP (InId.comb K cs gs) = InId.comb K (cs.map liftP) (gs.map liftP)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, g :: gs => by
    show liftP (mulP K c g ++ InId.comb K cs gs) = mulP K (liftP c) (liftP g) ++ InId.comb K (cs.map liftP) (gs.map liftP)
    rw [lift_app, lift_mul, lift_comb cs gs]

theorem inId_lift (gs : List (Pol R)) (f : Pol R) (h : InId K gs f) : InId K (gs.map liftP) (liftP f) := by
  have ⟨cs, e⟩ := h
  refine Exists.intro (cs.map liftP) ?_
  have l := lift_congr K _ _ e
  rw [lift_comb] at l
  exact l

theorem comb_in (hs : List (Pol R)) : forall (cs gs : List (Pol R)), (forall g, g ∈ gs -> InId K hs g) ->
    InId K hs (InId.comb K cs gs)
  | [], _, _ => inId_zero K hs
  | _ :: _, [], _ => inId_zero K hs
  | c :: cs, g :: gs, h =>
    inId_add K hs _ _ (inId_mul K hs c g (h g (List.Mem.head _)))
      (comb_in hs cs gs (fun g' hg' => h g' (List.Mem.tail _ hg')))

theorem inId_sub (gs hs : List (Pol R)) (h : forall g, g ∈ gs -> InId K hs g) (f : Pol R) (hf : InId K gs f) :
    InId K hs f := by
  have ⟨cs, e⟩ := hf
  exact inId_peq K hs f _ e (comb_in K hs cs gs h)

/-- x^((k+1) :: v) = x^(k :: v) * x_0. -/
theorem mono_x0 (c : R) (k : Nat) (v : Mon) : PEq K [(c, (k + 1) :: v)] (mulP K [(c, k :: v)] [(K.one, [1])]) := by
  intro e
  show Found.Mot1.coeff K e [(c, (k + 1) :: v)] = Found.Mot1.coeff K e (addP [(K.mul c K.one, (k + 1) :: addV v [])] [])
  rw [addV_nil_r, coeff_add, mul_one' K]
  exact (DetChain.add_zero' K _).symm

theorem mono_in (c : R) : forall (N : Nat) (m : Mon), allZ m = false -> fits m N = true -> InId K (G K N) [(c, m)]
  | _, [], hz, _ => Bool.noConfusion hz
  | 0, _ :: _, _, hf => Bool.noConfusion hf
  | N + 1, 0 :: v, hz, hf => by
    have l := inId_lift K _ _ (mono_in c N v hz hf)
    exact inId_sub K _ _ (fun g hg => inId_gen K g _ (List.Mem.tail _ hg)) _ l
  | N + 1, (k + 1) :: v, _, _ =>
    inId_peq K _ _ _ (mono_x0 K c k v)
      (inId_mul K _ [(c, k :: v)] [(K.one, [1])] (inId_gen K _ _ (List.Mem.head _)))

theorem decomp (N : Nat) : forall p : Pol R, allFit N p = true ->
    Exists fun q => InId K (G K N) q /\ PEq K p (addP q (zp p))
  | [], _ => Exists.intro [] (And.intro (inId_zero K _) (fun _ => rfl))
  | t :: p, hf => by
    have ⟨q, hq, e⟩ := decomp N p (band_r hf)
    cases hz : allZ t.2 with
    | true =>
      refine Exists.intro q (And.intro hq (fun m => ?_))
      show K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL t.2 m) t.1 K.zero) (Found.Mot1.coeff K m p) =
        Found.Mot1.coeff K m (addP q (zpC (allZ t.2) t (zp p)))
      rw [hz, e m, coeff_add, coeff_add]
      show K.add _ (K.add _ _) = K.add _ (K.add _ _)
      rw [<- K.add_assoc, K.add_comm (Found.Mot1.coeff.selC (Found.Mot1.natEqL t.2 m) t.1 K.zero), K.add_assoc]
    | false =>
      refine Exists.intro (t :: q) (And.intro (inId_add K _ [t] q (mono_in K t.1 N t.2 hz (band_l hf)) hq) (fun m => ?_))
      show K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL t.2 m) t.1 K.zero) (Found.Mot1.coeff K m p) =
        K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL t.2 m) t.1 K.zero) (Found.Mot1.coeff K m (addP q (zpC (allZ t.2) t (zp p))))
      rw [hz, e m]
      rfl

theorem vars_zero : forall (N : Nat) (g : Pol R), g ∈ G K N -> evalP K g [] = K.zero
  | 0, _, h => nomatch h
  | N + 1, g, h => by
    cases h with
    | head =>
      show K.add (K.mul K.one (K.mul (K.mul K.zero K.one) K.one)) K.zero = K.zero
      rw [DetChain.add_zero' K, K.one_mul, mul_one' K, mul_one' K]
    | tail _ h' =>
      have ⟨g0, hg0, e⟩ := of_mem_map liftP g (G K N) h'
      rw [<- e, eval_lift]
      exact vars_zero N g0 hg0

theorem allZ_one : forall (m : Mon) (pt : List R), allZ m = true -> evalM K m pt = K.one
  | [], _, _ => rfl
  | 0 :: v, pt, h => by
    rw [evalM_ht]
    show K.mul K.one (evalM K v (tl pt)) = K.one
    rw [allZ_one v (tl pt) h, K.one_mul]
  | (_ + 1) :: _, _, h => Bool.noConfusion h

theorem eval_zp (pt : List R) : forall p : Pol R, evalP K (zp p) pt = csum K (zp p)
  | [] => rfl
  | t :: p => by
    cases hz : allZ t.2 with
    | true =>
      show evalP K (zpC (allZ t.2) t (zp p)) pt = csum K (zpC (allZ t.2) t (zp p))
      rw [hz]
      show K.add (K.mul t.1 (evalM K t.2 pt)) (evalP K (zp p) pt) = K.add t.1 (csum K (zp p))
      rw [allZ_one K t.2 pt hz, mul_one' K, eval_zp pt p]
    | false =>
      show evalP K (zpC (allZ t.2) t (zp p)) pt = csum K (zpC (allZ t.2) t (zp p))
      rw [hz]
      exact eval_zp pt p

/-- The value at the origin is the sum of the coefficients of the constant terms. -/
theorem eval_origin_split (N : Nat) (p : Pol R) (hf : allFit N p = true) : evalP K p [] = csum K (zp p) := by
  have ⟨q, hq, e⟩ := decomp K N p hf
  rw [peq_eval K [] p _ e, evalP_add, inId_eval K [] (G K N) q hq (vars_zero K N), K.zero_add, eval_zp]

end

end Found.Mot23

#print axioms Found.Mot23.band_l
#print axioms Found.Mot23.band_r
#print axioms Found.Mot23.inId_gen
#print axioms Found.Mot23.lift_comb
#print axioms Found.Mot23.inId_lift
#print axioms Found.Mot23.comb_in
#print axioms Found.Mot23.inId_sub
#print axioms Found.Mot23.mono_x0
#print axioms Found.Mot23.mono_in
#print axioms Found.Mot23.decomp
#print axioms Found.Mot23.vars_zero
#print axioms Found.Mot23.allZ_one
#print axioms Found.Mot23.eval_zp
#print axioms Found.Mot23.eval_origin_split

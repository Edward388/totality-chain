/-
  T333 piece Mot31. found/Mot31 -- the Koszul complex of the two coordinate functions of the plane
  is exact in the middle (definition ladder toward the standard conjectures and motives: the
  higher Tor terms of Serre's formula vanish for the coordinate axes).

  Exponent vectors are compared up to trailing zeros (PEqN). On normalised exponents (Nm, NmP)
  multiplying by x_0 or x_1 shifts the exponent (addV [1], addV [0,1]), and the shifts have left
  inverses (g0, g1), so they do not merge terms (natEq_inj, coeff_shift). A polynomial A splits
  into the terms without x_1 (lo1) and x_1 times the rest divided by x_1 (hiD) (split1). If
  x_0 A + x_1 B = 0 then the terms of A without x_1 vanish (x_1 B has none there), so A = x_1 C
  with C = hiD A, and then x_1 (x_0 C + B) = 0 gives B = - x_0 C (kos_norm). For any a, b with
  x_0 a + x_1 b = 0 up to trailing zeros there is c with a = x_1 c and b = - x_0 c (kos_exact):
  the kernel of (a, b) |-> a x_0 + b x_1 is the image of c |-> (x_1 c, - x_0 c).
    * Nm, NmP, e1, dec1, g0, g1, lo1, hiD, x0, x1;
    * and_false', nm_tail, coeff_x0, coeff_x1, cz_cons, nrm_sh0, nrm_sh1, g0_sh, g1_sh, natEq_inj, coeff_single,
      coeff_shift, nmP_shift, nmP_app, nmP_normP, normP_id, nmP_coeff, e1_sh0, high_form, sh1_low,
      coeff_low, f1g1, nmP_hiD, add_lc, split1, lo1_zero_at, lo1_zero, kos_norm, kos_exact.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot30

namespace Found.Mot31

open DetChain (CRing)
open Found.Mot1 (Mon Pol PEq addP addV mulT mulP coeff coeff_add natEqL)
open Found.Mot10 (negP)
open Found.Mot11 (natEqL_eq natEqL_refl)
open Found.Mot13 (coeff_negP)
open Found.Mot14 (coeff_mulP_comm coeff_mulP_assoc mul_congr_r)
open Found.Mot19 (cz nrm normP PEqN nrm_nrm cz_cases)
open Found.Mot29 (normP_neg)

theorem and_false' (b : Bool) : (b && false) = false := by cases b <;> rfl

/-- A normalised exponent vector: no trailing zeros. -/
def Nm (m : Mon) : Prop := nrm m = m

def e1 : Mon -> Nat
  | [] => 0
  | _ :: [] => 0
  | _ :: b :: _ => b

def dec1 : Mon -> Mon
  | [] => []
  | a :: [] => [a]
  | a :: 0 :: w => a :: 0 :: w
  | a :: (k + 1) :: w => a :: k :: w

def g0 : Mon -> Mon
  | [] => []
  | 0 :: w => 0 :: w
  | (k + 1) :: w => nrm (k :: w)

def g1 (m : Mon) : Mon := nrm (dec1 m)

theorem cz_cons (a b : Nat) (w : Mon) : cz a (b :: w) = a :: b :: w := by
  cases a <;> rfl

theorem nm_tail (a : Nat) (w : Mon) (h : Nm (a :: w)) : Nm w := by
  have h' : cz a (nrm w) = a :: w := h
  cases cz_cases a (nrm w) with
  | inl c =>
    rw [c.2.2] at h'
    cases h'
  | inr c =>
    rw [c] at h'
    exact List.cons.inj h' |>.2

theorem nrm_sh0 : forall u : Mon, Nm u -> Nm (addV [1] u)
  | [], _ => rfl
  | a :: w, h => by
    have hw : nrm w = w := nm_tail a w h
    show cz (1 + a) (nrm w) = (1 + a) :: w
    rw [hw, Nat.add_comm 1 a]
    rfl

theorem nrm_sh1 : forall u : Mon, Nm u -> Nm (addV [0, 1] u)
  | [], _ => rfl
  | a :: [], _ => by
    show cz (0 + a) (cz 1 []) = (0 + a) :: [1]
    exact cz_cons _ _ _
  | a :: b :: w, h => by
    have hw : nrm w = w := nm_tail b w (nm_tail a (b :: w) h)
    show cz (0 + a) (cz (1 + b) (nrm w)) = (0 + a) :: (1 + b) :: w
    rw [hw, Nat.add_comm 1 b]
    exact cz_cons _ _ _

theorem g0_sh : forall u : Mon, Nm u -> g0 (addV [1] u) = u
  | [], _ => rfl
  | a :: w, h => by
    show g0 ((1 + a) :: w) = a :: w
    rw [Nat.add_comm 1 a]
    exact h

theorem g1_sh : forall u : Mon, Nm u -> g1 (addV [0, 1] u) = u
  | [], _ => rfl
  | 0 :: [], h => by
    have h' : ([] : Mon) = [0] := h
    cases h'
  | (a + 1) :: [], _ => by
    show nrm (dec1 ((0 + (a + 1)) :: [1])) = [a + 1]
    rw [Nat.zero_add]
    rfl
  | a :: b :: w, h => by
    show nrm (dec1 ((0 + a) :: (1 + b) :: w)) = a :: b :: w
    rw [Nat.zero_add, Nat.add_comm 1 b]
    exact h

theorem natEq_inj (f g : Mon -> Mon) (u v : Mon) (hu : g (f u) = u) (hv : g (f v) = v) :
    natEqL (f u) (f v) = natEqL u v := by
  cases h : natEqL u v with
  | true =>
    rw [natEqL_eq u v h]
    exact natEqL_refl _
  | false =>
    cases h' : natEqL (f u) (f v) with
    | false => rfl
    | true =>
      have e := congrArg g (natEqL_eq _ _ h')
      rw [hu, hv] at e
      rw [e, natEqL_refl] at h
      exact Bool.noConfusion h

section
variable {R : Type} (K : CRing R)

/-- Every exponent vector of the polynomial is normalised. -/
def NmP : Pol R -> Prop
  | [] => True
  | t :: p => Nm t.2 /\ NmP p

def x0 : Pol R := [(K.one, [1])]
def x1 : Pol R := [(K.one, [0, 1])]

/-- The terms without x_1. -/
def lo1 : Pol R -> Pol R
  | [] => []
  | t :: p => selP (Nat.beq (e1 t.2) 0) (t :: lo1 p) (lo1 p)
where selP : Bool -> Pol R -> Pol R -> Pol R
  | true, a, _ => a
  | false, _, b => b

/-- The terms with x_1, divided by x_1. -/
def hiD : Pol R -> Pol R
  | [] => []
  | t :: p => lo1.selP (Nat.beq (e1 t.2) 0) (hiD p) ((t.1, g1 t.2) :: hiD p)

theorem coeff_single (s : Mon) (e : Mon) (q : Pol R) : coeff K e (mulP K [(K.one, s)] q) = coeff K e (mulT K (K.one, s) q) := by
  show coeff K e (addP (mulT K (K.one, s) q) []) = _
  rw [coeff_add]
  exact DetChain.add_zero' K _

theorem coeff_x0 (e : Mon) (q : Pol R) : coeff K e (mulP K (x0 K) q) = coeff K e (mulT K (K.one, [1]) q) :=
  coeff_single K [1] e q

theorem coeff_x1 (e : Mon) (q : Pol R) : coeff K e (mulP K (x1 K) q) = coeff K e (mulT K (K.one, [0, 1]) q) :=
  coeff_single K [0, 1] e q

theorem coeff_shift (s : Mon) (g : Mon -> Mon) (hg : forall u, Nm u -> g (addV s u) = u) (m : Mon) (hm : Nm m) :
    forall q : Pol R, NmP q -> coeff K (addV s m) (mulT K (K.one, s) q) = coeff K m q
  | [], _ => rfl
  | t :: q, h => by
    show K.add (Found.Mot1.coeff.selC (natEqL (addV s t.2) (addV s m)) (K.mul K.one t.1) K.zero) (coeff K (addV s m) (mulT K (K.one, s) q)) =
      K.add (Found.Mot1.coeff.selC (natEqL t.2 m) t.1 K.zero) (coeff K m q)
    rw [natEq_inj (addV s) g t.2 m (hg t.2 h.1) (hg m hm), K.one_mul, coeff_shift s g hg m hm q h.2]

theorem nmP_shift (s : Mon) (hs : forall u, Nm u -> Nm (addV s u)) : forall q : Pol R, NmP q -> NmP (mulP K [(K.one, s)] q)
  | [], _ => True.intro
  | t :: q, h => And.intro (hs t.2 h.1) (nmP_shift s hs q h.2)

theorem nmP_app : forall p q : Pol R, NmP p -> NmP q -> NmP (p ++ q)
  | [], _, _, hq => hq
  | _ :: p, q, hp, hq => And.intro hp.1 (nmP_app p q hp.2 hq)

theorem nmP_normP : forall p : Pol R, NmP (normP p)
  | [] => True.intro
  | t :: p => And.intro (nrm_nrm t.2) (nmP_normP p)

theorem normP_id : forall p : Pol R, NmP p -> normP p = p
  | [], _ => rfl
  | t :: p, h => by
    show (t.1, nrm t.2) :: normP p = t :: p
    rw [h.1, normP_id p h.2]

theorem nmP_coeff (e : Mon) (he : Nm e -> False) : forall p : Pol R, NmP p -> coeff K e p = K.zero
  | [], _ => rfl
  | t :: p, h => by
    show K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p) = K.zero
    rw [nmP_coeff e he p h.2]
    cases hb : natEqL t.2 e with
    | true =>
      have q := natEqL_eq _ _ hb
      rw [<- q] at he
      exact False.elim (he h.1)
    | false => exact K.zero_add K.zero

theorem e1_sh0 : forall m : Mon, e1 (addV [1] m) = e1 m
  | [] => rfl
  | _ :: [] => rfl
  | _ :: _ :: _ => rfl

theorem high_form : forall t : Mon, Exists fun x => Exists fun y => Exists fun w => addV [0, 1] t = x :: (y + 1) :: w
  | [] => Exists.intro 0 (Exists.intro 0 (Exists.intro [] rfl))
  | a :: [] => Exists.intro (0 + a) (Exists.intro 0 (Exists.intro [] rfl))
  | a :: b :: w => Exists.intro (0 + a) (Exists.intro b (Exists.intro w (by
      show (0 + a) :: (1 + b) :: w = (0 + a) :: (b + 1) :: w
      rw [Nat.add_comm 1 b])))

theorem sh1_low (t e : Mon) (he : e1 e = 0) : natEqL (addV [0, 1] t) e = false := by
  have ⟨x, y, w, ht⟩ := high_form t
  rw [ht]
  cases e with
  | nil => rfl
  | cons c e' =>
    cases e' with
    | nil => exact and_false' _
    | cons d w' =>
      cases d with
      | zero =>
        show (Nat.beq x c && (Nat.beq (y + 1) 0 && natEqL w w')) = false
        exact and_false' _
      | succ d => exact Nat.noConfusion he

theorem coeff_low (e : Mon) (he : e1 e = 0) : forall q : Pol R, coeff K e (mulT K (K.one, [0, 1]) q) = K.zero
  | [] => rfl
  | t :: q => by
    show K.add (Found.Mot1.coeff.selC (natEqL (addV [0, 1] t.2) e) (K.mul K.one t.1) K.zero) (coeff K e (mulT K (K.one, [0, 1]) q)) = K.zero
    rw [sh1_low t.2 e he, coeff_low e he q]
    exact K.zero_add K.zero

theorem f1g1 (m : Mon) (hm : Nm m) (k : Nat) (hk : e1 m = k + 1) : addV [0, 1] (g1 m) = m := by
  cases m with
  | nil => exact Nat.noConfusion hk
  | cons a m' =>
    cases m' with
    | nil => exact Nat.noConfusion hk
    | cons b w =>
      have hb : b = k + 1 := hk
      rw [hb] at hm
      rw [hb]
      have hw : nrm w = w := nm_tail _ _ (nm_tail a _ hm)
      show addV [0, 1] (cz a (cz k (nrm w))) = a :: (k + 1) :: w
      rw [hw]
      cases k with
      | succ k =>
        rw [show cz (k + 1) w = (k + 1) :: w from rfl, cz_cons]
        show (0 + a) :: (1 + (k + 1)) :: w = a :: (k + 1 + 1) :: w
        rw [Nat.zero_add, Nat.add_comm 1 (k + 1)]
      | zero =>
        cases w with
        | cons c w' =>
          rw [cz_cons, cz_cons]
          show (0 + a) :: (1 + 0) :: c :: w' = a :: (0 + 1) :: c :: w'
          rw [Nat.zero_add]
        | nil =>
          cases a with
          | zero => rfl
          | succ a =>
            show (0 + (a + 1)) :: [1] = [a + 1, 0 + 1]
            rw [Nat.zero_add]

theorem nmP_hiD : forall p : Pol R, NmP (hiD p)
  | [] => True.intro
  | t :: p => by
    show NmP (lo1.selP (Nat.beq (e1 t.2) 0) (hiD p) ((t.1, g1 t.2) :: hiD p))
    cases Nat.beq (e1 t.2) 0 with
    | true => exact nmP_hiD p
    | false => exact And.intro (nrm_nrm _) (nmP_hiD p)

theorem add_lc (a b c : R) : K.add a (K.add b c) = K.add b (K.add a c) := by
  rw [<- K.add_assoc, K.add_comm a b, K.add_assoc]

/-- A splits into its terms without x_1 and x_1 times hiD A. -/
theorem split1 (e : Mon) : forall p : Pol R, NmP p ->
    coeff K e p = K.add (coeff K e (lo1 p)) (coeff K e (mulT K (K.one, [0, 1]) (hiD p)))
  | [], _ => (K.zero_add K.zero).symm
  | t :: p, h => by
    cases hb : Nat.beq (e1 t.2) 0 with
    | true =>
      show K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p) =
        K.add (coeff K e (lo1.selP (Nat.beq (e1 t.2) 0) (t :: lo1 p) (lo1 p)))
          (coeff K e (mulT K (K.one, [0, 1]) (lo1.selP (Nat.beq (e1 t.2) 0) (hiD p) ((t.1, g1 t.2) :: hiD p))))
      rw [hb, split1 e p h.2]
      exact (K.add_assoc _ _ _).symm
    | false =>
      show K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e p) =
        K.add (coeff K e (lo1.selP (Nat.beq (e1 t.2) 0) (t :: lo1 p) (lo1 p)))
          (coeff K e (mulT K (K.one, [0, 1]) (lo1.selP (Nat.beq (e1 t.2) 0) (hiD p) ((t.1, g1 t.2) :: hiD p))))
      rw [hb]
      show _ = K.add (coeff K e (lo1 p))
        (K.add (Found.Mot1.coeff.selC (natEqL (addV [0, 1] (g1 t.2)) e) (K.mul K.one t.1) K.zero)
          (coeff K e (mulT K (K.one, [0, 1]) (hiD p))))
      cases hk : e1 t.2 with
      | zero => rw [hk] at hb; exact Bool.noConfusion hb
      | succ k =>
        rw [f1g1 t.2 h.1 k hk, K.one_mul, split1 e p h.2, add_lc K]

theorem lo1_zero_at (e : Mon) (he : (e1 e = 0) -> False) : forall p : Pol R, coeff K e (lo1 p) = K.zero
  | [] => rfl
  | t :: p => by
    show coeff K e (lo1.selP (Nat.beq (e1 t.2) 0) (t :: lo1 p) (lo1 p)) = K.zero
    cases hb : Nat.beq (e1 t.2) 0 with
    | false => exact lo1_zero_at e he p
    | true =>
      show K.add (Found.Mot1.coeff.selC (natEqL t.2 e) t.1 K.zero) (coeff K e (lo1 p)) = K.zero
      rw [lo1_zero_at e he p]
      cases hn : natEqL t.2 e with
      | false => exact K.zero_add K.zero
      | true =>
        rw [<- natEqL_eq _ _ hn] at he
        exact False.elim (he (Found.Mot26.beq_eq _ _ hb))

/-- The x_1-free terms of A vanish when they vanish at every normalised exponent without x_1. -/
theorem lo1_zero (p : Pol R) (hp : NmP p) (h0 : forall m, Nm m -> e1 m = 0 -> coeff K m p = K.zero) :
    forall e, coeff K e (lo1 p) = K.zero := by
  intro e
  cases he : e1 e with
  | succ k => exact lo1_zero_at K e (fun h => Nat.noConfusion (he.symm.trans h)) p
  | zero =>
    have s := split1 K e p hp
    rw [coeff_low K e he, DetChain.add_zero' K] at s
    rw [<- s]
    cases hn : natEqL (nrm e) e with
    | true => exact h0 e (natEqL_eq _ _ hn) he
    | false =>
      refine nmP_coeff K e (fun q => ?_) p hp
      rw [q, natEqL_refl] at hn
      exact Bool.noConfusion hn

/-- Exactness on normalised polynomials. -/
theorem kos_norm (A B : Pol R) (hA : NmP A) (hB : NmP B) (h : PEq K (addP (mulP K (x0 K) A) (mulP K (x1 K) B)) []) :
    PEq K A (mulP K (x1 K) (hiD A)) /\ forall m, coeff K m B = K.neg (coeff K m (mulP K (x0 K) (hiD A))) := by
  have hA1 : PEq K A (mulP K (x1 K) (hiD A)) := by
    intro e
    rw [split1 K e A hA, coeff_x1 K e (hiD A)]
    rw [lo1_zero K A hA (fun m hm hm1 => ?_) e]
    · exact K.zero_add _
    have q := h (addV [1] m)
    rw [coeff_add, coeff_x0 K, coeff_x1 K, coeff_shift K [1] g0 g0_sh m hm A hA,
      coeff_low K _ ((e1_sh0 m).trans hm1) B, DetChain.add_zero' K] at q
    exact q
  refine And.intro hA1 (fun m => ?_)
  have hC : NmP (mulP K (x0 K) (hiD A)) := nmP_shift K [1] nrm_sh0 _ (nmP_hiD A)
  cases hn : natEqL (nrm m) m with
  | false =>
    have hm : Nm m -> False := fun q => by
      rw [q, natEqL_refl] at hn
      exact Bool.noConfusion hn
    rw [nmP_coeff K m hm B hB, nmP_coeff K m hm _ hC, Found.Mot13.neg_zero' K]
  | true =>
    have hm : Nm m := natEqL_eq _ _ hn
    have q := h (addV [0, 1] m)
    rw [coeff_add] at q
    have q1 : coeff K (addV [0, 1] m) (mulP K (x0 K) A) = coeff K m (mulP K (x0 K) (hiD A)) := by
      rw [mul_congr_r K (x0 K) A _ hA1 (addV [0, 1] m), <- coeff_mulP_assoc,
        Found.Mot14.mul_congr_l K (mulP K (x0 K) (x1 K)) (mulP K (x1 K) (x0 K)) (hiD A)
          (fun e => coeff_mulP_comm K e (x0 K) (x1 K)) (addV [0, 1] m), coeff_mulP_assoc,
        coeff_x1 K, coeff_shift K [0, 1] g1 g1_sh m hm _ hC]
    rw [q1, coeff_x1 K, coeff_shift K [0, 1] g1 g1_sh m hm B hB] at q
    exact DetChain.neg_unique K _ _ ((K.add_comm _ _).trans q)

/-- The Koszul complex of x_0, x_1 is exact in the middle: if x_0 a + x_1 b = 0 (up to trailing
    zeros) then a = x_1 c and b = - x_0 c for some c. -/
theorem kos_exact (a b : Pol R) (h : PEqN K (addP (mulP K (x0 K) a) (mulP K (x1 K) b)) []) :
    Exists fun c : Pol R => PEqN K a (mulP K (x1 K) c) /\ PEqN K b (negP K (mulP K (x0 K) c)) := by
  have hA := nmP_normP a
  have hB := nmP_normP b
  have hC : NmP (mulP K (x0 K) (hiD (normP a))) := nmP_shift K [1] nrm_sh0 _ (nmP_hiD _)
  have hC1 : NmP (mulP K (x1 K) (hiD (normP a))) := nmP_shift K [0, 1] nrm_sh1 _ (nmP_hiD _)
  have en : normP (addP (mulP K (x0 K) a) (mulP K (x1 K) b)) = addP (mulP K (x0 K) (normP a)) (mulP K (x1 K) (normP b)) := by
    show normP (mulP K (x0 K) a ++ mulP K (x1 K) b) = _
    rw [Found.Mot19.normP_app, Found.Mot19.normP_mul K a, Found.Mot19.normP_mul K b]
    show normP (mulP K (x0 K) (normP a)) ++ normP (mulP K (x1 K) (normP b)) = _
    rw [normP_id (mulP K (x0 K) (normP a)) (nmP_shift K [1] nrm_sh0 _ hA),
      normP_id (mulP K (x1 K) (normP b)) (nmP_shift K [0, 1] nrm_sh1 _ hB)]
    rfl
  have h' : PEq K (addP (mulP K (x0 K) (normP a)) (mulP K (x1 K) (normP b))) [] := fun e => by
    rw [<- en]
    exact h e
  have ⟨k1, k2⟩ := kos_norm K (normP a) (normP b) hA hB h'
  refine Exists.intro (hiD (normP a)) (And.intro (fun e => ?_) (fun e => ?_))
  · show coeff K e (normP a) = coeff K e (normP (mulP K (x1 K) (hiD (normP a))))
    rw [normP_id _ hC1]
    exact k1 e
  · show coeff K e (normP b) = coeff K e (normP (negP K (mulP K (x0 K) (hiD (normP a)))))
    rw [normP_neg K, normP_id _ hC, coeff_negP]
    exact k2 e

end

end Found.Mot31

#print axioms Found.Mot31.and_false'
#print axioms Found.Mot31.cz_cons
#print axioms Found.Mot31.nm_tail
#print axioms Found.Mot31.nrm_sh0
#print axioms Found.Mot31.nrm_sh1
#print axioms Found.Mot31.g0_sh
#print axioms Found.Mot31.g1_sh
#print axioms Found.Mot31.natEq_inj
#print axioms Found.Mot31.coeff_single
#print axioms Found.Mot31.coeff_x0
#print axioms Found.Mot31.coeff_x1
#print axioms Found.Mot31.coeff_shift
#print axioms Found.Mot31.nmP_shift
#print axioms Found.Mot31.nmP_app
#print axioms Found.Mot31.nmP_normP
#print axioms Found.Mot31.normP_id
#print axioms Found.Mot31.nmP_coeff
#print axioms Found.Mot31.e1_sh0
#print axioms Found.Mot31.high_form
#print axioms Found.Mot31.sh1_low
#print axioms Found.Mot31.coeff_low
#print axioms Found.Mot31.f1g1
#print axioms Found.Mot31.nmP_hiD
#print axioms Found.Mot31.add_lc
#print axioms Found.Mot31.split1
#print axioms Found.Mot31.lo1_zero_at
#print axioms Found.Mot31.lo1_zero
#print axioms Found.Mot31.kos_norm
#print axioms Found.Mot31.kos_exact

/-
  T333 piece Mot25. found/Mot25 -- if the ideal contains a power x_i^k of every variable, every
  polynomial is an element of the ideal plus a polynomial with all exponents below k (definition
  ladder toward intersection numbers, the standard conjectures and motives).

  pv i k is the exponent vector of x_i^k. bigE m k says some exponent of m is at least k; then m is
  m' + pv i k for some i and m', with x_i^k having no more variables than m (big_split). If the
  ideal of gs contains x_i^k for every variable x_i, i < N, every monomial with a big exponent and at
  most N variables lies in it (big_in), and every polynomial p with at most N variables is q + sm p,
  q in the ideal and sm p the terms of p with all exponents below k (box_decomp). So the quotient
  by such an ideal is spanned by the finitely many monomials of the box [0,k)^N.
    * pv, bigE, smC, sm;
    * ble_split, big_split, mono_pv, big_in, box_decomp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot24

namespace Found.Mot25

open DetChain (CRing)
open Found.Mot1 (Mon Pol PEq addP addV mulP coeff_add)
open Found.Mot2 (InId)
open Found.Mot13 (inId_peq)
open Found.Mot15 (inId_add inId_mul)
open Found.Mot16 (inId_zero)
open Found.Mot17 (mul_one')
open Found.Mot19 (addV_nil_r)
open Found.Mot23 (fits allFit band_l band_r)

/-- The exponent vector of x_i^k. -/
def pv : Nat -> Nat -> Mon
  | 0, k => [k]
  | i + 1, k => 0 :: pv i k

/-- Some exponent is at least k. -/
def bigE (k : Nat) : Mon -> Bool
  | [] => false
  | a :: v => Nat.ble k a || bigE k v

theorem ble_split : forall k a : Nat, Nat.ble k a = true -> Exists fun j => a = k + j
  | 0, a, _ => Exists.intro a (Nat.zero_add a).symm
  | _ + 1, 0, h => Bool.noConfusion h
  | k + 1, a + 1, h => by
    have ⟨j, e⟩ := ble_split k a h
    exact Exists.intro j (by rw [e, Nat.succ_add])

theorem big_split (k : Nat) : forall m : Mon, bigE k m = true ->
    Exists fun i => Exists fun m' : Mon => addV m' (pv i k) = m /\ forall N, fits m N = true -> fits (pv i k) N = true
  | [], h => Bool.noConfusion h
  | a :: v, h => by
    cases hb : Nat.ble k a with
    | true =>
      have ⟨j, e⟩ := ble_split k a hb
      refine Exists.intro 0 (Exists.intro (j :: v) (And.intro ?_ ?_))
      · show (j + k) :: addV v [] = a :: v
        rw [addV_nil_r, Nat.add_comm j k, e]
      · intro N hN
        cases N with
        | zero => exact Bool.noConfusion hN
        | succ N => rfl
    | false =>
      have hv : bigE k v = true := by
        have h' : (Nat.ble k a || bigE k v) = true := h
        rw [hb] at h'
        exact h'
      have ⟨i, m', e, hf⟩ := big_split k v hv
      refine Exists.intro (i + 1) (Exists.intro (a :: m') (And.intro ?_ ?_))
      · show (a + 0) :: addV m' (pv i k) = a :: v
        rw [e]
        rfl
      · intro N hN
        cases N with
        | zero => exact Bool.noConfusion hN
        | succ N => exact hf N hN

section
variable {R : Type} (K : CRing R)

theorem mono_pv (c : R) (m' : Mon) (i k : Nat) :
    PEq K [(c, addV m' (pv i k))] (mulP K [(c, m')] [(K.one, pv i k)]) := fun e => by
  show Found.Mot1.coeff K e [(c, addV m' (pv i k))] = Found.Mot1.coeff K e (addP [(K.mul c K.one, addV m' (pv i k))] [])
  rw [coeff_add, mul_one' K]
  exact (DetChain.add_zero' K _).symm

/-- A monomial with a big exponent lies in an ideal containing the powers x_i^k. -/
theorem big_in (gs : List (Pol R)) (k N : Nat)
    (H : forall i, fits (pv i k) N = true -> InId K gs [(K.one, pv i k)])
    (c : R) (m : Mon) (hb : bigE k m = true) (hf : fits m N = true) : InId K gs [(c, m)] := by
  have ⟨i, m', e, hp⟩ := big_split k m hb
  rw [<- e]
  exact inId_peq K gs _ _ (mono_pv K c m' i k) (inId_mul K gs [(c, m')] _ (H i (hp N hf)))

def smC : Bool -> R × Mon -> Pol R -> Pol R
  | true, _, r => r
  | false, t, r => t :: r

/-- The terms with all exponents below k. -/
def sm (k : Nat) : Pol R -> Pol R
  | [] => []
  | t :: p => smC (bigE k t.2) t (sm k p)

/-- p = q + sm k p with q in the ideal. -/
theorem box_decomp (gs : List (Pol R)) (k N : Nat)
    (H : forall i, fits (pv i k) N = true -> InId K gs [(K.one, pv i k)]) :
    forall p : Pol R, allFit N p = true -> Exists fun q => InId K gs q /\ PEq K p (addP q (sm k p))
  | [], _ => Exists.intro [] (And.intro (inId_zero K _) (fun _ => rfl))
  | t :: p, hf => by
    have ⟨q, hq, e⟩ := box_decomp gs k N H p (band_r hf)
    cases hb : bigE k t.2 with
    | true =>
      refine Exists.intro (t :: q) (And.intro (inId_add K gs [t] q (big_in K gs k N H t.1 t.2 hb (band_l hf)) hq) (fun m => ?_))
      show K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL t.2 m) t.1 K.zero) (Found.Mot1.coeff K m p) =
        K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL t.2 m) t.1 K.zero) (Found.Mot1.coeff K m (addP q (smC (bigE k t.2) t (sm k p))))
      rw [hb, e m]
      rfl
    | false =>
      refine Exists.intro q (And.intro hq (fun m => ?_))
      show K.add (Found.Mot1.coeff.selC (Found.Mot1.natEqL t.2 m) t.1 K.zero) (Found.Mot1.coeff K m p) =
        Found.Mot1.coeff K m (addP q (smC (bigE k t.2) t (sm k p)))
      rw [hb, e m, coeff_add, coeff_add]
      show K.add _ (K.add _ _) = K.add _ (K.add _ _)
      rw [<- K.add_assoc, K.add_comm (Found.Mot1.coeff.selC (Found.Mot1.natEqL t.2 m) t.1 K.zero), K.add_assoc]

end

end Found.Mot25

#print axioms Found.Mot25.ble_split
#print axioms Found.Mot25.big_split
#print axioms Found.Mot25.mono_pv
#print axioms Found.Mot25.big_in
#print axioms Found.Mot25.box_decomp

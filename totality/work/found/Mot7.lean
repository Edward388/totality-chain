/-
  T333 piece Mot7. found/Mot7 -- the product variety, generators in their own ideal, and
  correspondences (definition ladder toward the standard conjectures and motives).

  Every exponent vector listed by monsDeg v d has total degree d (mons_deg). Hence every generator
  of the Segre product (Mot6.prodGens) is homogeneous and prodV X Y is a projective variety. A
  generator lies in the ideal of any list that contains it (inId_mem: coefficient 1 at its place,
  0 elsewhere). A correspondence from X to Y is an algebraic cycle on X x Y (Mot3.Cycle).
    * mem_app_or, mem_flatMap', subN_add, goA_deg, mons_deg, homog_prod,
      prodV, coeff_one_mul, zeros, comb_zeros, inId_mem, Corr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot6

namespace Found.Mot7

open DetChain (CRing)
open Found.Mot1 (Mon Pol tdeg Homog coeff PEq addP mulP mulT natEqL coeff_add)
open Found.Mot2 (PVar InId)
open Found.Mot3 (Cycle)
open Found.Mot4 (monsDeg goA mons0 subN)
open Found.Mot5 (AllD homog_of_terms)
open Found.Mot6 (prodGens minors minor segX segY degs pairs allD_segX allD_segY allD_minor)

theorem mem_app_or {A : Type} (x : A) : forall (a b : List A), x ∈ a ++ b -> x ∈ a \/ x ∈ b
  | [], _, h => Or.inr h
  | y :: a, b, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head a)
    | tail _ h2 =>
      cases mem_app_or x a b h2 with
      | inl h3 => exact Or.inl (List.Mem.tail y h3)
      | inr h3 => exact Or.inr h3

theorem mem_flatMap' {A B : Type} (f : A -> List B) (y : B) : forall l : List A,
    y ∈ l.flatMap f -> Exists fun x => x ∈ l /\ y ∈ f x
  | [], h => nomatch h
  | a :: l, h => by
    have e : (a :: l).flatMap f = f a ++ l.flatMap f := rfl
    rw [e] at h
    cases mem_app_or y _ _ h with
    | inl h1 => exact Exists.intro a (And.intro (List.Mem.head l) h1)
    | inr h1 =>
      have ⟨x, hx, hy⟩ := mem_flatMap' f y l h1
      exact Exists.intro x (And.intro (List.Mem.tail a hx) hy)

theorem subN_add : forall a b : Nat, b <= a -> b + subN a b = a
  | a, 0, _ => by
    cases a with
    | zero => rfl
    | succ a => exact Nat.zero_add (a + 1)
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    show (b + 1) + subN a b = a + 1
    rw [Nat.add_right_comm, subN_add a b (Nat.le_of_succ_le_succ h)]

theorem goA_deg (f : Nat -> List Mon) (hf : forall e x, x ∈ f e -> tdeg x = e) (d : Nat) :
    forall a, a <= d -> forall m, m ∈ goA f d a -> tdeg m = d
  | 0, _, m, h => by
    have ⟨x, hx, e⟩ := Found.Mot6.mem_map' (fun m => 0 :: m) m (f d) h
    rw [<- e]
    show 0 + tdeg x = d
    rw [hf d x hx, Nat.zero_add]
  | a + 1, ha, m, h => by
    have e0 : goA f d (a + 1) = (f (subN d (a + 1))).map (fun m => (a + 1) :: m) ++ goA f d a := rfl
    rw [e0] at h
    cases mem_app_or m _ _ h with
    | inl h1 =>
      have ⟨x, hx, e⟩ := Found.Mot6.mem_map' (fun m => (a + 1) :: m) m _ h1
      rw [<- e]
      show (a + 1) + tdeg x = d
      rw [hf _ x hx, subN_add d (a + 1) ha]
    | inr h1 => exact goA_deg f hf d a (Nat.le_trans (Nat.le_succ a) ha) m h1

theorem mons_deg : forall (v d : Nat) (m : Mon), m ∈ monsDeg v d -> tdeg m = d
  | 0, 0, m, h => by
    cases h with
    | head => rfl
    | tail _ h2 => exact nomatch h2
  | 0, _ + 1, _, h => nomatch h
  | v + 1, d, m, h => goA_deg (monsDeg v) (fun e x hx => mons_deg v e x hx) d d (Nat.le_refl d) m h

section
variable {R : Type} (K : CRing R)

theorem homog_prod (X Y : PVar K) : forall g, g ∈ prodGens K X Y -> Exists fun d => Homog K d g := by
  intro g hg
  cases mem_app_or g _ _ hg with
  | inl h1 =>
    cases mem_app_or g _ _ h1 with
    | inl h2 =>
      have ⟨p, _, hp⟩ := mem_flatMap' _ g _ h2
      have ⟨q, _, e⟩ := Found.Mot6.mem_map' _ g _ hp
      rw [<- e]
      exact Exists.intro 2 (homog_of_terms K 2 _ (allD_minor K _ _ _ _ _ _))
    | inr h2 =>
      have ⟨f, _, h3⟩ := mem_flatMap' _ g _ h2
      have ⟨e, _, h4⟩ := mem_flatMap' _ g _ h3
      have ⟨b, hb, eb⟩ := Found.Mot6.mem_map' _ g _ h4
      rw [<- eb]
      exact Exists.intro e (homog_of_terms K e _ (allD_segX _ _ e f b (mons_deg _ e b hb)))
  | inr h1 =>
    have ⟨f, _, h3⟩ := mem_flatMap' _ g _ h1
    have ⟨e, _, h4⟩ := mem_flatMap' _ g _ h3
    have ⟨a, ha, ea⟩ := Found.Mot6.mem_map' _ g _ h4
    rw [<- ea]
    exact Exists.intro e (homog_of_terms K e _ (allD_segY _ _ e f a (mons_deg _ e a ha)))

/-- The product variety X x Y in P^((n+1)(m+1)-1). -/
def prodV (X Y : PVar K) : PVar K where
  n := (X.n + 1) * (Y.n + 1) - 1
  gens := prodGens K X Y
  homog := homog_prod K X Y

/-- Multiplying by the constant 1 keeps every coefficient. -/
theorem coeff_one_mul (e : Mon) : forall g : Pol R, coeff K e (mulT K (K.one, []) g) = coeff K e g
  | [] => rfl
  | s :: g => by
    show K.add (Found.Mot1.coeff.selC (natEqL s.2 e) (K.mul K.one s.1) K.zero) (coeff K e (mulT K (K.one, []) g)) =
      K.add (Found.Mot1.coeff.selC (natEqL s.2 e) s.1 K.zero) (coeff K e g)
    rw [K.one_mul, coeff_one_mul e g]

/-- The zero coefficient lists: c_i = 0 for every generator. -/
def zeros : Nat -> List (Pol R)
  | 0 => []
  | k + 1 => [] :: zeros k

theorem comb_zeros : forall gs : List (Pol R), Found.Mot2.InId.comb K (zeros gs.length) gs = []
  | [] => rfl
  | _ :: gs => by
    show addP (mulP K [] _) (Found.Mot2.InId.comb K (zeros gs.length) gs) = []
    rw [comb_zeros gs]
    rfl

/-- A generator lies in the ideal of any list that contains it. -/
theorem inId_mem (g : Pol R) : forall gs : List (Pol R), g ∈ gs -> InId K gs g
  | [], h => nomatch h
  | h0 :: gs, h => by
    cases h with
    | head =>
      refine Exists.intro ([(K.one, [])] :: zeros gs.length) (fun e => ?_)
      show coeff K e g = coeff K e (addP (mulT K (K.one, []) g ++ []) (Found.Mot2.InId.comb K (zeros gs.length) gs))
      rw [comb_zeros K gs, coeff_add]
      show coeff K e g = K.add (coeff K e (addP (mulT K (K.one, []) g) [])) K.zero
      rw [coeff_add, coeff_one_mul]
      show coeff K e g = K.add (K.add (coeff K e g) K.zero) K.zero
      rw [DetChain.add_zero', DetChain.add_zero']
    | tail _ h2 =>
      have ⟨cs, hc⟩ := inId_mem g gs h2
      refine Exists.intro ([] :: cs) (fun e => ?_)
      show coeff K e g = coeff K e (addP (mulP K [] h0) (Found.Mot2.InId.comb K cs gs))
      rw [coeff_add, hc e]
      exact (K.zero_add _).symm

/-- A correspondence from X to Y: an algebraic cycle on X x Y. -/
def Corr (X Y : PVar K) : Type := Cycle K (prodV K X Y)

end

end Found.Mot7

#print axioms Found.Mot7.mem_app_or
#print axioms Found.Mot7.mem_flatMap'
#print axioms Found.Mot7.subN_add
#print axioms Found.Mot7.goA_deg
#print axioms Found.Mot7.mons_deg
#print axioms Found.Mot7.homog_prod
#print axioms Found.Mot7.coeff_one_mul
#print axioms Found.Mot7.comb_zeros
#print axioms Found.Mot7.inId_mem

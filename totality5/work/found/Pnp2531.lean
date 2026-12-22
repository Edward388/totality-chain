/-
  T330 piece 2531. found/Pnp2531 -- chain 6-7, RedPP step 3: circuit satisfiability as CNF satisfiability.
  KC C o is the Tseitin translation of the circuit C (Pnp2529.tsC) with two unit clauses: the output wire (2, o) is
  true and the constant variable (3, 0) is false. Soundness (kc_sound): an assignment satisfying KC C o makes the
  circuit output 1 on the input read from tag 0 (for o < |C|). Completeness (kc_comp): if the circuit outputs 1 on z
  then some assignment with tag-0 values z satisfies KC C o. Several circuits get separate variables by shifting
  tags (renF s: tag t becomes t + s); satisfaction of a shifted CNF is satisfaction of the CNF under the shifted
  assignment (cnf_ren), and assignments of disjoint tag ranges glue (cnf_glue).
    * KC, kc_sound, acc_cong, kc_comp, ren, renC, renF, cl_ren, cnf_ren, a0f, cnf_glue.
  CIC dependence: none.
-/
import found.Pnp2529
namespace Found.Pnp2531
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT)
open Found.Pnp679 (Circ rdW evalC accC)
open Found.Pnp2527 (cnfT_app band_t)
open Found.Pnp2529 (tsC tsC_sound tsC_comp Vw)

/-- Circuit satisfiability as a CNF: Tseitin clauses, the output wire true, the constant variable false. -/
def KC (C : Circ) (o : Nat) : List (List Lit) := tsC C 0 0 ++ [[(true, (2, o))], [(false, (3, 0))]]

theorem kc_sound (a : Prod Nat Nat -> Bool) (C : Circ) (o : Nat) (ho : o < C.length) (h : cnfT a (KC C o) = true) :
    rdW (evalC (fun i => a (0, i)) C) o = true := by
  have hs := band_t _ _ ((cnfT_app a _ _).symm.trans h)
  have u : ((a (2, o) || false) && ((!a (3, 0) || false) && true)) = true := hs.2
  have u1 := band_t _ _ u
  have u2 := band_t _ _ u1.2
  have ho' : a (2, o) = true := by
    have q := u1.1; cases e : a (2, o) with
    | true => rfl
    | false => rw [e] at q; exact Bool.noConfusion q
  have h3 : a (3, 0) = false := by
    have q := u2.1; cases e : a (3, 0) with
    | false => rfl
    | true => rw [e] at q; exact Bool.noConfusion q
  have t := tsC_sound a h3 C [] 0 (fun u hu => absurd hu (Nat.not_succ_le_zero _)) hs.1 o
    (by show o < 0 + C.length; rw [Nat.zero_add]; exact ho)
  show rdW (accC (fun i => a (0, i)) [] C) o = true
  rw [← t]; exact ho'

theorem acc_cong (a b : Nat -> Bool) (h : forall i, a i = b i) : forall (C : Circ) (vs : List Bool),
    accC a vs C = accC b vs C
  | [], _ => rfl
  | g :: C, vs => by
    show accC a (vs ++ [Found.Pnp314.evV (Found.Pnp679.rdV a vs) g]) C =
      accC b (vs ++ [Found.Pnp314.evV (Found.Pnp679.rdV b vs) g]) C
    rw [Found.Pnp2527.evV_cong (Found.Pnp679.rdV a vs) (Found.Pnp679.rdV b vs) (fun v => by
      cases v with
      | inl i => exact h i
      | inr _ => rfl) g]
    exact acc_cong a b h C _

/-- The assignment with tag-0 values z and false elsewhere. -/
def a0f (z : Nat -> Bool) (v : Prod Nat Nat) : Bool :=
  match v.1 with
  | 0 => z v.2
  | _ + 1 => false

theorem kc_comp (z : Nat -> Bool) (C : Circ) (o : Nat) (ho : o < C.length) (h : rdW (evalC z C) o = true) :
    Exists fun b : Prod Nat Nat -> Bool => (forall i, b (0, i) = z i) /\ cnfT b (KC C o) = true := by
  have ⟨b, g, c⟩ := tsC_comp C [] 0 (a0f z) rfl (fun u hu => absurd hu (Nat.not_succ_le_zero _))
  have g0 : forall i, b (0, i) = z i := fun i =>
    (g (0, i) ⟨fun e => Nat.noConfusion e, fun e => Nat.noConfusion e⟩).symm
  have g3 : b (3, 0) = false :=
    (g (3, 0) ⟨fun e => Nat.noConfusion (Nat.succ.inj e), fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e))⟩).symm
  have t := tsC_sound b g3 C [] 0 (fun u hu => absurd hu (Nat.not_succ_le_zero _)) c o
    (by show o < 0 + C.length; rw [Nat.zero_add]; exact ho)
  have ev : accC (fun i => b (0, i)) [] C = evalC z C := acc_cong _ _ g0 C []
  refine ⟨b, g0, ?_⟩
  show cnfT b (tsC C 0 0 ++ [[(true, (2, o))], [(false, (3, 0))]]) = true
  rw [cnfT_app, show cnfT b (tsC C 0 0) = true from c]
  show ((b (2, o) || false) && ((!b (3, 0) || false) && true)) = true
  rw [t, ev, h, g3]; rfl

/-- Shift the tag of a literal by s. -/
def ren (s : Nat) (l : Lit) : Lit := (l.1, (l.2.1 + s, l.2.2))

def renC (s : Nat) : List Lit -> List Lit
  | [] => []
  | l :: c => ren s l :: renC s c

def renF (s : Nat) : List (List Lit) -> List (List Lit)
  | [] => []
  | c :: f => renC s c :: renF s f

theorem cl_ren (a : Prod Nat Nat -> Bool) (s : Nat) : forall c : List Lit,
    clT a (renC s c) = clT (fun v => a (v.1 + s, v.2)) c
  | [] => rfl
  | l :: c => by
    show (litT a (ren s l) || clT a (renC s c)) = (litT (fun v => a (v.1 + s, v.2)) l || clT _ c)
    rw [cl_ren a s c]; rfl

/-- **A shifted CNF holds under a iff the CNF holds under the shifted assignment.** -/
theorem cnf_ren (a : Prod Nat Nat -> Bool) (s : Nat) : forall f : List (List Lit),
    cnfT a (renF s f) = cnfT (fun v => a (v.1 + s, v.2)) f
  | [] => rfl
  | c :: f => by
    show (clT a (renC s c) && cnfT a (renF s f)) = (clT _ c && cnfT _ f)
    rw [cl_ren, cnf_ren a s f]

/-- Two CNFs over the same assignment: the conjunction is the append. -/
theorem cnf_glue (a : Prod Nat Nat -> Bool) (A B : List (List Lit)) (hA : cnfT a A = true) (hB : cnfT a B = true) :
    cnfT a (A ++ B) = true := by
  rw [cnfT_app, hA, hB]; rfl

end Found.Pnp2531

#print axioms Found.Pnp2531.kc_sound
#print axioms Found.Pnp2531.acc_cong
#print axioms Found.Pnp2531.kc_comp
#print axioms Found.Pnp2531.cl_ren
#print axioms Found.Pnp2531.cnf_ren
#print axioms Found.Pnp2531.cnf_glue

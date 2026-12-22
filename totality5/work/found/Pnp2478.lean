/-
  T330 piece 2478. found/Pnp2478 -- W37 tool (b'), step 1: sparse F_3 character sums are closed under projections.
  Walls avoided: W44 (exact), W41 (no gate is killed; projections only fix bits or rename them), W8. A projection
  replaces each input bit i by a constant or an input variable (tau i : Sum Bool Nat, as in the Sigma_3 templates of
  Pnp2464). Then a character of the new bits is a constant times a character of the old bits (chi_sub), so a sum of
  B characters stays a sum of B characters (sumF_sub, len_sub). This turns any exact sparse table of a Sig3Lang
  decider into an exact sparse table of the projected function, whatever the decider's syntax.
    * tv, RangeOK, subC, subC_inl, subC_inr, z_as, chi_sub, mapSub, sumF_sub, len_sub, z_comm, z_ac.
  CIC dependence: none.
-/
import found.Pnp2475
import lib.Semi
namespace Found.Pnp2478
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (xorS z_a1)
open Found.Pnp2468 (chiF pm chiF_xor chiF_ind ind)
open Found.Pnp2469 (E sumF chiE)

/-- The value of a projected bit. -/
def tv (x : Nat -> Bool) : Sum Bool Nat -> Bool
  | Sum.inl b => b
  | Sum.inr p => x p

/-- Every variable bit among the first N points below n. -/
def RangeOK (n : Nat) : Nat -> (Nat -> Sum Bool Nat) -> Prop
  | 0, _ => True
  | N + 1, τ => (match τ 0 with | Sum.inl _ => True | Sum.inr p => p < n) /\ RangeOK n N (fun i => τ (i + 1))

/-- The constant and the set of a projected character. -/
def subC : Nat -> (Nat -> Bool) -> (Nat -> Sum Bool Nat) -> Prod Z3 (Nat -> Bool)
  | 0, _, _ => (a1, E)
  | N + 1, S, τ =>
    match τ 0 with
    | Sum.inl b => (zmul (cond (S 0) (pm b) a1) (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).1,
        (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).2)
    | Sum.inr p => ((subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).1,
        xorS (cond (S 0) (ind p) E) (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).2)

theorem z_comm : forall a b : Z3, zmul a b = zmul b a := by intro a b; cases a <;> cases b <;> rfl
theorem z_ac : forall a b c : Z3, zmul a (zmul b c) = zmul b (zmul a c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem z_as : forall a b c : Z3, zmul (zmul a b) c = zmul a (zmul b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem subC_inl (N : Nat) (S : Nat -> Bool) (τ : Nat -> Sum Bool Nat) (b : Bool) (e : τ 0 = Sum.inl b) :
    subC (N + 1) S τ = (zmul (cond (S 0) (pm b) a1) (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).1,
      (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).2) := by
  show (match τ 0 with
    | Sum.inl b => (zmul (cond (S 0) (pm b) a1) (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).1,
        (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).2)
    | Sum.inr p => ((subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).1,
        xorS (cond (S 0) (ind p) E) (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).2)) = _
  rw [e]

theorem subC_inr (N : Nat) (S : Nat -> Bool) (τ : Nat -> Sum Bool Nat) (p : Nat) (e : τ 0 = Sum.inr p) :
    subC (N + 1) S τ = ((subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).1,
      xorS (cond (S 0) (ind p) E) (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).2) := by
  show (match τ 0 with
    | Sum.inl b => (zmul (cond (S 0) (pm b) a1) (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).1,
        (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).2)
    | Sum.inr p => ((subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).1,
        xorS (cond (S 0) (ind p) E) (subC N (Found.Pnp2466.sh S) (fun i => τ (i + 1))).2)) = _
  rw [e]

/-- **A projected character is a constant times a character.** -/
theorem chi_sub (n : Nat) (x : Nat -> Bool) : forall (N : Nat) (S : Nat -> Bool) (τ : Nat -> Sum Bool Nat),
    RangeOK n N τ -> chiF N S (fun i => tv x (τ i)) = zmul (subC N S τ).1 (chiF n (subC N S τ).2 x)
  | 0, _, _, _ => by show a1 = zmul a1 (chiF n E x); rw [chiE]; rfl
  | N + 1, S, τ, h => by
    show zmul (cond (S 0) (pm (tv x (τ 0))) a1) (chiF N (Found.Pnp2466.sh S) (fun i => tv x (τ (i + 1)))) = _
    rw [chi_sub n x N (Found.Pnp2466.sh S) (fun i => τ (i + 1)) h.2]
    have h1 := h.1
    cases e : τ 0 with
    | inl b =>
      rw [subC_inl N S τ b e]
      show zmul (cond (S 0) (pm b) a1) (zmul _ _) = zmul (zmul (cond (S 0) (pm b) a1) _) _
      rw [z_as]
    | inr p =>
      have hp : p < n := by rw [e] at h1; exact h1
      rw [subC_inr N S τ p e]
      show zmul (cond (S 0) (pm (x p)) a1) (zmul _ _) = zmul _ (chiF n (xorS (cond (S 0) (ind p) E) _) x)
      rw [chiF_xor, z_ac]
      show zmul _ (zmul (cond (S 0) (pm (x p)) a1) _) = zmul _ (zmul (chiF n (cond (S 0) (ind p) E) x) _)
      cases S 0 with
      | false => show zmul _ (zmul a1 _) = zmul _ (zmul (chiF n E x) _); rw [chiE]
      | true => show zmul _ (zmul (pm (x p)) _) = zmul _ (zmul (chiF n (ind p) x) _); rw [chiF_ind n p x hp]

def mapSub (N : Nat) (τ : Nat -> Sum Bool Nat) : List (Prod Z3 (Nat -> Bool)) -> List (Prod Z3 (Nat -> Bool))
  | [] => []
  | q :: L => (zmul q.1 (subC N q.2 τ).1, (subC N q.2 τ).2) :: mapSub N τ L

/-- **Projected sparse sums stay sparse.** -/
theorem sumF_sub (n N : Nat) (x : Nat -> Bool) (τ : Nat -> Sum Bool Nat) (h : RangeOK n N τ) :
    forall L : List (Prod Z3 (Nat -> Bool)), sumF N L (fun i => tv x (τ i)) = sumF n (mapSub N τ L) x
  | [] => rfl
  | q :: L => by
    show zadd (zmul q.1 (chiF N q.2 (fun i => tv x (τ i)))) (sumF N L (fun i => tv x (τ i))) =
      zadd (zmul (zmul q.1 (subC N q.2 τ).1) (chiF n (subC N q.2 τ).2 x)) (sumF n (mapSub N τ L) x)
    rw [chi_sub n x N q.2 τ h, sumF_sub n N x τ h L, z_as]

theorem len_sub (N : Nat) (τ : Nat -> Sum Bool Nat) : forall L : List (Prod Z3 (Nat -> Bool)),
    (mapSub N τ L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_sub N τ L)

end Found.Pnp2478

#print axioms Found.Pnp2478.z_comm
#print axioms Found.Pnp2478.z_ac
#print axioms Found.Pnp2478.z_as
#print axioms Found.Pnp2478.subC_inl
#print axioms Found.Pnp2478.subC_inr
#print axioms Found.Pnp2478.chi_sub
#print axioms Found.Pnp2478.sumF_sub
#print axioms Found.Pnp2478.len_sub

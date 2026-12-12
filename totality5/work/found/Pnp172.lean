/-
  T330 piece 172. found/Pnp172 -- a decoder for the pigeonhole variable code (proof complexity
  ladder, step 3: bounded-depth Frege).

  For a code cd, dcOf cd N v searches pigeons i < N + 1 and holes j < N for cd i j = v
  (findI, findJ). Every answer is in range with the right code (findI_spec), an answer exists
  when the value is a code in range (findI_ex), and when cd is injective on the board the answer
  for cd i j is (i, j) (dcOf_code). For the code var N i j = i * N + j (Pnp65) this gives the
  two decoder conditions used by php_no_refutation (dcV_rng, dcV_var).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp171

namespace Found.Pnp172

open Found.Pnp65 (var var_inj)
open Found.Pnp115 (beq_eq beq_self)
open Found.Pnp139 (bsel)
open Found.Pnp170 (lt_succ_cases)

def optOr {α : Type} : Option α -> Option α -> Option α
  | some a, _ => some a
  | none, y => y

def findJ (cd : Nat -> Nat -> Nat) (v i : Nat) : Nat -> Option (Nat × Nat)
  | 0 => none
  | j + 1 => optOr (findJ cd v i j) (bsel (Nat.beq (cd i j) v) (some (i, j)) none)

def findI (cd : Nat -> Nat -> Nat) (v M : Nat) : Nat -> Option (Nat × Nat)
  | 0 => none
  | i + 1 => optOr (findI cd v M i) (findJ cd v i M)

def dcOf (cd : Nat -> Nat -> Nat) (N v : Nat) : Option (Nat × Nat) := findI cd v N (N + 1)

theorem optOr_some {α : Type} (x y : Option α) (p : α) (h : optOr x y = some p) : x = some p \/ y = some p := by
  cases x with
  | some a => exact Or.inl h
  | none => exact Or.inr h

theorem bsel_some (b : Bool) (p q : Nat × Nat) (h : bsel b (some p) none = some q) : b = true /\ p = q := by
  cases b with
  | true =>
    have h' : some p = some q := h
    cases h'
    exact And.intro rfl rfl
  | false =>
    have h' : (none : Option (Nat × Nat)) = some q := h
    cases h'

theorem findJ_spec (cd : Nat -> Nat -> Nat) (v i : Nat) : forall n p, findJ cd v i n = some p ->
    p.1 = i /\ p.2 < n /\ cd p.1 p.2 = v
  | 0, p, h => by
    have h' : (none : Option (Nat × Nat)) = some p := h
    cases h'
  | n + 1, p, h => by
    cases optOr_some _ _ p h with
    | inl h1 =>
      have r := findJ_spec cd v i n p h1
      exact And.intro r.1 (And.intro (Nat.lt_succ_of_lt r.2.1) r.2.2)
    | inr h2 =>
      have r := bsel_some _ _ _ h2
      rw [<- r.2]
      exact And.intro rfl (And.intro (Nat.lt_succ_self n) (beq_eq _ _ r.1))

theorem findJ_ex (cd : Nat -> Nat -> Nat) (v i : Nat) : forall n j, j < n -> cd i j = v ->
    Exists fun p => findJ cd v i n = some p
  | 0, j, hj, _ => absurd hj (Nat.not_lt_zero j)
  | n + 1, j, hj, e => by
    cases e1 : findJ cd v i n with
    | some p =>
      refine Exists.intro p ?_
      show optOr (findJ cd v i n) (bsel (Nat.beq (cd i n) v) (some (i, n)) none) = some p
      rw [e1]
      rfl
    | none =>
      cases lt_succ_cases hj with
      | inl h =>
        have ⟨p', hp'⟩ := findJ_ex cd v i n j h e
        rw [e1] at hp'
        cases hp'
      | inr ej =>
        have b : Nat.beq (cd i n) v = true := by rw [<- ej, e]; exact beq_self v
        refine Exists.intro (i, n) ?_
        show optOr (findJ cd v i n) (bsel (Nat.beq (cd i n) v) (some (i, n)) none) = some (i, n)
        rw [e1, b]
        rfl

theorem findI_spec (cd : Nat -> Nat -> Nat) (v M : Nat) : forall n p, findI cd v M n = some p ->
    p.1 < n /\ p.2 < M /\ cd p.1 p.2 = v
  | 0, p, h => by
    have h' : (none : Option (Nat × Nat)) = some p := h
    cases h'
  | n + 1, p, h => by
    cases optOr_some _ _ p h with
    | inl h1 =>
      have r := findI_spec cd v M n p h1
      exact And.intro (Nat.lt_succ_of_lt r.1) r.2
    | inr h2 =>
      have r := findJ_spec cd v n M p h2
      exact And.intro (by rw [r.1]; exact Nat.lt_succ_self n) (And.intro r.2.1 r.2.2)

theorem findI_ex (cd : Nat -> Nat -> Nat) (v M : Nat) : forall n i j, i < n -> j < M -> cd i j = v ->
    Exists fun p => findI cd v M n = some p
  | 0, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, i, j, hi, hj, e => by
    cases e1 : findI cd v M n with
    | some p =>
      refine Exists.intro p ?_
      show optOr (findI cd v M n) (findJ cd v n M) = some p
      rw [e1]
      rfl
    | none =>
      cases lt_succ_cases hi with
      | inl h =>
        have ⟨p', hp'⟩ := findI_ex cd v M n i j h hj e
        rw [e1] at hp'
        cases hp'
      | inr ei =>
        rw [ei] at e
        have ⟨p, hp⟩ := findJ_ex cd v n M j hj e
        refine Exists.intro p ?_
        show optOr (findI cd v M n) (findJ cd v n M) = some p
        rw [e1]
        exact hp

theorem dcOf_rng (cd : Nat -> Nat -> Nat) (N v i j : Nat) (h : dcOf cd N v = some (i, j)) : i < N + 1 :=
  (findI_spec cd v N (N + 1) (i, j) h).1

theorem dcOf_code (cd : Nat -> Nat -> Nat) (N : Nat)
    (inj : forall i j i' j', j < N -> j' < N -> cd i j = cd i' j' -> i = i' /\ j = j')
    (i j : Nat) (hi : i < N + 1) (hj : j < N) : dcOf cd N (cd i j) = some (i, j) := by
  have ⟨p, hp⟩ := findI_ex cd (cd i j) N (N + 1) i j hi hj rfl
  have r := findI_spec cd (cd i j) N (N + 1) p hp
  have e := inj p.1 p.2 i j r.2.1 hj r.2.2
  have ep : p = (i, j) := by
    cases p with
    | mk a b =>
      have e1 : a = i := e.1
      have e2 : b = j := e.2
      rw [e1, e2]
  rw [<- ep]
  exact hp

def dcV (N : Nat) : Nat -> Option (Nat × Nat) := dcOf (var N) N

theorem dcV_rng (N v i j : Nat) (h : dcV N v = some (i, j)) : i < N + 1 := dcOf_rng (var N) N v i j h

theorem dcV_var (N i j : Nat) (hi : i < N + 1) (hj : j < N) : dcV N (var N i j) = some (i, j) :=
  dcOf_code (var N) N (fun a b a' b' hb hb' e => var_inj N a a' b b' hb hb' e) i j hi hj

end Found.Pnp172

#print axioms Found.Pnp172.optOr_some
#print axioms Found.Pnp172.bsel_some
#print axioms Found.Pnp172.findJ_spec
#print axioms Found.Pnp172.findJ_ex
#print axioms Found.Pnp172.findI_spec
#print axioms Found.Pnp172.findI_ex
#print axioms Found.Pnp172.dcOf_rng
#print axioms Found.Pnp172.dcOf_code
#print axioms Found.Pnp172.dcV_rng
#print axioms Found.Pnp172.dcV_var

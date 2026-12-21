/-
  lib/acc/AccEwSplit.lean — T46 shared library, P vs NP cell 4 (A3-EW): the easy-witness dichotomy at one input
  length, by finite search (no excluded middle). V x w is a verifier, witnesses have length m, and a decoder E turns a
  k-bit description into a witness (a witness is easy when it is E d). ewB n m k V E searches the n-bit inputs for one
  that is accepted by some m-bit witness but by no easy witness.
    cube n                   all n-bit words;  mem_cube, cube_len
    anyB, any_of, of_any     Bool search over a list and its two directions
    ewB, ew_false, ew_true   ewB = false ⇒ every accepted n-bit input has an easy witness;
                             ewB = true ⇒ an n-bit input accepted only by hard witnesses
    ew_split                 the dichotomy as a disjunction, decided by the search
  The disjunction over all lengths at once (as used by Impagliazzo–Kabanets–Wigderson and Murray–Williams) needs a
  case split on an infinite family; here it is taken one length at a time, which is what a nondeterministic machine
  guessing a description of length k uses.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwDiag

namespace LibAccEwSplit

/-- prepend a bit to every word. -/
def consL (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | a :: l => (b :: a) :: consL b l

/-- all n-bit words. -/
def cube : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => consL false (cube n) ++ consL true (cube n)

/-- Bool search. -/
def anyB {A : Type} (p : A → Bool) : List A → Bool
  | [] => false
  | a :: l => p a || anyB p l

theorem any_app {A : Type} (p : A → Bool) : ∀ (a b : List A), anyB p (a ++ b) = (anyB p a || anyB p b)
  | [], _ => rfl
  | x :: a, b => by
    show (p x || anyB p (a ++ b)) = ((p x || anyB p a) || anyB p b)
    rw [any_app p a b, Bool.or_assoc]

theorem any_cons (p : List Bool → Bool) (b : Bool) : ∀ l, anyB p (consL b l) = anyB (fun a => p (b :: a)) l
  | [] => rfl
  | a :: l => by
    show (p (b :: a) || anyB p (consL b l)) = (p (b :: a) || anyB (fun a => p (b :: a)) l)
    rw [any_cons p b l]

theorem or_true_l (a b : Bool) (h : a = true) : (a || b) = true := by rw [h]; rfl
theorem or_true_r (a b : Bool) (h : b = true) : (a || b) = true := by rw [h]; cases a <;> rfl

/-- **every n-bit word is found.** -/
theorem any_of : ∀ (n : Nat) (p : List Bool → Bool) (x : List Bool), x.length = n → p x = true → anyB p (cube n) = true
  | 0, p, [], _, h => or_true_l _ _ h
  | 0, _, _ :: _, hx, _ => Nat.noConfusion hx
  | _ + 1, _, [], hx, _ => Nat.noConfusion hx
  | n + 1, p, b :: x, hx, h => by
    show anyB p (consL false (cube n) ++ consL true (cube n)) = true
    rw [any_app, any_cons, any_cons]
    have hx' : x.length = n := Nat.succ.inj hx
    cases b with
    | false => exact or_true_l _ _ (any_of n (fun a => p (false :: a)) x hx' h)
    | true => exact or_true_r _ _ (any_of n (fun a => p (true :: a)) x hx' h)

theorem or_cases (a b : Bool) (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

/-- **a successful search names an n-bit word.** -/
theorem of_any : ∀ (n : Nat) (p : List Bool → Bool), anyB p (cube n) = true → ∃ x : List Bool, x.length = n ∧ p x = true
  | 0, p, h => by
    cases or_cases _ _ h with
    | inl h1 => exact ⟨[], rfl, h1⟩
    | inr h2 => exact Bool.noConfusion h2
  | n + 1, p, h => by
    have h' : (anyB (fun a => p (false :: a)) (cube n) || anyB (fun a => p (true :: a)) (cube n)) = true := by
      have e : anyB p (consL false (cube n) ++ consL true (cube n)) = true := h
      rw [any_app, any_cons, any_cons] at e
      exact e
    cases or_cases _ _ h' with
    | inl h1 =>
      have ⟨x, hx, hp⟩ := of_any n _ h1
      exact ⟨false :: x, congrArg (· + 1) hx, hp⟩
    | inr h2 =>
      have ⟨x, hx, hp⟩ := of_any n _ h2
      exact ⟨true :: x, congrArg (· + 1) hx, hp⟩

theorem not_any (n : Nat) (p : List Bool → Bool) (h : anyB p (cube n) = false) (x : List Bool) (hx : x.length = n) :
    p x = false := by
  cases hp : p x with
  | false => rfl
  | true => rw [any_of n p x hx hp] at h; exact Bool.noConfusion h

section
variable (n m k : Nat) (V : List Bool → List Bool → Bool) (E : List Bool → List Bool)

/-- some m-bit witness. -/
def accB (x : List Bool) : Bool := anyB (V x) (cube m)
/-- some easy witness. -/
def easyB (x : List Bool) : Bool := anyB (fun d => V x (E d)) (cube k)

/-- the search for an input accepted only by hard witnesses. -/
def ewB : Bool := anyB (fun x => accB m V x && !(easyB k V E x)) (cube n)

theorem and_not (a b : Bool) (h : (a && !b) = false) (ha : a = true) : b = true := by
  rw [ha] at h; cases b
  · exact Bool.noConfusion h
  · rfl

/-- **No hard input: every accepted n-bit input has an easy witness.** -/
theorem ew_false (h : ewB n m k V E = false) (x : List Bool) (hx : x.length = n) (w : List Bool) (hw : w.length = m)
    (hv : V x w = true) : ∃ d : List Bool, d.length = k ∧ V x (E d) = true :=
  of_any k _ (and_not _ _ (not_any n _ h x hx) (any_of m (V x) w hw hv))

theorem and_parts (a b : Bool) (h : (a && !b) = true) : a = true ∧ b = false := by
  cases a <;> cases b
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact ⟨rfl, rfl⟩
  · exact Bool.noConfusion h

/-- **A hard input: accepted, but by no easy witness.** -/
theorem ew_true (h : ewB n m k V E = true) : ∃ x : List Bool, x.length = n ∧
    (∃ w : List Bool, w.length = m ∧ V x w = true) ∧ ∀ d : List Bool, d.length = k → V x (E d) = false := by
  have ⟨x, hx, hp⟩ := of_any n _ h
  have ⟨ha, he⟩ := and_parts _ _ hp
  exact ⟨x, hx, of_any m (V x) ha, not_any k _ he⟩

/-- **The dichotomy at length n, decided by the search.** -/
theorem ew_split :
    (∀ x : List Bool, x.length = n → ∀ w : List Bool, w.length = m → V x w = true →
      ∃ d : List Bool, d.length = k ∧ V x (E d) = true) ∨
    (∃ x : List Bool, x.length = n ∧ (∃ w : List Bool, w.length = m ∧ V x w = true) ∧
      ∀ d : List Bool, d.length = k → V x (E d) = false) := by
  cases h : ewB n m k V E with
  | false => exact Or.inl (ew_false n m k V E h)
  | true => exact Or.inr (ew_true n m k V E h)

end

end LibAccEwSplit

#print axioms LibAccEwSplit.any_app
#print axioms LibAccEwSplit.any_cons
#print axioms LibAccEwSplit.or_true_l
#print axioms LibAccEwSplit.or_true_r
#print axioms LibAccEwSplit.any_of
#print axioms LibAccEwSplit.or_cases
#print axioms LibAccEwSplit.of_any
#print axioms LibAccEwSplit.not_any
#print axioms LibAccEwSplit.and_not
#print axioms LibAccEwSplit.ew_false
#print axioms LibAccEwSplit.and_parts
#print axioms LibAccEwSplit.ew_true
#print axioms LibAccEwSplit.ew_split

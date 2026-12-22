/-
  lib/acc/AccCertNec.lean — T46 shared library, P vs NP cell 5' (round 25a of work/PNP_MAG.md): a necessary condition
  for an AND-of-oracle-gates local upper bound. If F is computed by an AND of gates, gate t reading only the positions in
  its list Y_t, then every no-instance T of F has a certificate inside one Y_t: every T' agreeing with T on Y_t is also a
  no-instance. So the no-certificate complexity of F is at most the largest fan-in.
    cert_of_and   the certificate statement
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibAccCertNec

/-- Membership test on a list of positions. -/
def memB (j : Nat) : List Nat → Bool
  | [] => false
  | a :: l => (j == a) || memB j l

/-- The restriction of x to the positions in Y (other positions read as false). -/
def restr (Y : List Nat) (x : Nat → Bool) : Nat → Bool := fun j => if memB j Y = true then x j else false

/-- An oracle gate: the positions it reads and the oracle applied to the restriction. -/
structure Gate where
  Y : List Nat
  O : (Nat → Bool) → Bool

def evG (g : Gate) (x : Nat → Bool) : Bool := g.O (restr g.Y x)

/-- AND of a list of gates. -/
def evAnd : List Gate → (Nat → Bool) → Bool
  | [], _ => true
  | g :: l, x => evG g x && evAnd l x

/-- Agreeing on Y gives the same restriction, pointwise. -/
theorem restr_eq (Y : List Nat) (x x' : Nat → Bool) (h : ∀ j, memB j Y = true → x' j = x j) (j : Nat) :
    restr Y x' j = restr Y x j := by
  unfold restr
  cases hm : memB j Y with
  | false => rfl
  | true => exact h j hm

/-- Gates read only their positions: agreeing restrictions give the same gate value (given pointwise-equal restrictions
    are passed as the same function, which the oracle sees through its argument). -/
theorem evG_congr (g : Gate) (x x' : Nat → Bool) (hO : ∀ f f' : Nat → Bool, (∀ j, f j = f' j) → g.O f = g.O f')
    (h : ∀ j, memB j g.Y = true → x' j = x j) : evG g x' = evG g x :=
  hO _ _ (restr_eq g.Y x x' h)

/-- **Certificate from a local AND.** -/
theorem cert_of_and (gs : List Gate) (hO : ∀ g, g ∈ gs → ∀ f f' : Nat → Bool, (∀ j, f j = f' j) → g.O f = g.O f')
    (T : Nat → Bool) (hT : evAnd gs T = false) :
    ∃ g, g ∈ gs ∧ ∀ T' : Nat → Bool, (∀ j, memB j g.Y = true → T' j = T j) → evAnd gs T' = false := by
  induction gs with
  | nil => exact Bool.noConfusion hT
  | cons g l ih =>
    have hO' : ∀ g', g' ∈ l → ∀ f f' : Nat → Bool, (∀ j, f j = f' j) → g'.O f = g'.O f' :=
      fun g' hg => hO g' (List.Mem.tail g hg)
    cases hg : evG g T with
    | false =>
      refine ⟨g, List.Mem.head l, fun T' hT' => ?_⟩
      have e : evG g T' = false := by
        rw [evG_congr g T T' (hO g (List.Mem.head l)) hT']; exact hg
      show (evG g T' && evAnd l T') = false
      rw [e]; rfl
    | true =>
      have hl : evAnd l T = false := by
        have : (evG g T && evAnd l T) = false := hT
        rw [hg] at this; exact this
      match ih hO' hl with
      | ⟨g', hg', hc⟩ =>
        refine ⟨g', List.Mem.tail g hg', fun T' hT' => ?_⟩
        show (evG g T' && evAnd l T') = false
        rw [hc T' hT']; cases evG g T' <;> rfl

end LibAccCertNec

#print axioms LibAccCertNec.restr_eq
#print axioms LibAccCertNec.evG_congr
#print axioms LibAccCertNec.cert_of_and

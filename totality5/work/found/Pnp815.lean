/-
  T330 piece 815. found/Pnp815 -- unbounded fan-in formulas with modular gates (route (a)-3: the
  ACC0 model, the first target class of PNP_MAP note 47, where the check half A3-SAT is known
  and only the easy-witness half A3-EW is new).

  AF is a formula with variables, negation, and unbounded fan-in AND, OR and MOD m gates (MOD m
  is true when the number of true inputs is not a multiple of m, m >= 2; the count is kept
  modulo m by a residue counter that wraps at m, so no division is used). AFL is a list of such formulas (mutual inductive,
  so every recursion is structural). Evaluation evA, depth dpA and size szA. Facts: AND and OR
  of a list are its conjunction and disjunction (ev_and_nil, ev_and_cons, ev_or_nil, ev_or_cons),
  MOD 2 of two formulas is their exclusive or (ev_mod2_pair), and every gate adds one to the size.
    * AF, AFL, wrapM, cntM, evA, allA, anyA, dpA, dpL, szA, szL, xorB; ev_and_nil, ev_and_cons, ev_or_nil, ev_or_cons,
      ev_mod2_pair.
  Written with ASCII forms only. CIC dependence: none.
-/
namespace Found.Pnp815

mutual
inductive AF where
  | var : Nat -> AF
  | neg : AF -> AF
  | andG : AFL -> AF
  | orG : AFL -> AF
  | modG : Nat -> AFL -> AF
inductive AFL where
  | nil : AFL
  | cons : AF -> AFL -> AFL
end

def wrapM (m r : Nat) : Nat :=
  match Nat.beq r m with
  | true => 0
  | false => r

mutual
def evA (x : Nat -> Bool) : AF -> Bool
  | .var i => x i
  | .neg f => !(evA x f)
  | .andG l => allA x l
  | .orG l => anyA x l
  | .modG m l => match cntM x m l with
    | 0 => false
    | _ + 1 => true
def allA (x : Nat -> Bool) : AFL -> Bool
  | .nil => true
  | .cons f l => evA x f && allA x l
def anyA (x : Nat -> Bool) : AFL -> Bool
  | .nil => false
  | .cons f l => evA x f || anyA x l
/-- The number of true formulas modulo m (a residue counter that wraps at m). -/
def cntM (x : Nat -> Bool) (m : Nat) : AFL -> Nat
  | .nil => 0
  | .cons f l => match evA x f with
    | true => wrapM m (cntM x m l + 1)
    | false => cntM x m l
end

mutual
def dpA : AF -> Nat
  | .var _ => 0
  | .neg f => dpA f
  | .andG l => dpL l + 1
  | .orG l => dpL l + 1
  | .modG _ l => dpL l + 1
def dpL : AFL -> Nat
  | .nil => 0
  | .cons f l => Nat.max (dpA f) (dpL l)
end

mutual
def szA : AF -> Nat
  | .var _ => 0
  | .neg f => szA f + 1
  | .andG l => szL l + 1
  | .orG l => szL l + 1
  | .modG _ l => szL l + 1
def szL : AFL -> Nat
  | .nil => 0
  | .cons f l => szA f + szL l
end

theorem ev_and_nil (x : Nat -> Bool) : evA x (.andG .nil) = true := rfl
theorem ev_and_cons (x : Nat -> Bool) (f : AF) (l : AFL) :
    evA x (.andG (.cons f l)) = (evA x f && evA x (.andG l)) := rfl
theorem ev_or_nil (x : Nat -> Bool) : evA x (.orG .nil) = false := rfl
theorem ev_or_cons (x : Nat -> Bool) (f : AF) (l : AFL) :
    evA x (.orG (.cons f l)) = (evA x f || evA x (.orG l)) := rfl

def xorB : Bool -> Bool -> Bool
  | true, b => !b
  | false, b => b

theorem ev_mod2_pair (x : Nat -> Bool) (f g : AF) :
    evA x (.modG 2 (.cons f (.cons g .nil))) = xorB (evA x f) (evA x g) := by
  show (match (match evA x f with
    | true => wrapM 2 ((match evA x g with
        | true => wrapM 2 (0 + 1)
        | false => 0) + 1)
    | false => (match evA x g with
        | true => wrapM 2 (0 + 1)
        | false => 0)) with | 0 => false | _ + 1 => true) = _
  cases evA x f <;> cases evA x g <;> rfl

end Found.Pnp815

#print axioms Found.Pnp815.ev_and_nil
#print axioms Found.Pnp815.ev_and_cons
#print axioms Found.Pnp815.ev_or_nil
#print axioms Found.Pnp815.ev_or_cons
#print axioms Found.Pnp815.ev_mod2_pair

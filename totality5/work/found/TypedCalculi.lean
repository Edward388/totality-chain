/-
  T144. found/TypedCalculi — typed calculi as points on the λ coordinate:
  * PCF: simply typed λ with naturals, if-zero and a fixed-point operator;
    environment semantics with fuel (no substitution), a type checker, and
    computations: the factorial written with fix evaluates to 120, and the
    term checks at type nat.
  * Fω and λΠ (LF) are the higher-kind / dependent corners of the λ-cube
    (T181); their typing is the PTS line (cited here, PTS in T181).

  Lean 4 core only, concrete computations by rfl, no axioms.
-/

namespace Found

namespace PCF

inductive Ty where
  | nat : Ty
  | arr : Ty → Ty → Ty

inductive Tm where
  | var : Nat → Tm
  | lit : Nat → Tm
  | succ : Tm → Tm
  | pred : Tm → Tm
  | mul : Tm → Tm → Tm
  | ifz : Tm → Tm → Tm → Tm
  | lam : Ty → Tm → Tm
  | app : Tm → Tm → Tm
  | fix : Ty → Ty → Tm → Tm    -- fix f : τ → σ. λ x : τ. body   (x = var 0, f = var 1)

inductive Val where
  | num : Nat → Val
  | clo : List Val → Tm → Val
  | fixc : List Val → Tm → Val

def look : List Val → Nat → Option Val
  | [], _ => none
  | v :: _, 0 => some v
  | _ :: l, n + 1 => look l n

def predN : Nat → Nat
  | 0 => 0
  | n + 1 => n

def asNum : Option Val → Option Nat
  | none => none
  | some (.num n) => some n
  | some (.clo _ _) => none
  | some (.fixc _ _) => none

def mapNum (f : Nat → Nat) : Option Nat → Option Val
  | none => none
  | some n => some (.num (f n))

def mul2 : Option Nat → Option Nat → Option Val
  | none, _ => none
  | some _, none => none
  | some a, some b => some (.num (a * b))

def eval : Nat → List Val → Tm → Option Val
  | 0, _, _ => none
  | _ + 1, ρ, .var n => look ρ n
  | _ + 1, _, .lit n => some (.num n)
  | k + 1, ρ, .succ t => mapNum (· + 1) (asNum (eval k ρ t))
  | k + 1, ρ, .pred t => mapNum predN (asNum (eval k ρ t))
  | k + 1, ρ, .mul s t => mul2 (asNum (eval k ρ s)) (asNum (eval k ρ t))
  | k + 1, ρ, .ifz c a b => branch (asNum (eval k ρ c)) (eval k ρ a) (eval k ρ b)
  | _ + 1, ρ, .lam _ b => some (.clo ρ b)
  | k + 1, ρ, .app s t => apply (eval k ρ s) (eval k ρ t) (fun ρ' b => eval k ρ' b)
  | _ + 1, ρ, .fix _ _ b => some (.fixc ρ b)
where
  branch : Option Nat → Option Val → Option Val → Option Val
    | none, _, _ => none
    | some 0, a, _ => a
    | some (_ + 1), _, b => b
  apply : Option Val → Option Val → (List Val → Tm → Option Val) → Option Val
    | none, _, _ => none
    | some (.num _), _, _ => none
    | some (.clo _ _), none, _ => none
    | some (.clo ρ' b), some v, e => e (v :: ρ') b
    | some (.fixc _ _), none, _ => none
    | some (.fixc ρ' b), some v, e => e (v :: .fixc ρ' b :: ρ') b

/-- fact = fix f. λ n. ifz n 1 (n * f (pred n)) -/
def fact : Tm :=
  .fix .nat .nat (.ifz (.var 0) (.lit 1) (.mul (.var 0) (.app (.var 1) (.pred (.var 0)))))

theorem fact5 : asNum (eval 40 [] (.app fact (.lit 5))) = some 120 := rfl
theorem fact0 : asNum (eval 10 [] (.app fact (.lit 0))) = some 1 := rfl

/-! a type checker -/

def tyEq : Ty → Ty → Bool
  | .nat, .nat => true
  | .nat, .arr _ _ => false
  | .arr _ _, .nat => false
  | .arr a b, .arr c d => tyEq a c && tyEq b d

def lookT : List Ty → Nat → Option Ty
  | [], _ => none
  | v :: _, 0 => some v
  | _ :: l, n + 1 => lookT l n

def isNat : Option Ty → Bool
  | none => false
  | some .nat => true
  | some (.arr _ _) => false

def guard' (b : Bool) (t : Option Ty) : Option Ty := match b with
  | true => t
  | false => none

def appT : Option Ty → Option Ty → Option Ty
  | none, _ => none
  | some .nat, _ => none
  | some (.arr _ _), none => none
  | some (.arr τ σ), some τ' => guard' (tyEq τ τ') (some σ)

def sameT : Option Ty → Option Ty → Option Ty
  | none, _ => none
  | some _, none => none
  | some τ, some σ => guard' (tyEq τ σ) (some τ)

def lamT (τ : Ty) : Option Ty → Option Ty
  | none => none
  | some σ => some (.arr τ σ)

def check : List Ty → Tm → Option Ty
  | Γ, .var n => lookT Γ n
  | _, .lit _ => some .nat
  | Γ, .succ t => guard' (isNat (check Γ t)) (some .nat)
  | Γ, .pred t => guard' (isNat (check Γ t)) (some .nat)
  | Γ, .mul s t => guard' (isNat (check Γ s) && isNat (check Γ t)) (some .nat)
  | Γ, .ifz c a b => guard' (isNat (check Γ c)) (sameT (check Γ a) (check Γ b))
  | Γ, .lam τ b => lamT τ (check (τ :: Γ) b)
  | Γ, .app s t => appT (check Γ s) (check Γ t)
  | Γ, .fix τ σ b => lamT τ (sameT (check (τ :: .arr τ σ :: Γ) b) (some σ))

theorem fact_type : check [] fact = some (.arr .nat .nat) := rfl
theorem fact5_type : check [] (.app fact (.lit 5)) = some .nat := rfl

end PCF

end Found

#print axioms Found.PCF.fact5
#print axioms Found.PCF.fact0
#print axioms Found.PCF.fact_type
#print axioms Found.PCF.fact5_type

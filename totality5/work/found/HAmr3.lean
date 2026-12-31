/-
  T180/T187 line HA → T, part 3. found/HAmr3 — auxiliary T-terms
  (default elements, conditional, numerals, +, ·, equality test with a
  numeral, environment update, term evaluation), all closed combinator
  terms of Gödel's T with their standard values.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.HAmr2

namespace Found

namespace MR

/-- a default closed term of every type -/
def dflt : (a : Ty) → CT a
  | .nat => .zero
  | .arr _ b => .app .K (dflt b)
  | .prod a b => .app (.app .pair (dflt a)) (dflt b)

/-- application in open terms -/
abbrev ap {Γ : List Ty} {a b : Ty} (f : OT Γ (.arr a b)) (x : OT Γ a) : OT Γ b := .app f x
abbrev c {Γ : List Ty} {a : Ty} (t : CT a) : OT Γ a := .cst t
abbrev v0 {Γ : List Ty} {a : Ty} : OT (a :: Γ) a := .var .z
abbrev v1 {Γ : List Ty} {a b : Ty} : OT (b :: a :: Γ) a := .var (.s .z)
abbrev v2 {Γ : List Ty} {a b d : Ty} : OT (d :: b :: a :: Γ) a := .var (.s (.s .z))

/-- close a term in two variables -/
def mk2 {a b d : Ty} (M : OT [a, b] d) : CT (.arr b (.arr a d)) := lam1.close (abs (abs M))

theorem mk2_spec {a b d : Ty} (M : OT [a, b] d) (y : den b) (x : den a) :
    ev (mk2 M) y x = oev (Γ := [a, b]) (x, (y, ())) M := by
  show ev (lam1.close (abs (abs M))) y x = _
  rw [close_spec, abs_spec (abs M) () y, abs_spec M (y, ()) x]

/-- close a term in three variables -/
def mk3 {p q r d : Ty} (M : OT [r, q, p] d) : CT (.arr p (.arr q (.arr r d))) := lam1.close (abs (abs (abs M)))

theorem mk3_spec {p q r d : Ty} (M : OT [r, q, p] d) (x : den p) (y : den q) (z : den r) :
    ev (mk3 M) x y z = oev (Γ := [r, q, p]) (z, (y, (x, ()))) M := by
  show ev (lam1.close (abs (abs (abs M)))) x y z = _
  rw [close_spec, abs_spec (abs (abs M)) () x, abs_spec (abs M) (x, ()) y, abs_spec M (y, (x, ())) z]

/-- conditional on zero: cond n x y = x if n = 0, y otherwise -/
def condT (a : Ty) : CT (.arr .nat (.arr a (.arr a a))) :=
  mk3 (ap (ap (ap (c .R) v1) (ap (c .K) (ap (c .K) v0))) v2)

theorem cond_zero (a : Ty) (x y : den a) : ev (condT a) 0 x y = x := by
  unfold condT
  rw [mk3_spec]
  rfl

theorem cond_succ (a : Ty) (n : Nat) (x y : den a) : ev (condT a) (n + 1) x y = y := by
  unfold condT
  rw [mk3_spec]
  rfl

/-- numerals -/
def num : Nat → CT .nat
  | 0 => .zero
  | n + 1 => .app .succ (num n)

theorem num_spec : (n : Nat) → ev (num n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (num_spec n)

/-- addition: recursion on the second argument -/
def addT : CT (.arr .nat (.arr .nat .nat)) := mk2 (ap (ap (ap (c .R) v1) (ap (c .K) (c .succ))) v0)

theorem recN_add (m : Nat) : (n : Nat) → recN m (fun _ r => r + 1) n = m + n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (recN_add m n)

theorem addT_spec (m n : Nat) : ev addT m n = m + n := by
  unfold addT
  rw [mk2_spec]
  exact recN_add m n

/-- the step of multiplication, λ k r. r + m, in the context [n, m] -/
def mulStep : OT [.nat, .nat] (.arr .nat (.arr .nat .nat)) :=
  abs (abs (ap (ap (c addT) v0) (.var (.s (.s (.s .z))))))

def mulT : CT (.arr .nat (.arr .nat .nat)) := mk2 (ap (ap (ap (c .R) (c .zero)) mulStep) v0)

theorem mulStep_spec (n0 m k r : Nat) : oev (Γ := [.nat, .nat]) (n0, (m, ())) mulStep k r = r + m := by
  unfold mulStep
  rw [abs_spec, abs_spec]
  exact addT_spec r m

theorem mul_rec (n0 m : Nat) : (k : Nat) → recN 0 (oev (Γ := [.nat, .nat]) (n0, (m, ())) mulStep) k = m * k
  | 0 => rfl
  | k + 1 => by
    show oev (Γ := [.nat, .nat]) (n0, (m, ())) mulStep k (recN 0 (oev (Γ := [.nat, .nat]) (n0, (m, ())) mulStep) k) = m * (k + 1)
    rw [mulStep_spec, mul_rec n0 m k]
    rfl

theorem mulT_spec (m n : Nat) : ev mulT m n = m * n := by
  unfold mulT
  rw [mk2_spec]
  exact mul_rec n m n

def isZeroT : CT (.arr .nat .nat) := lam1 (ap (ap (ap (c (condT .nat)) v0) (c .zero)) (c (num 1)))
def predT : CT (.arr .nat .nat) := lam1 (ap (ap (ap (c .R) (c .zero)) (c .K)) v0)

theorem isZero_zero : ev isZeroT 0 = 0 := by unfold isZeroT; rw [lam1_spec]; exact cond_zero .nat 0 1
theorem isZero_succ (k : Nat) : ev isZeroT (k + 1) = 1 := by unfold isZeroT; rw [lam1_spec]; exact cond_succ .nat k 0 1
theorem pred_succ (k : Nat) : ev predT (k + 1) = k := by unfold predT; rw [lam1_spec]; rfl

/-- test for equality with a fixed numeral: 0 when equal, 1 otherwise -/
def eqConst : Nat → CT (.arr .nat .nat)
  | 0 => isZeroT
  | x + 1 => lam1 (ap (ap (ap (c (condT .nat)) (ap (c isZeroT) v0)) (c (num 1))) (ap (c (eqConst x)) (ap (c predT) v0)))

theorem eqConst_spec : (x k : Nat) → ev (eqConst x) k = cond (beq' k x) 0 1
  | 0, 0 => isZero_zero
  | 0, k + 1 => isZero_succ k
  | x + 1, 0 => by
    show ev (lam1 _) 0 = 1
    rw [lam1_spec]
    show ev (condT .nat) (ev isZeroT 0) (ev (num 1)) (ev (eqConst x) (ev predT 0)) = 1
    rw [isZero_zero, cond_zero, num_spec]
  | x + 1, k + 1 => by
    show ev (lam1 _) (k + 1) = cond (beq' k x) 0 1
    rw [lam1_spec]
    show ev (condT .nat) (ev isZeroT (k + 1)) (ev (num 1)) (ev (eqConst x) (ev predT (k + 1))) = _
    rw [isZero_succ, cond_succ, pred_succ, eqConst_spec x k]

/-- environment update as a T-term -/
def updT (x : Nat) : CT (.arr (.arr .nat .nat) (.arr .nat (.arr .nat .nat))) :=
  mk3 (ap (ap (ap (c (condT .nat)) (ap (c (eqConst x)) v0)) v1) (ap v2 v0))

theorem updT_spec (x : Nat) (e : Nat → Nat) (n k : Nat) : ev (updT x) e n k = upd e x n k := by
  unfold updT
  rw [mk3_spec]
  show ev (condT .nat) (ev (eqConst x) k) n (e k) = cond (beq' k x) n (e k)
  rw [eqConst_spec]
  cases beq' k x with
  | true => exact cond_zero .nat n (e k)
  | false => exact cond_succ .nat 0 n (e k)

/-- evaluation of arithmetic terms as T-terms -/
def tT : AT → CT (.arr (.arr .nat .nat) .nat)
  | .var y => lam1 (ap v0 (c (num y)))
  | .zero => .app .K .zero
  | .succ t => lam1 (ap (c .succ) (ap (c (tT t)) v0))
  | .add s u => lam1 (ap (ap (c addT) (ap (c (tT s)) v0)) (ap (c (tT u)) v0))
  | .mul s u => lam1 (ap (ap (c mulT) (ap (c (tT s)) v0)) (ap (c (tT u)) v0))

theorem tT_spec (ρ : Nat → Nat) : (t : AT) → ev (tT t) ρ = aev ρ t
  | .var y => by unfold tT; rw [lam1_spec]; show ρ (ev (num y)) = ρ y; rw [num_spec]
  | .zero => rfl
  | .succ t => by unfold tT; rw [lam1_spec]; show ev (tT t) ρ + 1 = aev ρ t + 1; rw [tT_spec ρ t]
  | .add s u => by
    unfold tT; rw [lam1_spec]
    show ev addT (ev (tT s) ρ) (ev (tT u) ρ) = aev ρ s + aev ρ u
    rw [addT_spec, tT_spec ρ s, tT_spec ρ u]
  | .mul s u => by
    unfold tT; rw [lam1_spec]
    show ev mulT (ev (tT s) ρ) (ev (tT u) ρ) = aev ρ s * aev ρ u
    rw [mulT_spec, tT_spec ρ s, tT_spec ρ u]

end MR

end Found

#print axioms Found.MR.mk2_spec
#print axioms Found.MR.cond_zero
#print axioms Found.MR.cond_succ
#print axioms Found.MR.num_spec
#print axioms Found.MR.addT_spec
#print axioms Found.MR.mulT_spec
#print axioms Found.MR.eqConst_spec
#print axioms Found.MR.updT_spec
#print axioms Found.MR.tT_spec
#print axioms Found.MR.mk3_spec
#print axioms Found.MR.recN_add
#print axioms Found.MR.mulStep_spec
#print axioms Found.MR.mul_rec
#print axioms Found.MR.isZero_zero
#print axioms Found.MR.isZero_succ
#print axioms Found.MR.pred_succ

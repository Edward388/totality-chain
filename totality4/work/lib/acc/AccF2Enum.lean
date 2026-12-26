/-
  lib/acc/AccF2Enum.lean — T46 shared library, P vs NP cell 5' (round 1377, ladder Z2a for zs4_z2). The cube {0,1}^N as
  an explicit list allB N of Boolean functions (built coordinate by coordinate with upd), the inner product dot N x v
  (XOR over coordinates below N of x i && v i), and the balance law over the list: the number of x in allB N with
  dot N x v = b is 2^(N-1) for each b when v has a 1 below N (ecnt_half), and all 2^N have dot 0 when v vanishes below N
  (ecnt_zero). Counting is fsum over lists. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2Bal
namespace LibAccF2Enum
set_option autoImplicit false

/-- sum of f over a list. -/
def fsum {A : Type} : List A → (A → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + fsum l f

theorem fsum_app {A : Type} (f : A → Nat) : ∀ l m : List A, fsum (l ++ m) f = fsum l f + fsum m f
  | [], m => (Nat.zero_add _).symm
  | a :: l, m => by
    show f a + fsum (l ++ m) f = f a + fsum l f + fsum m f
    rw [fsum_app f l m, Nat.add_assoc]

theorem fsum_map {A C : Type} (g : A → C) (f : C → Nat) : ∀ l : List A, fsum (l.map g) f = fsum l (fun a => f (g a))
  | [] => rfl
  | a :: l => congrArg (f (g a) + ·) (fsum_map g f l)

theorem fsum_congr {A : Type} (f h : A → Nat) : ∀ l : List A, (∀ a, f a = h a) → fsum l f = fsum l h
  | [], _ => rfl
  | a :: l, e => by show f a + fsum l f = h a + fsum l h; rw [e a, fsum_congr f h l e]

theorem fsum_add {A : Type} (f h : A → Nat) : ∀ l : List A, fsum l (fun a => f a + h a) = fsum l f + fsum l h
  | [] => rfl
  | a :: l => by
    show f a + h a + fsum l (fun a => f a + h a) = f a + fsum l f + (h a + fsum l h)
    rw [fsum_add f h l]
    generalize fsum l f = p; generalize fsum l h = q; generalize f a = r; generalize h a = s; lib_nat

/-- set coordinate n of f to b. -/
def upd (n : Nat) (b : Bool) (f : Nat → Bool) : Nat → Bool := fun i => cond (Nat.beq i n) b (f i)

/-- the cube {0,1}^N (coordinates at and above N are false). -/
def allB : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | N + 1 => (allB N).map (upd N false) ++ (allB N).map (upd N true)

theorem len_allB : ∀ N, fsum (allB N) (fun _ => 1) = 2 ^ N
  | 0 => rfl
  | N + 1 => by
    show fsum ((allB N).map (upd N false) ++ (allB N).map (upd N true)) (fun _ => 1) = 2 ^ (N + 1)
    rw [fsum_app, fsum_map, fsum_map, len_allB N, Nat.pow_succ]; lib_nat

/-- inner product over the first N coordinates. -/
def dot : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, _ => false
  | N + 1, x, v => xor (dot N x v) (x N && v N)

theorem dot_agree (v : Nat → Bool) : ∀ N (x y : Nat → Bool), (∀ i, i < N → x i = y i) → dot N x v = dot N y v
  | 0, _, _, _ => rfl
  | N + 1, x, y, h => by
    show xor (dot N x v) (x N && v N) = xor (dot N y v) (y N && v N)
    rw [dot_agree v N x y (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

theorem upd_lt (n : Nat) (b : Bool) (f : Nat → Bool) (i : Nat) (h : i < n) : upd n b f i = f i := by
  show cond (Nat.beq i n) b (f i) = f i
  have : Nat.beq i n = false := by
    cases e : Nat.beq i n with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true e) (Nat.ne_of_lt h)
  rw [this]; rfl

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem upd_self (n : Nat) (b : Bool) (f : Nat → Bool) : upd n b f n = b := by
  show cond (Nat.beq n n) b (f n) = b
  have : Nat.beq n n = true := beq_self n
  rw [this]; rfl

theorem dot_upd (v : Nat → Bool) (N : Nat) (b : Bool) (x : Nat → Bool) :
    dot (N + 1) (upd N b x) v = xor (dot N x v) (b && v N) := by
  show xor (dot N (upd N b x) v) (upd N b x N && v N) = xor (dot N x v) (b && v N)
  rw [dot_agree v N (upd N b x) x (fun i hi => upd_lt N b x i hi), upd_self]

/-- number of x in the cube with dot = b. -/
def ecnt (N : Nat) (v : Nat → Bool) (b : Bool) : Nat := fsum (allB N) (fun x => cond (Bool.beq (dot N x v) b) 1 0)

theorem ecnt_succ (N : Nat) (v : Nat → Bool) (b : Bool) :
    ecnt (N + 1) v b = ecnt N v b + ecnt N v (xor b (v N)) := by
  show fsum ((allB N).map (upd N false) ++ (allB N).map (upd N true)) (fun x => cond (Bool.beq (dot (N + 1) x v) b) 1 0) = _
  rw [fsum_app, fsum_map, fsum_map]
  have e1 : ∀ x : Nat → Bool, cond (Bool.beq (dot (N + 1) (upd N false x) v) b) 1 0 = cond (Bool.beq (dot N x v) b) 1 0 := by
    intro x; rw [dot_upd]; cases dot N x v <;> rfl
  have e2 : ∀ x : Nat → Bool, cond (Bool.beq (dot (N + 1) (upd N true x) v) b) 1 0 =
      cond (Bool.beq (dot N x v) (xor b (v N))) 1 0 := by
    intro x; rw [dot_upd]; cases dot N x v <;> cases b <;> cases v N <;> rfl
  rw [fsum_congr _ _ _ e1, fsum_congr _ _ _ e2]; rfl

/-- the list count equals the recursive count of AccF2Bal. -/
theorem ecnt_eq (v : Nat → Bool) : ∀ N b, ecnt N v b = LibAccF2Bal.cnt N v b
  | 0, b => by cases b <;> rfl
  | N + 1, b => by rw [ecnt_succ, ecnt_eq v N b, ecnt_eq v N (xor b (v N))]; rfl

theorem ecnt_half (v : Nat → Bool) (N : Nat) (h : Exists fun i => i < N ∧ v i = true) (b : Bool) :
    2 * ecnt N v b = 2 ^ N := by rw [ecnt_eq]; exact LibAccF2Bal.cnt_half v N h b

theorem ecnt_zero (v : Nat → Bool) (N : Nat) (h : ∀ i, i < N → v i = false) : ecnt N v false = 2 ^ N := by
  rw [ecnt_eq]; exact (LibAccF2Bal.zero_all v N h).1

end LibAccF2Enum

#print axioms LibAccF2Enum.ecnt_half
#print axioms LibAccF2Enum.ecnt_zero
#print axioms LibAccF2Enum.ecnt_eq
#print axioms LibAccF2Enum.ecnt_succ
#print axioms LibAccF2Enum.dot_upd
#print axioms LibAccF2Enum.len_allB
#print axioms LibAccF2Enum.fsum_add
#print axioms LibAccF2Enum.fsum_app
#print axioms LibAccF2Enum.fsum_map
#print axioms LibAccF2Enum.fsum_congr
#print axioms LibAccF2Enum.dot_agree
#print axioms LibAccF2Enum.upd_lt
#print axioms LibAccF2Enum.upd_self
#print axioms LibAccF2Enum.beq_self

/-
  T330 piece 2493. found/Pnp2493 -- W37 tool (cc), step 2: depth-2 MOD_2 o MOD_3 formulas for AND need exponential size.
  Walls avoided: W48 (MOD_2 over MOD_3 is exactly the layer where IP is cheap; the target here is AND), W43 (the top
  MOD_2 gate has unbounded fan-in over non-literal inputs), W49 (the measure is the F_4 character count, not a degree).
  A MOD_3 gate (a, b) with a in Z_3^n reads x |-> [a.x + b != 0 mod 3]. Over F_4 its value is w^L + w^(2L) with
  L = a.x + b (emb_nz), and w^L = w^b prod_i w^(a_i x_i) (pw_lin), so a MOD_2 gate over s MOD_3 gates is a sum of 2s
  terms of Pnp2492 (sum_terms). By Pnp2492.and_sparse a MOD_2 o MOD_3 formula with s bottom gates (each reading the n
  inputs with any coefficients and any constant) that computes AND_n has 3^n <= 2^n * 2s (mod23_and).
    * addS, dS, lin, nzB, Gate, emb, xorG, andB, terms;
    * pw_add, pw_cond, assoc3, pw_lin, dS_add, dS_lin, emb_nz, emb_xor, emb_and, len_map, AllG, all_terms, len_terms,
      sum_app, sum_terms, mod23_and.
  CIC dependence: none.
-/
import found.Pnp2492
import lib.Semi
namespace Found.Pnp2493
set_option autoImplicit false
open Found.Pnp2492 (F4 add mul S3 pw eqS u prodU Tm val sumT andF AllLen and_sparse)

def addS : S3 -> S3 -> S3
  | .s0, t => t
  | .s1, .s0 => .s1
  | .s1, .s1 => .s2
  | .s1, .s2 => .s0
  | .s2, .s0 => .s2
  | .s2, .s1 => .s0
  | .s2, .s2 => .s1

/-- Multiplication by 2 in Z_3. -/
def dS : S3 -> S3
  | .s0 => .s0
  | .s1 => .s2
  | .s2 => .s1

/-- The linear form a.x + b. -/
def lin : List S3 -> S3 -> List Bool -> S3
  | [], b, [] => b
  | [], b, _ :: _ => b
  | _ :: _, b, [] => b
  | j :: a, b, c :: x => addS (cond c j .s0) (lin a b x)

def nzB (s : S3) : Bool := !(eqS s .s0)

abbrev Gate := Prod (List S3) S3

def xorG : List Gate -> List Bool -> Bool
  | [], _ => false
  | g :: G, x => xor (nzB (lin g.1 g.2 x)) (xorG G x)

def andB : List Bool -> Bool
  | [] => true
  | c :: x => c && andB x

def emb (c : Bool) : F4 := cond c .o .z

def terms : List Gate -> List Tm
  | [] => []
  | g :: G => (pw g.2, g.1) :: (pw (dS g.2), g.1.map dS) :: terms G

theorem pw_add (s t : S3) : pw (addS s t) = mul (pw s) (pw t) := by
  cases s <;> cases t <;> rfl

theorem pw_cond (j : S3) (c : Bool) : pw (cond c j .s0) = u j c := by
  cases c <;> rfl

theorem assoc3 (p q r : F4) : mul p (mul q r) = mul q (mul p r) := by
  cases p <;> cases q <;> cases r <;> rfl

theorem pw_lin : forall (a : List S3) (b : S3) (x : List Bool), pw (lin a b x) = mul (pw b) (prodU a x)
  | [], b, [] => by cases b <;> rfl
  | [], b, _ :: _ => by cases b <;> rfl
  | _ :: _, b, [] => by cases b <;> rfl
  | j :: a, b, c :: x => by
    show pw (addS (cond c j .s0) (lin a b x)) = mul (pw b) (mul (u j c) (prodU a x))
    rw [pw_add, pw_cond, pw_lin a b x, assoc3]

theorem dS_add (s t : S3) : dS (addS s t) = addS (dS s) (dS t) := by
  cases s <;> cases t <;> rfl

theorem dS_lin : forall (a : List S3) (b : S3) (x : List Bool), dS (lin a b x) = lin (a.map dS) (dS b) x
  | [], _, [] => rfl
  | [], _, _ :: _ => rfl
  | _ :: _, _, [] => rfl
  | j :: a, b, c :: x => by
    show dS (addS (cond c j .s0) (lin a b x)) = addS (cond c (dS j) .s0) (lin (a.map dS) (dS b) x)
    rw [dS_add, dS_lin a b x]
    cases c <;> rfl

theorem emb_nz (s : S3) : emb (nzB s) = add (pw s) (pw (dS s)) := by
  cases s <;> rfl

theorem emb_xor (p q : Bool) : emb (xor p q) = add (emb p) (emb q) := by
  cases p <;> cases q <;> rfl

theorem emb_and : forall x : List Bool, emb (andB x) = andF x
  | [] => rfl
  | c :: x => by
    show emb (c && andB x) = cond c (andF x) .z
    rw [← emb_and x]; cases c <;> rfl

theorem len_map : forall a : List S3, (a.map dS).length = a.length
  | [] => rfl
  | _ :: a => congrArg Nat.succ (len_map a)

def AllG (n : Nat) : List Gate -> Prop
  | [] => True
  | g :: G => g.1.length = n /\ AllG n G

theorem all_terms (n : Nat) : forall G : List Gate, AllG n G -> AllLen n (terms G)
  | [], _ => True.intro
  | g :: G, h => ⟨h.1, (len_map g.1).trans h.1, all_terms n G h.2⟩

theorem len_terms : forall G : List Gate, (terms G).length = 2 * G.length
  | [] => rfl
  | _ :: G => by
    show (terms G).length + 1 + 1 = 2 * (G.length + 1)
    rw [len_terms G]; generalize G.length = p; lib_nat

theorem sum_terms (x : List Bool) : forall G : List Gate, emb (xorG G x) = sumT (terms G) x
  | [] => rfl
  | g :: G => by
    show emb (xor (nzB (lin g.1 g.2 x)) (xorG G x)) =
      add (mul (pw g.2) (prodU g.1 x)) (add (mul (pw (dS g.2)) (prodU (g.1.map dS) x)) (sumT (terms G) x))
    rw [emb_xor, emb_nz, sum_terms x G, ← pw_lin, ← pw_lin, ← dS_lin]
    generalize pw (lin g.1 g.2 x) = A; generalize pw (dS (lin g.1 g.2 x)) = B; generalize sumT (terms G) x = C
    cases A <;> cases B <;> cases C <;> rfl

/-- **A MOD_2 o MOD_3 formula with s bottom gates computing AND_n has 3^n <= 2^n * 2s.** -/
theorem mod23_and (n : Nat) (G : List Gate) (hG : AllG n G)
    (h : forall x : List Bool, x.length = n -> xorG G x = andB x) : 3 ^ n <= 2 ^ n * (2 * G.length) := by
  rw [← len_terms G]
  apply and_sparse n (terms G) (all_terms n G hG)
  intro x hx
  rw [← sum_terms x G, h x hx, emb_and]

end Found.Pnp2493

#print axioms Found.Pnp2493.pw_add
#print axioms Found.Pnp2493.pw_cond
#print axioms Found.Pnp2493.assoc3
#print axioms Found.Pnp2493.pw_lin
#print axioms Found.Pnp2493.dS_add
#print axioms Found.Pnp2493.dS_lin
#print axioms Found.Pnp2493.emb_nz
#print axioms Found.Pnp2493.emb_xor
#print axioms Found.Pnp2493.emb_and
#print axioms Found.Pnp2493.len_map
#print axioms Found.Pnp2493.all_terms
#print axioms Found.Pnp2493.len_terms
#print axioms Found.Pnp2493.sum_terms
#print axioms Found.Pnp2493.mod23_and

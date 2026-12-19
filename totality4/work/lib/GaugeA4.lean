/-
  lib/GaugeA4.lean — T46 shared library: the alternating group A_4 with its character table over Z[w], w² + w + 1 = 0, an
  example with non-real characters for lib/GaugeAnyR.
    Zw           the ring Z[w] as a commutative semiring;  inj_w  the natural numbers embed
    A4           pairs (v, k), v in the Klein four-group, k modulo 3 acting by a cyclic permutation
    a4_C, a4_A, a4_Q, a4_reg    all relations of the character table, checked
    a4_classes   the four classes are orbits, and there are four characters
    a4_real      two characters and two classes are real
    a4_genus     12 #{Π_(i ≤ g) [a_i, b_i] = 1} = 3 · 144^g + 9 · 16^g, for every g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeAnyR

namespace LibGaugeA4
open LibSum LibSemi LibGS LibLegSum LibRepOps LibGroupConv LibBurnside LibGaugeGenus LibGaugeCross LibGaugeInt LibGaugeClass LibGaugeAnyR

theorem pe {a b c d : Int} (h : a = c) (k : b = d) : (a, b) = (c, d) := by rw [h, k]

/-- Z[w], the pair (a, b) is a + b w. -/
def Zw : CSemi (Int × Int) where
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  mul := fun x y => (x.1 * y.1 + -(x.2 * y.2), x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2))
  zero := (0, 0)
  one := (1, 0)
  add_assoc := fun _ _ _ => pe (by dsimp only; lib_int) (by dsimp only; lib_int)
  add_comm := fun _ _ => pe (by lib_int) (by lib_int)
  zero_add := fun a => pe (show 0 + a.1 = a.1 by lib_int) (show 0 + a.2 = a.2 by lib_int)
  mul_assoc := fun _ _ _ => pe (by dsimp only; lib_int) (by dsimp only; lib_int)
  mul_comm := fun _ _ => pe (by lib_int) (by lib_int)
  one_mul := fun a => pe (show 1 * a.1 + -(0 * a.2) = a.1 by lib_int) (show 1 * a.2 + 0 * a.1 + -(0 * a.2) = a.2 by lib_int)
  distrib := fun _ _ _ => pe (by dsimp only; lib_int) (by dsimp only; lib_int)
  zero_mul := fun a => pe (show 0 * a.1 + -(0 * a.2) = 0 by lib_int) (show 0 * a.2 + 0 * a.1 + -(0 * a.2) = 0 by lib_int)

theorem cst_w : ∀ n : Nat, cst Zw n = (Int.ofNat n, 0)
  | 0 => rfl
  | n + 1 => by show Zw.add (cst Zw n) (1, 0) = _; rw [cst_w n]; rfl

theorem inj_w (a b : Nat) (h : cst Zw a = cst Zw b) : a = b :=
  Int.ofNat.inj (congrArg Prod.fst ((cst_w a).symm.trans (h.trans (cst_w b))))

abbrev E4 := (Bool × Bool) × Z3

/-- The cyclic action on the four-group. -/
def ro : Z3 → Bool × Bool → Bool × Bool
  | .z, v => v
  | .o, v => (v.2, xor v.1 v.2)
  | .t, v => (xor v.1 v.2, v.1)

def mu (x y : E4) : E4 := ((xor x.1.1 (ro x.2 y.1).1, xor x.1.2 (ro x.2 y.1).2), x.2.add y.2)
def iv (x : E4) : E4 := (ro x.2.neg x.1, x.2.neg)
def un : E4 := ((false, false), .z)

/-- The conjugacy classes: 1, the three involutions, and two classes of four elements of order three. -/
def oA4 : List (List E4) :=
  [[un], [((false, true), .z), ((true, false), .z), ((true, true), .z)],
   [((false, false), .o), ((false, true), .o), ((true, false), .o), ((true, true), .o)],
   [((false, false), .t), ((false, true), .t), ((true, false), .t), ((true, true), .t)]]

def eA4 : List E4 := join oA4

theorem memA (g : E4) : g ∈ eA4 := by
  obtain ⟨⟨a, b⟩, c⟩ := g
  cases a <;> cases b <;> cases c <;> repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

/-- A statement about all elements from a finite check. -/
theorem all1 (p : E4 → Bool) (h : allL p eA4 = true) (x : E4) : p x = true := allL_spec p eA4 h x (memA x)

theorem all2 (p : E4 → E4 → Bool) (h : allL (fun x => allL (p x) eA4) eA4 = true) (x y : E4) : p x y = true :=
  all1 (p x) (all1 (fun x => allL (p x) eA4) h x) y

theorem mu_assoc (x y z : E4) : mu (mu x y) z = mu x (mu y z) := by
  have h : allL (fun x => allL (fun y => allL (fun z => decide (mu (mu x y) z = mu x (mu y z))) eA4) eA4) eA4 = true := by decide
  exact of_decide_eq_true (all2 (fun y z => decide (mu (mu x y) z = mu x (mu y z))) (all1 _ h x) y z)

/-- The alternating group A_4. -/
def A4 : Grp E4 where
  mul := mu
  inv := iv
  one := un
  assoc := mu_assoc
  one_mul := fun ⟨⟨a, b⟩, c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  mul_one := fun ⟨⟨a, b⟩, c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  inv_mul := fun ⟨⟨a, b⟩, c⟩ => by cases a <;> cases b <;> cases c <;> rfl
  mul_inv := fun ⟨⟨a, b⟩, c⟩ => by cases a <;> cases b <;> cases c <;> rfl

/-- Powers of w. -/
def om : Z3 → Int × Int | .z => (1, 0) | .o => (0, 1) | .t => (-1, -1)

/-- Character table: 1, w^k, w^(2k), and the character of degree three. -/
def cA4 : Option Z3 → E4 → Int × Int
  | some .z, _ => (1, 0)
  | some .o, x => om x.2
  | some .t, x => om x.2.neg
  | none, x => match x.2 with | .z => cond (x.1.1 || x.1.2) (-1, 0) (3, 0) | .o => (0, 0) | .t => (0, 0)

def lA4 : List (Option Z3) := [some .z, some .o, some .t, none]
def dA4 : Option Z3 → Int × Int | some _ => (1, 0) | none => (3, 0)
def mA4 : Option Z3 → Int × Int | some _ => (12, 0) | none => (4, 0)
def kA4 : Option Z3 → Int × Int | some .z => (12, 0) | some .o => (0, 0) | some .t => (0, 0) | none => (4, 0)

theorem a4_C (s : Option Z3) (x : E4) : conv Zw A4 eA4 (cA4 s) (cA4 s) x = Zw.mul (mA4 s) (cA4 s x) :=
  of_decide_eq_true (all1 (fun x => decide (conv Zw A4 eA4 (cA4 s) (cA4 s) x = Zw.mul (mA4 s) (cA4 s x)))
    (by match s with | none => decide | some .z => decide | some .o => decide | some .t => decide) x)

theorem a4_A (s : Option Z3) (a y : E4) :
    sum Zw (fun b => cA4 s (A4.mul (A4.mul (A4.mul b a) (A4.inv b)) y)) eA4 = Zw.mul (mA4 s) (Zw.mul (cA4 s a) (cA4 s y)) :=
  of_decide_eq_true (all2 (fun a y => decide (sum Zw (fun b => cA4 s (A4.mul (A4.mul (A4.mul b a) (A4.inv b)) y)) eA4
      = Zw.mul (mA4 s) (Zw.mul (cA4 s a) (cA4 s y))))
    (by match s with | none => decide | some .z => decide | some .o => decide | some .t => decide) a y)

theorem a4_Q (s : Option Z3) (y : E4) : sum Zw (fun a => cA4 s (A4.mul (A4.mul a a) y)) eA4 = Zw.mul (kA4 s) (cA4 s y) :=
  of_decide_eq_true (all1 (fun y => decide (sum Zw (fun a => cA4 s (A4.mul (A4.mul a a) y)) eA4 = Zw.mul (kA4 s) (cA4 s y)))
    (by match s with | none => decide | some .z => decide | some .o => decide | some .t => decide) y)

theorem a4_reg (x : E4) : sum Zw (fun s => Zw.mul (dA4 s) (cA4 s x)) lA4
    = Zw.mul (sum Zw (fun _ => Zw.one) eA4) (indK Zw (decide (x = A4.one))) :=
  of_decide_eq_true (all1 (fun x => decide (sum Zw (fun s => Zw.mul (dA4 s) (cA4 s x)) lA4
    = Zw.mul (sum Zw (fun _ => Zw.one) eA4) (indK Zw (decide (x = A4.one))))) (by decide) x)

theorem a4_one (s : Option Z3) : cA4 s A4.one = dA4 s := by
  match s with | none => rfl | some .z => rfl | some .o => rfl | some .t => rfl

theorem hotA (z : E4) : OneHot (join oA4) z := by
  obtain ⟨⟨a, b⟩, c⟩ := z; cases a <;> cases b <;> cases c <;> rfl

theorem hotZ (z : E4) : OneHotK Zs (join oA4) z := by
  obtain ⟨⟨a, b⟩, c⟩ := z; cases a <;> cases b <;> cases c <;> rfl

theorem orbA (O : List E4) (hO : O ∈ oA4) : IsOrbit A4 (cjA A4) O := by
  cases hO with
  | head => exact orb_of_chk A4 eA4 memA _ (fun h => nomatch h) (by decide) (by decide)
  | tail _ hO => cases hO with
    | head => exact orb_of_chk A4 eA4 memA _ (fun h => nomatch h) (by decide) (by decide)
    | tail _ hO => cases hO with
      | head => exact orb_of_chk A4 eA4 memA _ (fun h => nomatch h) (by decide) (by decide)
      | tail _ hO => cases hO with
        | head => exact orb_of_chk A4 eA4 memA _ (fun h => nomatch h) (by decide) (by decide)
        | tail _ hO => exact nomatch hO

/-- **Four characters, four classes.** -/
theorem a4_classes : lA4.length = oA4.length :=
  num_charK Zw A4 inj_w oA4 hotA orbA lA4 cA4 dA4 mA4 a4_reg a4_one a4_C a4_A
    (fun s => by match s with | none => decide | some .z => decide | some .o => decide | some .t => decide)

/-- Marks of the real classes and of the real characters. -/
def rA4 : List E4 → Bool
  | [] => false
  | x :: _ => decide (x.2 = .z)

def bA4 : Option Z3 → Bool
  | some .z => true | some .o => false | some .t => false | none => true

theorem rA4_true (O : List E4) (hO : O ∈ oA4) (h : rA4 O = true) (x : E4) (hx : x ∈ O) : ∃ g, A4.inv x = (cjA A4).act g x := by
  have c : allL (fun O => cond (rA4 O) (allL (fun x => exL (fun g => decide (A4.inv x = (cjA A4).act g x)) eA4) O) true) oA4 = true := by decide
  have c1 : cond (rA4 O) (allL (fun x => exL (fun g => decide (A4.inv x = (cjA A4).act g x)) eA4) O) true = true := allL_spec _ oA4 c O hO
  rw [h] at c1
  exact (exL_spec _ eA4 (allL_spec _ O c1 x hx)).elim (fun g hg => ⟨g, of_decide_eq_true hg⟩)

theorem rA4_false (O : List E4) (hO : O ∈ oA4) (h : rA4 O = false) (x : E4) (hx : x ∈ O) (g : E4) : (cjA A4).act g x ≠ A4.inv x := by
  have c : allL (fun O => cond (rA4 O) true (allL (fun x => allL (fun g => cond (decide ((cjA A4).act g x = A4.inv x)) false true) eA4) O)) oA4 = true := by decide
  have c1 : cond (rA4 O) true (allL (fun x => allL (fun g => cond (decide ((cjA A4).act g x = A4.inv x)) false true) eA4) O) = true :=
    allL_spec _ oA4 c O hO
  rw [h] at c1
  have c2 : cond (decide ((cjA A4).act g x = A4.inv x)) false true = true := all1 _ (allL_spec _ O c1 x hx) g
  intro e
  rw [decide_eq_true e] at c2
  exact Bool.noConfusion c2

/-- **The number of real characters is the number of real classes: both are two.** -/
theorem a4_real : LibGS.S (fun s => ind (bA4 s)) lA4 = LibGS.S (fun O => ind (rA4 O)) oA4 ∧ LibGS.S (fun O => ind (rA4 O)) oA4 = 2 :=
  ⟨num_realK Zw A4 inj_w oA4 hotA orbA lA4 cA4 dA4 kA4 a4_reg a4_one hotZ rA4 rA4_true rA4_false a4_Q bA4
    (fun s => by rw [cst_w]; match s with | none => decide | some .z => decide | some .o => decide | some .t => decide), rfl⟩

theorem ipw_cst {R : Type} (K : CSemi R) (n : Nat) : ∀ k, ipw K (cst K n) k = cst K (n ^ k)
  | 0 => (cst_one K).symm
  | k + 1 => by show K.mul (ipw K (cst K n) k) (cst K n) = cst K (n ^ k * n); rw [ipw_cst K n k, cst_m]

/-- **A_4, every genus, in the natural numbers.** -/
theorem a4_genus (g : Nat) : 12 * LibGaugeGenus.S natS A4 eA4 (dlt natS A4) g A4.one = 3 * 144 ^ g + 9 * 16 ^ g := by
  have e := count_int Zw A4 eA4 lA4 cA4 dA4 mA4 a4_C a4_A a4_reg g []
  have t : ∀ s : Option Z3, Zw.mul (Zw.mul (dA4 s) (cA4 s A4.one)) (Zw.mul (ipw Zw (Zw.mul (mA4 s) (mA4 s)) g) Zw.one)
      = cst Zw (match s with | some _ => 144 ^ g | none => 9 * 16 ^ g) := fun s => by
    rw [a4_one, Zw.mul_comm _ Zw.one, Zw.one_mul]
    match s with
    | some _ =>
      show Zw.mul (Zw.mul Zw.one Zw.one) (ipw Zw (Int.ofNat 144, 0) g) = _
      rw [← cst_w, ipw_cst, Zw.one_mul, Zw.one_mul]
    | none =>
      show Zw.mul (Int.ofNat 9, 0) (ipw Zw (Int.ofNat 16, 0) g) = _
      rw [← cst_w, ← cst_w, ipw_cst, ← cst_m]
  have e1 : Zw.mul (Int.ofNat 12, 0) (LibGaugeGenus.S Zw A4 eA4 (dlt Zw A4) g A4.one) = _ := e.trans ((sum_ext Zw _ _ t lA4).trans (sum_cst Zw _ lA4))
  have e2 := e1
  rw [← cst_w, S_cst Zw A4 _ _ _ (dlt_cst Zw A4), ← cst_m] at e2
  refine (inj_w _ _ e2).trans ?_
  show 144 ^ g + (144 ^ g + (144 ^ g + (9 * 16 ^ g + 0))) = _
  generalize 144 ^ g = a; generalize 16 ^ g = b; lib_nat

end LibGaugeA4

#print axioms LibGaugeA4.pe
#print axioms LibGaugeA4.cst_w
#print axioms LibGaugeA4.inj_w
#print axioms LibGaugeA4.memA
#print axioms LibGaugeA4.all1
#print axioms LibGaugeA4.all2
#print axioms LibGaugeA4.mu_assoc
#print axioms LibGaugeA4.a4_C
#print axioms LibGaugeA4.a4_A
#print axioms LibGaugeA4.a4_Q
#print axioms LibGaugeA4.a4_reg
#print axioms LibGaugeA4.a4_one
#print axioms LibGaugeA4.hotA
#print axioms LibGaugeA4.hotZ
#print axioms LibGaugeA4.orbA
#print axioms LibGaugeA4.a4_classes
#print axioms LibGaugeA4.rA4_true
#print axioms LibGaugeA4.rA4_false
#print axioms LibGaugeA4.a4_real
#print axioms LibGaugeA4.ipw_cst
#print axioms LibGaugeA4.a4_genus

/-
  lib/GaugeAnyR.lean — T46 shared library: the solution counts of finite gauge theory in an arbitrary commutative
  semiring are images of natural numbers, and the numbers of characters and of real characters for characters with values
  in any commutative semiring of characteristic zero (lib/GaugeClass, lib/GaugeReal).
    S_cst, Cr_cst, Pu_cst    Σ of the delta function in K = image of the count in Nat
    comm_nat     #{(a, b) : [a, b] = 1} = (number of classes) |G| in Nat
    klein_nat    #{(a, b) : a² b² = 1} = (number of real classes) |G| in Nat
    num_charK    number of characters = number of conjugacy classes
    fs_sumK      Σ_s T_s² = |G|² (number of real classes),  T_s = Σ_a χ_s(a a)
    num_realK    if T_s² is |G|² or 0 according to a mark b_s, the number of marked characters = number of real classes
  Characteristic zero means that the images of the natural numbers are distinct.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeReal

namespace LibGaugeAnyR
open LibSum LibSemi LibGS LibLegSum LibRepOps LibGroupConv LibBurnside LibGaugeGenus LibGaugeCross LibGaugePunct LibGaugeInt LibGaugeClass LibGaugeReal

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G)

theorem cst_a (a : Nat) : ∀ b, cst K (a + b) = K.add (cst K a) (cst K b)
  | 0 => by show cst K a = K.add (cst K a) K.zero; rw [K.add_comm, K.zero_add]
  | b + 1 => by show K.add (cst K (a + b)) K.one = K.add (cst K a) (K.add (cst K b) K.one); rw [cst_a a b, K.add_assoc]

theorem cst_one : cst K 1 = K.one := K.zero_add _

theorem cst_m (a : Nat) : ∀ b, cst K (a * b) = K.mul (cst K a) (cst K b)
  | 0 => by show K.zero = K.mul (cst K a) K.zero; rw [K.mul_comm, K.zero_mul]
  | b + 1 => by
    show cst K (a * b + a) = K.mul (cst K a) (K.add (cst K b) K.one)
    rw [cst_a, cst_m a b, K.distrib, K.mul_comm (cst K a) K.one, K.one_mul]

theorem sum_cst {A : Type} (f : A → Nat) : ∀ l : List A, sum K (fun a => cst K (f a)) l = cst K (LibGS.S f l)
  | [] => rfl
  | a :: l => by show K.add (cst K (f a)) (sum K (fun a => cst K (f a)) l) = cst K (f a + LibGS.S f l); rw [sum_cst f l, cst_a]

theorem len_cst {A : Type} (l : List A) : sum K (fun _ => K.one) l = cst K l.length := by
  rw [sum_ext K _ (fun _ => cst K 1) (fun _ => (cst_one K).symm) l, sum_cst K (fun _ => 1) l, S_const]
  exact congrArg (cst K) (show l.length * 1 = l.length by lib_nat)

section Cst
variable (f : G → R) (h : G → Nat) (e : ∀ x, f x = cst K (h x))

include e in
/-- **Handles.** -/
theorem S_cst : ∀ g x, LibGaugeGenus.S K Gp els f g x = cst K (LibGaugeGenus.S natS Gp els h g x)
  | 0, x => e x
  | g + 1, _ => (sum_ext K _ _ (fun _ => (sum_ext K _ _ (fun _ => S_cst g _) els).trans (sum_cst K _ els)) els).trans (sum_cst K _ els)

include e in
/-- **Crosscaps.** -/
theorem Cr_cst : ∀ k x, Cr K Gp els f k x = cst K (Cr natS Gp els h k x)
  | 0, x => e x
  | k + 1, _ => (sum_ext K _ _ (fun _ => Cr_cst k _) els).trans (sum_cst K _ els)

include e in
/-- **Punctures.** -/
theorem Pu_cst : ∀ ts x, Pu K Gp els f ts x = cst K (Pu natS Gp els h ts x)
  | [], x => e x
  | _ :: ts, _ => (sum_ext K _ _ (fun _ => Pu_cst ts _) els).trans (sum_cst K _ els)

end Cst

variable [DecidableEq G]

theorem dlt_cst (x : G) : dlt K Gp x = cst K (dlt natS Gp x) := by
  unfold dlt
  cases decide (x = Gp.one) with
  | false => rfl
  | true => exact (cst_one K).symm

theorem cst_int : ∀ n : Nat, cst Zs n = Int.ofNat n
  | 0 => rfl
  | n + 1 => by show cst Zs n + 1 = _; rw [cst_int n]; rfl

/-- **Commuting pairs, in the natural numbers.** -/
theorem comm_nat (orbs : List (List G)) (hG : ∀ z, OneHot (join orbs) z) (ho : ∀ O, O ∈ orbs → IsOrbit Gp (cjA Gp) O) :
    LibGaugeGenus.S natS Gp (join orbs) (dlt natS Gp) 1 Gp.one = orbs.length * (join orbs).length :=
  Int.ofNat.inj ((cst_int _).symm.trans ((S_cst Zs Gp _ _ _ (dlt_cst Zs Gp) 1 Gp.one).symm.trans (comm_burn Gp orbs hG ho)))

/-- **Pairs with a² b² = 1, in the natural numbers.** -/
theorem klein_nat (orbs : List (List G)) (hG : ∀ z, OneHot (join orbs) z) (hK : ∀ z, OneHotK Zs (join orbs) z)
    (ho : ∀ O, O ∈ orbs → IsOrbit Gp (cjA Gp) O) (r : List G → Bool)
    (r1 : ∀ O, O ∈ orbs → r O = true → ∀ x, x ∈ O → ∃ g, Gp.inv x = (cjA Gp).act g x)
    (r0 : ∀ O, O ∈ orbs → r O = false → ∀ x, x ∈ O → ∀ g, (cjA Gp).act g x ≠ Gp.inv x) :
    Cr natS Gp (join orbs) (dlt natS Gp) 2 Gp.one = LibGS.S (fun O => ind (r O)) orbs * (join orbs).length :=
  Int.ofNat.inj ((cst_int _).symm.trans ((Cr_cst Zs Gp _ _ _ (dlt_cst Zs Gp) 2 Gp.one).symm.trans
    (klein_burn Gp orbs hG hK ho r r1 r0)))

theorem pos_len (z : G) : ∀ l : List G, OneHot l z → 0 < l.length
  | [], h => nomatch (show (0 : Nat) = 1 from h)
  | _ :: _, _ => Nat.succ_le_succ (Nat.zero_le _)

section Main
variable (inj : ∀ a b, cst K a = cst K b → a = b)
  (orbs : List (List G)) (hG : ∀ z, OneHot (join orbs) z) (ho : ∀ O, O ∈ orbs → IsOrbit Gp (cjA Gp) O)
  {J : Type} (lr : List J) (χ : J → G → R) (d m κ : J → R)
  (reg : ∀ x, sum K (fun s => K.mul (d s) (χ s x)) lr = K.mul (sum K (fun _ => K.one) (join orbs)) (indK K (decide (x = Gp.one))))
  (h1 : ∀ s, χ s Gp.one = d s)

include inj hG ho reg h1 in
/-- **Number of characters = number of conjugacy classes, characters with values in K.** -/
theorem num_charK
    (C : ∀ s x, conv K Gp (join orbs) (χ s) (χ s) x = K.mul (m s) (χ s x))
    (A : ∀ s a y, sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) (join orbs) = K.mul (m s) (K.mul (χ s a) (χ s y)))
    (hm : ∀ s, K.mul (d s) (m s) = sum K (fun _ => K.one) (join orbs)) : lr.length = orbs.length := by
  have e := count_int K Gp (join orbs) lr χ d m C A reg 1 []
  have e1 : K.mul (sum K (fun _ => K.one) (join orbs)) (LibGaugeGenus.S K Gp (join orbs) (dlt K Gp) 1 Gp.one)
      = sum K (fun _ => cst K ((join orbs).length * (join orbs).length)) lr := by
    refine e.trans (sum_ext K _ _ (fun s => ?_) lr)
    rw [h1, cst_m, ← len_cst, ← hm s]
    show K.mul (K.mul (d s) (d s)) (K.mul (K.mul K.one (K.mul (m s) (m s))) K.one) = _
    rw [K.mul_comm _ K.one, K.one_mul, K.one_mul, mul4]
  rw [S_cst K Gp _ _ _ (dlt_cst K Gp), comm_nat Gp orbs hG ho, len_cst, ← cst_m,
    sum_cst K (fun _ => (join orbs).length * (join orbs).length), S_const] at e1
  have hp := pos_len Gp.one (join orbs) (hG Gp.one)
  have n := inj _ _ e1
  have n2 : lr.length * (join orbs).length * (join orbs).length = orbs.length * (join orbs).length * (join orbs).length :=
    (show _ = lr.length * ((join orbs).length * (join orbs).length) by generalize (join orbs).length = u; lib_nat).trans
      (n.symm.trans (by generalize (join orbs).length = u; lib_nat))
  exact nat_cancel hp _ _ (nat_cancel hp _ _ n2)

variable (hK : ∀ z, OneHotK Zs (join orbs) z) (r : List G → Bool)
  (r1 : ∀ O, O ∈ orbs → r O = true → ∀ x, x ∈ O → ∃ g, Gp.inv x = (cjA Gp).act g x)
  (r0 : ∀ O, O ∈ orbs → r O = false → ∀ x, x ∈ O → ∀ g, (cjA Gp).act g x ≠ Gp.inv x)
  (Q : ∀ s y, sum K (fun a => χ s (Gp.mul (Gp.mul a a) y)) (join orbs) = K.mul (κ s) (χ s y))

include hG ho hK r1 r0 reg h1 Q in
/-- **The sum of the squares of the Frobenius-Schur sums.** -/
theorem fs_sumK : sum K (fun s => K.mul (sum K (fun a => χ s (Gp.mul a a)) (join orbs)) (sum K (fun a => χ s (Gp.mul a a)) (join orbs))) lr
    = cst K (LibGS.S (fun O => ind (r O)) orbs * ((join orbs).length * (join orbs).length)) := by
  have e := cross_int K Gp (join orbs) lr χ d κ Q reg 2
  rw [Cr_cst K Gp _ _ _ (dlt_cst K Gp), klein_nat Gp orbs hG hK ho r r1 r0, len_cst, ← cst_m] at e
  refine Eq.trans (sum_ext K _ _ (fun s => ?_) lr) (e.symm.trans (congrArg (cst K) ?_))
  · have t : sum K (fun a => χ s (Gp.mul a a)) (join orbs) = K.mul (d s) (κ s) := by
      rw [K.mul_comm, ← h1 s, ← Q s Gp.one]; exact sum_ext K _ _ (fun a => by rw [Gp.mul_one]) _
    rw [t, h1, mul4]
    exact congrArg (K.mul _) (congrArg (fun z => K.mul z (κ s)) (K.one_mul (κ s)).symm)
  · generalize LibGS.S (fun O => ind (r O)) orbs = u; generalize (join orbs).length = v; lib_nat

include inj hG ho hK r1 r0 reg h1 Q in
/-- **Number of real characters = number of real conjugacy classes, characters with values in K.** -/
theorem num_realK (b : J → Bool)
    (hb : ∀ s, K.mul (sum K (fun a => χ s (Gp.mul a a)) (join orbs)) (sum K (fun a => χ s (Gp.mul a a)) (join orbs))
      = cst K (ind (b s) * ((join orbs).length * (join orbs).length))) :
    LibGS.S (fun s => ind (b s)) lr = LibGS.S (fun O => ind (r O)) orbs := by
  have e := fs_sumK K Gp orbs hG ho lr χ d κ reg h1 hK r r1 r0 Q
  rw [sum_ext K _ _ hb lr, sum_cst K (fun s => ind (b s) * ((join orbs).length * (join orbs).length)), S_mul_const] at e
  have hp := pos_len Gp.one (join orbs) (hG Gp.one)
  have n := inj _ _ e
  refine nat_cancel hp _ _ (nat_cancel hp _ _ ?_)
  generalize LibGS.S (fun s => ind (b s)) lr = u at *
  generalize LibGS.S (fun O => ind (r O)) orbs = v at *
  generalize (join orbs).length = w at *
  exact (show u * w * w = u * (w * w) by lib_nat).trans (n.trans (by lib_nat))

end Main

end LibGaugeAnyR

#print axioms LibGaugeAnyR.cst_a
#print axioms LibGaugeAnyR.cst_one
#print axioms LibGaugeAnyR.cst_m
#print axioms LibGaugeAnyR.sum_cst
#print axioms LibGaugeAnyR.len_cst
#print axioms LibGaugeAnyR.S_cst
#print axioms LibGaugeAnyR.Cr_cst
#print axioms LibGaugeAnyR.Pu_cst
#print axioms LibGaugeAnyR.dlt_cst
#print axioms LibGaugeAnyR.cst_int
#print axioms LibGaugeAnyR.comm_nat
#print axioms LibGaugeAnyR.klein_nat
#print axioms LibGaugeAnyR.pos_len
#print axioms LibGaugeAnyR.num_charK
#print axioms LibGaugeAnyR.fs_sumK
#print axioms LibGaugeAnyR.num_realK

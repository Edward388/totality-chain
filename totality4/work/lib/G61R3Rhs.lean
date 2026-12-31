/-
  lib/G61R3Rhs.lean — T46 shared library (G1421, port of the r = 2 file, L3): the certificate terms as pair products.

  N = n+1, Q = Pr A N, U = Pr A n, V = Pr A (n+2) (Pr A m i = A_i A_(m−i)):
    pd_pairs   pdTerm a b = α′ a b · (Q_a Q_b − U_(a−1) V_(b+1))
    dd_pairs   ddTerm a b = β′ a b · (Q_a Q_b − V_a U_b − U_(a−1) V_(b+1) + Q_(a−1) Q_(b+1))
  where α′, β′ are the indicator-weighted coefficients. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R3Defs
import lib.G61R2Lhs
import lib.GridShift

namespace LibG61R3Rhs
open DetChain LibRing LibSum LibSemi LibGridSym LibGridSym8 LibG61R3 LibG61R2Lhs

variable {R : Type} (K : CRing R) (C : Cert)

def alphaP (n a b : Nat) : R :=
  K.mul (K.mul (ind K (decide (1 ≤ a))) (K.mul (ind K (decide (a ≤ b))) (ind K (decide (b ≤ n + 1))))) (alpha K C (n + 1) a b)

def betaP (n a b : Nat) : R :=
  K.mul (K.mul (ind K (decide (1 ≤ a))) (K.mul (ind K (decide (a ≤ b))) (K.mul (ind K (decide (a + b ≤ n + 1))) (ind K (decide (b + 1 ≤ n + 1))))))
    (beta K C (n + 1) a b)

theorem ind_mul_eq (bb : Bool) (x y : R) (h : bb = true → x = y) : K.mul (ind K bb) x = K.mul (ind K bb) y := by
  cases bb
  · show K.mul K.zero x = K.mul K.zero y; lib_ring
  · rw [h rfl]

theorem pd_pairs (A : Nat → R) (n a b : Nat) :
    pdTerm K C A (n + 1) a b = K.mul (alphaP K C n a b)
      (sub K (K.mul (Pr K A (n + 1) a) (Pr K A (n + 1) b)) (K.mul (Pr K A n (a - 1)) (Pr K A (n + 2) (b + 1)))) := by
  unfold pdTerm alphaP
  rw [show ∀ x y z u w : R, K.mul (K.mul x (K.mul y z)) (K.mul u w) = K.mul x (K.mul (K.mul y z) (K.mul u w)) from fun _ _ _ _ _ => by lib_ring,
    show ∀ x y z u w : R, K.mul (K.mul (K.mul x (K.mul y z)) u) w = K.mul x (K.mul (K.mul y z) (K.mul u w)) from fun _ _ _ _ _ => by lib_ring]
  apply ind_mul_eq K _ _ _ (fun h1 => ?_)
  obtain ⟨a', ha⟩ := LibMacMahon.exists_add (of_decide_eq_true h1)
  rw [ha, show 1 + a' = a' + 1 by lib_nat]
  unfold LibG61R2.dl Pr
  rw [show a' + 1 - 1 = a' from rfl, show n - a' = n + 1 - (a' + 1) from (Nat.succ_sub_succ n a').symm, show n + 2 - (b + 1) = n + 1 - b from Nat.succ_sub_succ (n + 1) b]
  unfold sub

  lib_ring

theorem sl (x y : Nat) : x + y - x = y := LibMacMahon.sub_left' x y

theorem dd_pairs (A : Nat → R) (n a b : Nat) :
    ddTerm K C A (n + 1) a b = K.mul (betaP K C n a b)
      (K.add (sub K (sub K (K.mul (Pr K A (n + 1) a) (Pr K A (n + 1) b)) (K.mul (Pr K A (n + 2) a) (Pr K A n b)))
          (K.mul (Pr K A n (a - 1)) (Pr K A (n + 2) (b + 1))))
        (K.mul (Pr K A (n + 1) (a - 1)) (Pr K A (n + 1) (b + 1)))) := by
  unfold ddTerm betaP
  rw [show ∀ x y z u w v : R, K.mul (K.mul x (K.mul y (K.mul z u))) (K.mul w v) = K.mul x (K.mul y (K.mul z (K.mul u (K.mul w v)))) from
      fun _ _ _ _ _ _ => by lib_ring,
    show ∀ x y z u w v : R, K.mul (K.mul (K.mul x (K.mul y (K.mul z u))) w) v = K.mul x (K.mul y (K.mul z (K.mul u (K.mul w v)))) from
      fun _ _ _ _ _ _ => by lib_ring]
  apply ind_mul_eq K _ _ _ (fun h1 => ?_)
  apply ind_mul_eq K _ _ _ (fun _ => ?_)
  apply ind_mul_eq K _ _ _ (fun h3 => ?_)
  apply ind_mul_eq K _ _ _ (fun _ => ?_)
  obtain ⟨a', ha⟩ := LibMacMahon.exists_add (of_decide_eq_true h1)
  obtain ⟨k, hk⟩ := LibMacMahon.exists_add (of_decide_eq_true h3)
  have hn : n = a' + b + k := by
    apply Nat.succ.inj
    show n + 1 = a' + b + k + 1
    rw [hk, ha]; lib_nat
  subst hn
  rw [ha, show 1 + a' = a' + 1 by lib_nat]
  unfold LibG61R2.dl Pr
  rw [show a' + b + k + 1 - b = a' + 1 + k by rw [show a' + b + k + 1 = b + (a' + 1 + k) by lib_nat]; exact sl b _,
    show a' + b + k + 1 - (a' + 1) = b + k by rw [show a' + b + k + 1 = a' + 1 + (b + k) by lib_nat]; exact sl _ _,
    show a' + b + k + 2 - (a' + 1) = b + k + 1 by rw [show a' + b + k + 2 = a' + 1 + (b + k + 1) by lib_nat]; exact sl _ _,
    show a' + b + k - b = a' + k by rw [show a' + b + k = b + (a' + k) by lib_nat]; exact sl _ _,
    show a' + 1 - 1 = a' from rfl,
    show a' + b + k - a' = b + k by rw [show a' + b + k = a' + (b + k) by lib_nat]; exact sl _ _,
    show a' + b + k + 2 - (b + 1) = a' + 1 + k by rw [show a' + b + k + 2 = b + 1 + (a' + 1 + k) by lib_nat]; exact sl _ _,
    show a' + b + k + 1 - a' = b + k + 1 by rw [show a' + b + k + 1 = a' + (b + k + 1) by lib_nat]; exact sl _ _,
    show a' + b + k + 1 - (b + 1) = a' + k by rw [show a' + b + k + 1 = b + 1 + (a' + k) by lib_nat]; exact sl _ _,
    show a' + 1 + k - 1 = a' + k by rw [show a' + 1 + k = 1 + (a' + k) by lib_nat]; exact sl _ _]
  unfold sub
  lib_ring

/-- double sum over [0, M] × [0, M′]. -/
def D2 (f : Nat → Nat → R) (M M' : Nat) : R :=
  sum (toSemi K) (fun a => sum (toSemi K) (fun b => f a b) (rng (M' + 1))) (rng (M + 1))

theorem d2_add (f g : Nat → Nat → R) (M M' : Nat) : D2 K (fun a b => K.add (f a b) (g a b)) M M' = K.add (D2 K f M M') (D2 K g M M') := by
  unfold D2
  refine Eq.trans (sum_ext (toSemi K) _ (fun a => K.add (sum (toSemi K) (fun b => f a b) (rng (M' + 1))) (sum (toSemi K) (fun b => g a b) (rng (M' + 1))))
    (fun a => sum_add (toSemi K) _ _ _) _) (sum_add (toSemi K) _ _ _)

theorem d2_sub (f g : Nat → Nat → R) (M M' : Nat) : D2 K (fun a b => sub K (f a b) (g a b)) M M' = sub K (D2 K f M M') (D2 K g M M') := by
  unfold D2
  refine Eq.trans (sum_ext (toSemi K) _ (fun a => sub K (sum (toSemi K) (fun b => f a b) (rng (M' + 1))) (sum (toSemi K) (fun b => g a b) (rng (M' + 1))))
    (fun a => sum_sub K _ _ _) _) (sum_sub K _ _ _)

theorem d2_ext (f g : Nat → Nat → R) (M M' : Nat) (h : ∀ a b, f a b = g a b) : D2 K f M M' = D2 K g M M' := by
  unfold D2
  exact sum_ext (toSemi K) _ _ (fun a => sum_ext (toSemi K) _ _ (fun b => h a b) _) _

theorem rhs_split (A : Nat → R) (n : Nat) :
    rhs K C A (n + 1) = K.add (sub K (sub K
        (D2 K (fun a b => K.mul (K.add (alphaP K C n a b) (betaP K C n a b)) (K.mul (Pr K A (n + 1) a) (Pr K A (n + 1) b))) (n + 1) (n + 1))
        (D2 K (fun a b => K.mul (K.add (alphaP K C n a b) (betaP K C n a b)) (K.mul (Pr K A n (a - 1)) (Pr K A (n + 2) (b + 1)))) (n + 1) (n + 1)))
        (D2 K (fun a b => K.mul (betaP K C n a b) (K.mul (Pr K A (n + 2) a) (Pr K A n b))) (n + 1) (n + 1)))
      (D2 K (fun a b => K.mul (betaP K C n a b) (K.mul (Pr K A (n + 1) (a - 1)) (Pr K A (n + 1) (b + 1)))) (n + 1) (n + 1)) := by
  rw [← d2_sub, ← d2_sub, ← d2_add]
  show D2 K (fun a b => K.add (pdTerm K C A (n + 1) a b) (ddTerm K C A (n + 1) a b)) (n + 1) (n + 1) = _
  apply d2_ext K _ _ _ _ (fun a b => ?_)
  rw [pd_pairs, dd_pairs]
  unfold sub; lib_ring

def alphaR (n a b : Nat) : R := K.mul (K.mul (ind K (decide (a ≤ b))) (ind K (decide (b ≤ n + 1)))) (alpha K C (n + 1) a b)
def betaR (n a b : Nat) : R :=
  K.mul (K.mul (ind K (decide (a ≤ b))) (K.mul (ind K (decide (a + b ≤ n + 1))) (ind K (decide (b + 1 ≤ n + 1))))) (beta K C (n + 1) a b)

theorem alphaP_eq (n a b : Nat) : alphaP K C n a b = K.mul (ind K (decide (1 ≤ a))) (alphaR K C n a b) := by
  unfold alphaP alphaR; lib_ring
theorem betaP_eq (n a b : Nat) : betaP K C n a b = K.mul (ind K (decide (1 ≤ a))) (betaR K C n a b) := by
  unfold betaP betaR; lib_ring

theorem not_le_succ (n t : Nat) : ¬ (n + 2 + t ≤ n + 1) := fun h =>
  Nat.lt_irrefl (n + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (n + 1)) (Nat.le_trans (Nat.le_add_right (n + 2) t) h))

theorem betaR_big_a (n t b : Nat) : betaR K C n (n + 2 + t) b = K.zero := by
  unfold betaR
  rw [show n + 2 + t + b = n + 2 + (t + b) by lib_nat, decide_eq_false (not_le_succ n (t + b))]
  show K.mul (K.mul _ (K.mul K.zero _)) _ = K.zero; lib_ring

theorem betaR_big_b (n a : Nat) : betaR K C n a (n + 1) = K.zero := by
  unfold betaR
  rw [decide_eq_false (not_le_succ n 0)]
  show K.mul (K.mul _ (K.mul _ K.zero)) _ = K.zero; lib_ring

theorem betaP_big_a (n t b : Nat) : betaP K C n (n + 2 + t) b = K.zero := by
  rw [betaP_eq, betaR_big_a]; lib_ring
theorem betaP_big_b (n a : Nat) : betaP K C n a (n + 1) = K.zero := by
  rw [betaP_eq, betaR_big_b]; lib_ring

theorem part1 (c : Nat → Nat → R) (F : Nat → R) (n : Nat) :
    D2 K (fun a b => K.mul (c a b) (K.mul (F a) (F b))) (n + 1) (n + 1) = gs K c F F (n + 1) (n + 1) := rfl

theorem part2 (A : Nat → R) (n : Nat) :
    D2 K (fun a b => K.mul (K.add (alphaP K C n a b) (betaP K C n a b)) (K.mul (Pr K A n (a - 1)) (Pr K A (n + 2) (b + 1)))) (n + 1) (n + 1)
      = gs K (fun x y => K.mul (ind K (decide (1 ≤ y))) (K.add (alphaR K C n (x + 1) (y - 1)) (betaR K C n (x + 1) (y - 1))))
          (Pr K A n) (Pr K A (n + 2)) n (n + 2) := by
  rw [← LibGridShift.shift_uv K (fun a b => K.add (alphaR K C n a b) (betaR K C n a b)) (Pr K A n) (Pr K A (n + 2)) n (n + 1)]
  apply d2_ext K _ _ _ _ (fun a b => ?_)
  show _ = K.mul (ind K (decide (1 ≤ a))) (K.mul (K.add (alphaR K C n a b) (betaR K C n a b)) _)
  rw [alphaP_eq, betaP_eq]; lib_ring

theorem part3 (A : Nat → R) (n : Nat) :
    D2 K (fun a b => K.mul (betaP K C n a b) (K.mul (Pr K A (n + 2) a) (Pr K A n b))) (n + 1) (n + 1)
      = gs K (fun x y => betaP K C n y x) (Pr K A n) (Pr K A (n + 2)) n (n + 2) := by
  show sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (betaP K C n a b) (K.mul (Pr K A (n + 2) a) (Pr K A n b))) (rng (n + 1 + 1))) (rng (n + 1 + 1)) = _
  rw [LibGridShift.gs_transpose K (betaP K C n) (Pr K A n) (Pr K A (n + 2)) (n + 1) (n + 1)]
  rw [← LibGridShift.gs_pad_row K (fun x y => betaP K C n y x) _ _ n (n + 1) (fun j _ => betaP_big_b K C n j)]
  exact LibGridShift.gs_pad_col K (fun x y => betaP K C n y x) _ _ n (n + 1) (fun i _ => by
    show betaP K C n (n + 1 + 1) i = K.zero
    exact betaP_big_a K C n 0 i)

theorem part4 (A : Nat → R) (n : Nat) :
    D2 K (fun a b => K.mul (betaP K C n a b) (K.mul (Pr K A (n + 1) (a - 1)) (Pr K A (n + 1) (b + 1)))) (n + 1) (n + 1)
      = gs K (fun x y => K.mul (ind K (decide (1 ≤ y))) (betaR K C n (x + 1) (y - 1))) (Pr K A (n + 1)) (Pr K A (n + 1)) (n + 1) (n + 1) := by
  rw [show D2 K (fun a b => K.mul (betaP K C n a b) (K.mul (Pr K A (n + 1) (a - 1)) (Pr K A (n + 1) (b + 1)))) (n + 1) (n + 1)
      = D2 K (fun a b => K.mul (ind K (decide (1 ≤ a))) (K.mul (betaR K C n a b) (K.mul (Pr K A (n + 1) (a - 1)) (Pr K A (n + 1) (b + 1))))) (n + 1) (n + 1)
      from d2_ext K _ _ _ _ (fun a b => by rw [betaP_eq]; lib_ring)]
  show sum (toSemi K) _ (rng (n + 1 + 1)) = _
  rw [LibGridShift.shift_uv K (betaR K C n) (Pr K A (n + 1)) (Pr K A (n + 1)) n (n + 1)]
  rw [LibGridShift.gs_pad_row K _ _ _ n (n + 2) (fun j _ => by
    show K.mul _ (betaR K C n (n + 1 + 1) (j - 1)) = K.zero
    rw [show n + 1 + 1 = n + 2 + 0 from rfl, betaR_big_a]; lib_ring)]
  exact (LibGridShift.gs_pad_col K _ _ _ (n + 1) (n + 1) (fun i _ => by
    show K.mul _ (betaR K C n (i + 1) (n + 1 + 1 - 1)) = K.zero
    rw [show n + 1 + 1 - 1 = n + 1 from rfl, betaR_big_b]; lib_ring)).symm

end LibG61R3Rhs

#print axioms LibG61R3Rhs.pd_pairs
#print axioms LibG61R3Rhs.dd_pairs
#print axioms LibG61R3Rhs.rhs_split
#print axioms LibG61R3Rhs.part2
#print axioms LibG61R3Rhs.part3
#print axioms LibG61R3Rhs.part4

#print axioms LibG61R3Rhs.ind_mul_eq
#print axioms LibG61R3Rhs.sl
#print axioms LibG61R3Rhs.d2_add
#print axioms LibG61R3Rhs.d2_sub
#print axioms LibG61R3Rhs.d2_ext
#print axioms LibG61R3Rhs.alphaP_eq
#print axioms LibG61R3Rhs.betaP_eq
#print axioms LibG61R3Rhs.not_le_succ
#print axioms LibG61R3Rhs.betaR_big_a
#print axioms LibG61R3Rhs.betaR_big_b
#print axioms LibG61R3Rhs.betaP_big_a
#print axioms LibG61R3Rhs.betaP_big_b
#print axioms LibG61R3Rhs.part1

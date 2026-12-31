/-
  ym/ModeShell — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b3): the excesses of all shells of modes together.
    Mx C i    C · 8^i, a bound for the number of the modes whose frequency is between 2^i and 2^(i+1)
    sh        the list of the excesses: m i modes with excess e i for each shell i < K
    shells    **if 2 ε ≤ 1 there is B with Π (1 + ε^(2^i)) ≤ B over m i ≤ C · 8^i modes in each shell i < K, for every number K of shells**
    los_sh    so a product of such modes has loss at most B, and B does not depend on the number of the modes
  The excess ε^(2^i) after i doublings is WedFin.los_it.  Neither the loss of one mode at its own time nor the comparison of the kernel of a
  box with a product of modes is proved here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ModeList
import ym.ConcHalf
import ym.ActLog

namespace ModeShell

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TimeDecay (pw pw_nn pw_one)
open ModeProd ModeList
open SU2Char (cN)

def Mx (C : Nat) : Nat → Nat
  | 0 => C
  | i + 1 => (Mx C i + Mx C i + (Mx C i + Mx C i)) + (Mx C i + Mx C i + (Mx C i + Mx C i))

/-- n times the number x in front of t, and the shells -/
def rp (x : Q) : Nat → List Q → List Q
  | 0, t => t
  | n + 1, t => x :: rp x n t
def sh (m : Nat → Nat) (e : Nat → Q) : Nat → List Q
  | 0 => []
  | K + 1 => rp (e K) (m K) (sh m e K)
def pn (x : Q) : Nat → Q
  | 0 => ratR.one
  | n + 1 => ratR.mul (ratR.add ratR.one x) (pn x n)

theorem cs1 (n : Nat) : cN ratR (n + 1) = ratR.add (cN ratR n) ratR.one := by
  rw [SU2Char.cN_add ratR n 1]
  refine congrArg (ratR.add (cN ratR n)) ?_
  show ratR.add ratR.one ratR.zero = ratR.one
  lib_ring
theorem cnn : ∀ n, ratO.le ratR.zero (cN ratR n)
  | 0 => ratO.le_refl _
  | n + 1 => by
    rw [cs1]
    exact nn_add ratR ratO _ _ (cnn n) LimLe.one_pos.1

theorem rp_su (x : Q) (t : List Q) : ∀ n, su (rp x n t) = ratR.add (ratR.mul (cN ratR n) x) (su t)
  | 0 => by
    show su t = ratR.add (ratR.mul ratR.zero x) (su t)
    generalize su t = s
    lib_ring
  | n + 1 => by
    show ratR.add x (su (rp x n t)) = _
    rw [rp_su x t n, cs1]
    generalize su t = s
    generalize cN ratR n = c
    lib_ring
theorem rp_pe (x : Q) (t : List Q) : ∀ n, pe (rp x n t) = ratR.mul (pn x n) (pe t)
  | 0 => (ratR.one_mul _).symm
  | n + 1 => by
    show ratR.mul (ratR.add ratR.one x) (pe (rp x n t)) = ratR.mul (ratR.mul (ratR.add ratR.one x) (pn x n)) (pe t)
    rw [rp_pe x t n]
    generalize pe t = s
    generalize pn x n = c
    lib_ring
theorem rp_nn (x : Q) (hx : ratO.le ratR.zero x) (t : List Q) (h : Nn t) : ∀ n, Nn (rp x n t)
  | 0 => h
  | n + 1 => ⟨hx, rp_nn x hx t h n⟩
theorem sh_nn (m : Nat → Nat) (e : Nat → Q) (he : ∀ i, ratO.le ratR.zero (e i)) : ∀ K, Nn (sh m e K)
  | 0 => trivial
  | K + 1 => rp_nn (e K) (he K) _ (sh_nn m e he K) (m K)

theorem pn_nn (x : Q) (hx : ratO.le ratR.zero x) : ∀ n, ratO.le ratR.zero (pn x n)
  | 0 => LimLe.one_pos.1
  | n + 1 => ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ LimLe.one_pos.1 hx) (pn_nn x hx n)
theorem pn_up (x : Q) (hx : ratO.le ratR.zero x) (n : Nat) : ∀ j, ratO.le (pn x n) (pn x (n + j))
  | 0 => ratO.le_refl _
  | j + 1 => by
    refine ratO.le_trans _ _ _ (pn_up x hx n j) (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hx (pn_nn x hx (n + j))) ?_)
    show ratR.add (ratR.mul (ratR.add ratR.one x) (pn x (n + j))) (ratR.neg (pn x (n + j))) = _
    generalize pn x (n + j) = c
    lib_ring
theorem pn_mo (x : Q) (hx : ratO.le ratR.zero x) (n k : Nat) (h : n ≤ k) : ratO.le (pn x n) (pn x k) := by
  obtain ⟨j, hj⟩ := ConcHalf.le_ex n k h
  rw [hj]
  exact pn_up x hx n j

/-- products of numbers which are not negative -/
theorem mm (a b c d : Q) (h : ratO.le a b) (h' : ratO.le c d) (b0 : ratO.le ratR.zero b) (c0 : ratO.le ratR.zero c) : ratO.le (ratR.mul a c) (ratR.mul b d) := by
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) c0) (ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ h'))) ?_
  lib_ring

theorem sh_mo (m M : Nat → Nat) (e : Nat → Q) (he : ∀ i, ratO.le ratR.zero (e i)) (h : ∀ i, m i ≤ M i) : ∀ K, ratO.le (pe (sh m e K)) (pe (sh M e K))
  | 0 => ratO.le_refl _
  | K + 1 => by
    show ratO.le (pe (rp (e K) (m K) (sh m e K))) (pe (rp (e K) (M K) (sh M e K)))
    rw [rp_pe, rp_pe]
    exact mm _ _ _ _ (pn_mo _ (he K) _ _ (h K)) (sh_mo m M e he h K) (pn_nn _ (he K) _) (pe_nn _ (sh_nn m e he K))

theorem sh_up (m : Nat → Nat) (e : Nat → Q) (he : ∀ i, ratO.le ratR.zero (e i)) (K : Nat) : ∀ j, ratO.le (pe (sh m e K)) (pe (sh m e (K + j)))
  | 0 => ratO.le_refl _
  | j + 1 => by
    refine ratO.le_trans _ _ _ (sh_up m e he K j) ?_
    show ratO.le (pe (sh m e (K + j))) (pe (rp (e (K + j)) (m (K + j)) (sh m e (K + j))))
    rw [rp_pe]
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm) ?_
    have o := pn_up (e (K + j)) (he (K + j)) 0 (m (K + j))
    rw [Nat.zero_add] at o
    exact GramCorr.mr _ _ _ o (pe_nn _ (sh_nn m e he (K + j)))

theorem sh_sp (m : Nat → Nat) (e : Nat → Q) (a : Nat) : ∀ j, pe (sh m e (a + j)) = ratR.mul (pe (sh m e a)) (pe (sh (fun i => m (a + i)) (fun i => e (a + i)) j))
  | 0 => by
    show pe (sh m e a) = ratR.mul (pe (sh m e a)) ratR.one
    generalize pe (sh m e a) = c
    lib_ring
  | j + 1 => by
    show pe (rp (e (a + j)) (m (a + j)) (sh m e (a + j))) = ratR.mul (pe (sh m e a)) (pe (rp (e (a + j)) (m (a + j)) (sh (fun i => m (a + i)) (fun i => e (a + i)) j)))
    rw [rp_pe, rp_pe, sh_sp m e a j]
    generalize pe (sh m e a) = c
    generalize pn (e (a + j)) (m (a + j)) = d
    generalize pe (sh (fun i => m (a + i)) (fun i => e (a + i)) j) = f
    lib_ring

/-! ## the shells of high frequency -/

section
variable (C : Nat) (ε : Q) (e0 : ratO.le ratR.zero ε) (e2 : ratO.le (ratR.add ε ε) ratR.one)

/-- the total excess of a full shell -/
def y (i : Nat) : Q := ratR.mul (cN ratR (Mx C i)) (pw ε i)

include e0 in
theorem y_nn (i : Nat) : ratO.le ratR.zero (y C ε i) := ratO.mul_nonneg _ _ (cnn _) (pw_nn ε e0 i)

include e0 e2 in
theorem e_one : ratO.le ε ratR.one := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ e0 (by lib_ring)) e2

include e0 e2 in
/-- 16 ε^(2^(2+n)) ≤ 1 -/
theorem sx : ∀ n, ratO.le (ratR.mul (ratR.mul LossOrd.four LossOrd.four) (pw ε (2 + n))) ratR.one
  | 0 => by
    have o := LimLe.one_pos.1
    have d := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ e2) (nn_add ratR ratO _ _ o (nn_add ratR ratO _ _ e0 e0))
    have u := ratO.mul_nonneg _ _ LossOrd.four_nn (ratO.mul_nonneg _ _ e0 e0)
    have f := ratO.mul_nonneg _ _ d (nn_add ratR ratO _ _ o u)
    refine of_cert ratR ratO _ _ _ f ?_
    show ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul LossOrd.four LossOrd.four) (ratR.mul (ratR.mul ε ε) (ratR.mul ε ε)))) = _
    unfold LossOrd.four
    lib_ring
  | n + 1 => by
    have i := to_sub ratR ratO _ _ (sx n)
    have p := pw_nn ε e0 (2 + n)
    have q := to_sub ratR ratO _ _ (pw_one ε e0 (e_one ε e0 e2) (2 + n))
    have k := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ LossOrd.four_nn LossOrd.four_nn) (ratO.mul_nonneg _ _ p q)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ i k) ?_
    show ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul LossOrd.four LossOrd.four) (ratR.mul (pw ε (2 + n)) (pw ε (2 + n))))) = _
    generalize pw ε (2 + n) = x
    generalize LossOrd.four = f
    lib_ring

include e0 e2 in
/-- **from the third shell on the total excess is halved at least** -/
theorem hlf (n : Nat) : ratO.le (ratR.add (y C ε (2 + n + 1)) (y C ε (2 + n + 1))) (y C ε (2 + n)) := by
  have k := ratO.mul_nonneg _ _ (y_nn C ε e0 (2 + n)) (to_sub ratR ratO _ _ (sx ε e0 e2 n))
  refine of_cert ratR ratO _ _ _ k ?_
  have a : y C ε (2 + n + 1) = ratR.mul (cN ratR ((Mx C (2 + n) + Mx C (2 + n) + (Mx C (2 + n) + Mx C (2 + n))) + (Mx C (2 + n) + Mx C (2 + n) + (Mx C (2 + n) + Mx C (2 + n)))))
    (ratR.mul (pw ε (2 + n)) (pw ε (2 + n))) := rfl
  rw [a, SU2Char.cN_add, SU2Char.cN_add, SU2Char.cN_add]
  unfold y LossOrd.four
  generalize pw ε (2 + n) = x
  generalize cN ratR (Mx C (2 + n)) = c
  lib_ring

include e0 e2 in
theorem y_pn : ∀ n, ratO.le (ratR.mul (cN ratR (n + 1)) (y C ε (2 + n))) (y C ε 2)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul (ratR.add ratR.one ratR.zero) (y C ε 2) = y C ε 2
    generalize y C ε 2 = c
    lib_ring)
  | n + 1 => by
    refine ratO.le_trans _ _ _ ?_ (y_pn n)
    have a := ratO.mul_nonneg _ _ (cnn (n + 1)) (to_sub ratR ratO _ _ (hlf C ε e0 e2 n))
    have b := ratO.mul_nonneg _ _ (cnn n) (y_nn C ε e0 (2 + n + 1))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
    show ratR.add (ratR.mul (cN ratR (n + 1)) (y C ε (2 + n))) (ratR.neg (ratR.mul (cN ratR (n + 1 + 1)) (y C ε (2 + n + 1)))) = _
    rw [cs1 (n + 1), cs1 n]
    generalize y C ε (2 + n + 1) = u
    generalize y C ε (2 + n) = v
    generalize cN ratR n = c
    lib_ring

/-- the number of the first shells -/
def st : Nat := (Mx C 2 + 1) + (Mx C 2 + 1) + ((Mx C 2 + 1) + (Mx C 2 + 1))

include e0 e2 in
theorem y_st : ratO.le (ratR.mul LossOrd.four (y C ε (2 + st C))) ratR.one := by
  have h := y_pn C ε e0 e2 (st C)
  have p := to_sub ratR ratO _ _ (pw_one ε e0 (e_one ε e0 e2) 2)
  have q := ratO.mul_nonneg _ _ (cnn (Mx C 2)) p
  have z := y_nn C ε e0 (2 + st C)
  have c : YMChain.Pos ratR ratO (cN ratR (Mx C 2 + 1)) := ActLog.cN_pos (Mx C 2 + 1) (Nat.succ_le_succ (Nat.zero_le _))
  refine LossOrd.can _ _ _ c ?_
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) q) (nn_add ratR ratO _ _ z LimLe.one_pos.1)) ?_
  have e : cN ratR (st C + 1) = ratR.add (ratR.add (ratR.add (cN ratR (Mx C 2 + 1)) (cN ratR (Mx C 2 + 1))) (ratR.add (cN ratR (Mx C 2 + 1)) (cN ratR (Mx C 2 + 1)))) ratR.one := by
    rw [cs1 (st C)]
    unfold st
    rw [SU2Char.cN_add, SU2Char.cN_add]
  have f : y C ε 2 = ratR.mul (cN ratR (Mx C 2)) (pw ε 2) := rfl
  rw [e, f, cs1 (Mx C 2)]
  unfold LossOrd.four
  generalize y C ε (2 + st C) = u
  generalize pw ε 2 = v
  generalize cN ratR (Mx C 2) = w
  lib_ring

include e0 e2 in
theorem tl (a : Nat) : ∀ j, ratO.le (ratR.add (su (sh (fun i => Mx C (2 + a + i)) (fun i => pw ε (2 + a + i)) j)) (ratR.add (y C ε (2 + a + j)) (y C ε (2 + a + j)))) (ratR.add (y C ε (2 + a)) (y C ε (2 + a)))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add ratR.zero (ratR.add (y C ε (2 + a)) (y C ε (2 + a))) = _
    generalize y C ε (2 + a) = c
    lib_ring)
  | j + 1 => by
    refine ratO.le_trans _ _ _ ?_ (tl a j)
    have h := hlf C ε e0 e2 (a + j)
    rw [← Nat.add_assoc] at h
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) ?_
    show ratR.add _ (ratR.neg (ratR.add (su (rp (pw ε (2 + a + j)) (Mx C (2 + a + j)) (sh (fun i => Mx C (2 + a + i)) (fun i => pw ε (2 + a + i)) j))) (ratR.add (y C ε (2 + a + j + 1)) (y C ε (2 + a + j + 1))))) = _
    rw [rp_su]
    show ratR.add _ (ratR.neg (ratR.add (ratR.add (y C ε (2 + a + j)) _) _)) = _
    generalize su (sh (fun i => Mx C (2 + a + i)) (fun i => pw ε (2 + a + i)) j) = s
    generalize y C ε (2 + a + j) = u
    generalize y C ε (2 + a + j + 1) = v
    lib_ring

include e0 e2 in
/-- **the excesses of all shells together** -/
theorem shells : ∃ B, ratO.le ratR.zero B ∧ ∀ (K : Nat) (m : Nat → Nat), (∀ i, m i ≤ Mx C i) → ratO.le (pe (sh m (pw ε) K)) B := by
  have p := pw_nn ε e0
  have b0 := pe_nn _ (sh_nn (Mx C) (pw ε) p (2 + st C))
  refine ⟨ratR.mul (pe (sh (Mx C) (pw ε) (2 + st C))) (ratR.add ratR.one ratR.one), ratO.mul_nonneg _ _ b0 LimLe.two_pos.1, fun K m hm => ?_⟩
  refine ratO.le_trans _ _ _ (sh_mo m (Mx C) (pw ε) p hm K) (ratO.le_trans _ _ _ (sh_up (Mx C) (pw ε) p K (2 + st C)) ?_)
  rw [Nat.add_comm K (2 + st C), sh_sp]
  have n := sh_nn (fun i => Mx C (2 + st C + i)) (fun i => pw ε (2 + st C + i)) (fun i => p _) K
  refine mm _ _ _ _ (ratO.le_refl _) (pe_two _ n ?_) b0 (pe_nn _ n)
  have t := to_sub ratR ratO _ _ (tl C ε e0 e2 (st C) K)
  have z := y_nn C ε e0 (2 + st C + K)
  have s := to_sub ratR ratO _ _ (y_st C ε e0 e2)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ t t) (nn_add ratR ratO _ _ s (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ z z) (nn_add ratR ratO _ _ z z)))) ?_
  unfold LossOrd.four
  generalize su (sh (fun i => Mx C (2 + st C + i)) (fun i => pw ε (2 + st C + i)) K) = a
  generalize y C ε (2 + st C + K) = b
  generalize y C ε (2 + st C) = c
  lib_ring

end

/-- **the loss of a product of shells of modes, with one bound for every number of shells** -/
theorem los_sh (C : Nat) (ε : Q) (e0 : ratO.le ratR.zero ε) (e2 : ratO.le (ratR.add ε ε) ratR.one) : ∃ B, ratO.le ratR.zero B ∧
    ∀ (K : Nat) (m : Nat → Nat), (∀ i, m i ≤ Mx C i) → ∀ (n : Nat) (t : List Md), Ex t (sh m (pw ε) K) → Al n t → Los (Wt t) (Lf t) (Kr t) n B := by
  obtain ⟨B, B0, h⟩ := shells C ε e0 e2
  refine ⟨B, B0, fun K m hm n t e a => ?_⟩
  have k := los_list n t a
  rw [pr_pe t _ e] at k
  exact ⟨B0, ratO.le_trans _ _ _ k.2 (GramCorr.mr _ _ _ (h K m hm) (S_nn (Wt t) (Lf t) (Kr t) (wt0 t) n))⟩

end ModeShell
#print axioms ModeShell.cs1
#print axioms ModeShell.cnn
#print axioms ModeShell.rp_su
#print axioms ModeShell.rp_pe
#print axioms ModeShell.rp_nn
#print axioms ModeShell.sh_nn
#print axioms ModeShell.pn_nn
#print axioms ModeShell.pn_up
#print axioms ModeShell.pn_mo
#print axioms ModeShell.mm
#print axioms ModeShell.sh_mo
#print axioms ModeShell.sh_up
#print axioms ModeShell.sh_sp
#print axioms ModeShell.y_nn
#print axioms ModeShell.e_one
#print axioms ModeShell.sx
#print axioms ModeShell.hlf
#print axioms ModeShell.y_pn
#print axioms ModeShell.y_st
#print axioms ModeShell.tl
#print axioms ModeShell.shells
#print axioms ModeShell.los_sh

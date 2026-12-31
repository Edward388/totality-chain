/-
  ym/ExpBump — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14n): two exact and one approximate inequality for the truncated exponential ex N.
    bump     **z^κ ex N (κ (1 − z)) ≤ 1** for 0 ≤ z ≤ 1 and every natural κ and N
    join     two such inequalities give the one for the sum of the arguments;  fin: P ex N (a + b) ≤ ex N a if P ex N b ≤ 1
             so Π z_l^κ ex N (κ n) ≤ ex N (κ Σ z_l): the weight near its maximum against a product of functions of one link each
    term     x^m ≤ m! ex N x for m ≤ N and x ≥ 0
    many     **Π ex N (a_i) ex N (y) ≤ ex N (Σ a_i + y) + ε at all large orders N**, for a_i in [0, M] and |y| ≤ M
  They are to be used for the partition function from below and for the filled mean of ym/ChessFour from above.  BandPlaq.PlaqB, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ExpShift
import ym.StartSmall

namespace ExpBump

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open LinkIntegral (pwR)
open SU2Char (cN)
open ExpRat (cfQ)
open ExpGain (ex ex_nn tk tk_nn)
open TrunStep (ex_low ex_mo)
open RadMom (ab)
open YMChain (Pos)

theorem o1 : ratO.le ratR.zero ratR.one := RootLow.o1

theorem pw0 (z : Q) (h : ratO.le ratR.zero z) : ∀ k, ratO.le ratR.zero (pwR ratR z k) := StartSmall.pw_nn z h

/-- **two inequalities** -/
theorem join (N : Nat) (P R a b : Q) (P0 : ratO.le ratR.zero P) (R0 : ratO.le ratR.zero R) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
    (h : ratO.le (ratR.mul P (ex N a)) ratR.one) (h' : ratO.le (ratR.mul R (ex N b)) ratR.one) : ratO.le (ratR.mul (ratR.mul P R) (ex N (ratR.add a b))) ratR.one := by
  have s := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ P0 R0) (to_sub ratR ratO _ _ (ex_low N a b a0 b0))
  have t := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ R0 (ex_nn N b b0)) (to_sub ratR ratO _ _ h)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s t) (to_sub ratR ratO _ _ h')) ?_
  generalize ex N (ratR.add a b) = x
  generalize ex N a = y
  generalize ex N b = z
  lib_ring

/-- **from the product to the exponential** -/
theorem fin (N : Nat) (P a b : Q) (P0 : ratO.le ratR.zero P) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
    (h : ratO.le (ratR.mul P (ex N b)) ratR.one) : ratO.le (ratR.mul P (ex N (ratR.add a b))) (ex N a) := by
  have s := ratO.mul_nonneg _ _ P0 (to_sub ratR ratO _ _ (ex_low N a b a0 b0))
  have t := ratO.mul_nonneg _ _ (ex_nn N a a0) (to_sub ratR ratO _ _ h)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s t) ?_
  generalize ex N (ratR.add a b) = x
  generalize ex N a = y
  generalize ex N b = z
  lib_ring

theorem ex0 (N : Nat) : ex N ratR.zero = ratR.one := GSeq.exp_zero N

/-- **one factor** -/
theorem bump (N : Nat) (z : Q) (z0 : ratO.le ratR.zero z) (z1 : ratO.le z ratR.one) : ∀ κ : Nat, ratO.le (ratR.mul (pwR ratR z κ) (ex N (ratR.mul (cN ratR κ) (ratR.add ratR.one (ratR.neg z))))) ratR.one
  | 0 => by
    have e : ratR.mul (cN ratR 0) (ratR.add ratR.one (ratR.neg z)) = ratR.zero := by
      show ratR.mul ratR.zero _ = ratR.zero
      lib_ring
    rw [e, ex0]
    exact R2aAbs.leq ratR ratO _ _ (ratR.one_mul _)
  | κ + 1 => by
    have t0 := to_sub ratR ratO _ _ z1
    have k0 := SU2CharExp.cN_nn ratR ratO o1 κ
    have a := StartSmall.ex_up (ratR.add ratR.one (ratR.neg z)) t0 N
    have e1 : ratR.add ratR.one (ratR.neg (ratR.add ratR.one (ratR.neg z))) = z := by lib_ring
    rw [e1] at a
    have j := join N _ _ _ _ (pw0 z z0 κ) z0 (ratO.mul_nonneg _ _ k0 t0) t0 (bump N z z0 z1 κ) a
    have e2 : ratR.mul (cN ratR (κ + 1)) (ratR.add ratR.one (ratR.neg z)) = ratR.add (ratR.mul (cN ratR κ) (ratR.add ratR.one (ratR.neg z))) (ratR.add ratR.one (ratR.neg z)) := by
      show ratR.mul (ratR.add ratR.one (cN ratR κ)) _ = _
      generalize cN ratR κ = c
      lib_ring
    rw [e2]
    exact j

/-! ## a power -/

/-- **a power against the exponential** -/
theorem term (x : Q) (hx : ratO.le ratR.zero x) (m d : Nat) : ratO.le (ratR.mul (cfQ m) (pwR ratR x m)) (ex (m + d) x) := by
  refine ratO.le_trans _ _ _ ?_ (TrunStep.ex_up x hx m d)
  have q := ExpProdTail.sumR_nn ratR ratO (tk x) (tk_nn x hx) m
  refine of_cert ratR ratO _ _ _ q ?_
  show ratR.add (ratR.add (ExpProdE.sumR ratR (tk x) m) (tk x m)) (ratR.neg (tk x m)) = _
  generalize ExpProdE.sumR ratR (tk x) m = a
  generalize tk x m = b
  lib_ring

/-! ## many factors -/

/-- the product of the exponentials -/
def pe (N : Nat) : List Q → Q
  | [] => ratR.one
  | a :: l => ratR.mul (ex N a) (pe N l)
def se : List Q → Q
  | [] => ratR.zero
  | a :: l => ratR.add a (se l)

theorem se_ab (M : Q) : ∀ l : List Q, (∀ a, a ∈ l → ratO.le ratR.zero a ∧ ratO.le a M) → ab ratR ratO (se l) (ratR.mul (cN ratR l.length) M)
  | [], _ => by
    show ab ratR ratO ratR.zero (ratR.mul ratR.zero M)
    rw [show ratR.mul ratR.zero M = ratR.zero by lib_ring]
    exact TrunProd.ab_self _ (ratO.le_refl _)
  | a :: l, h => by
    have p := h a (List.Mem.head _)
    have s := RadMom.ab_add ratR ratO _ _ _ _ (RadMom.ab_le ratR ratO _ _ _ (TrunProd.ab_self _ p.1) p.2) (se_ab M l (fun b hb => h b (List.Mem.tail _ hb)))
    have e : ratR.mul (cN ratR (a :: l).length) M = ratR.add M (ratR.mul (cN ratR l.length) M) := by
      show ratR.mul (ratR.add ratR.one (cN ratR l.length)) M = _
      generalize cN ratR l.length = c
      lib_ring
    rw [e]
    exact s

/-- **many factors** -/
theorem many (M : Q) (hM : ratO.le ratR.zero M) : ∀ (n : Nat) (ε : Q), Pos ratR ratO ε → ∃ N0, ∀ j (l : List Q) (y : Q), l.length = n → (∀ a, a ∈ l → ratO.le ratR.zero a ∧ ratO.le a M) → ab ratR ratO y M →
    ratO.le (ratR.mul (pe (N0 + j) l) (ex (N0 + j) y)) (ratR.add (ex (N0 + j) (ratR.add (se l) y)) ε)
  | 0, ε, hε => ⟨0, fun j l y hl _ _ => by
    cases l with
    | cons a l => cases hl
    | nil =>
      show ratO.le (ratR.mul ratR.one (ex (0 + j) y)) (ratR.add (ex (0 + j) (ratR.add ratR.zero y)) ε)
      rw [ratR.zero_add]
      refine of_cert ratR ratO _ _ _ hε.1 ?_
      generalize ex (0 + j) y = x
      lib_ring⟩
  | n + 1, ε, hε => by
    obtain ⟨δ, hδ, h2⟩ := LimLe.half ε hε
    obtain ⟨N1, h1⟩ := ZNGBound.expR_unif M hM
    have B1 : Pos ratR ratO (ratR.add ratR.one (ratR.add (ex N1 M) (ratR.add ratR.one ratR.one))) :=
      LimLe.pos_add _ _ LimLe.one_pos (nn_add ratR ratO _ _ (ex_nn N1 M hM) (nn_add ratR ratO _ _ o1 o1))
    obtain ⟨η, hη, e⟩ := LimLe.part _ δ B1 hδ
    obtain ⟨N2, i2⟩ := many M hM n η hη
    have c0 := SU2CharExp.cN_nn ratR ratO o1 n
    have K0 : ratO.le ratR.zero (ratR.add (ratR.mul (cN ratR n) M) M) := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ c0 hM) hM
    obtain ⟨N3, i3⟩ := ExpShift.pair (ratR.add (ratR.mul (cN ratR n) M) M) δ K0 hδ.1 hδ.2
    refine ⟨N2 + N3, fun j l y hl hb hy => ?_⟩
    cases l with
    | nil => cases hl
    | cons a l =>
      have hl' : l.length = n := Nat.succ.inj hl
      have p := hb a (List.Mem.head _)
      have hb' := fun b hb' => hb b (List.Mem.tail a hb')
      have g2 := i2 (N3 + j) l y hl' hb' hy
      have sb := se_ab M l hb'
      rw [hl'] at sb
      have sy := RadMom.ab_add ratR ratO _ _ _ _ sb hy
      have aK : ab ratR ratO a (ratR.add (ratR.mul (cN ratR n) M) M) := RadMom.ab_le ratR ratO _ _ _ (TrunProd.ab_self _ p.1)
        (ratO.le_trans _ _ _ p.2 (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ c0 hM) (by
          generalize cN ratR n = c
          lib_ring)))
      have g4 := (i3 (N2 + j) (ratR.add (se l) y) a sy aK).1
      rw [show N3 + (N2 + j) = N2 + N3 + j by lib_nat] at g4
      rw [show N2 + (N3 + j) = N2 + N3 + j by lib_nat] at g2
      have u := h1 (N2 + N3 + j)
      generalize N2 + N3 + j = N at g2 g4 u ⊢
      have a1 := ex_nn N a p.1
      have a2 := ratO.le_trans _ _ _ (ex_mo N a M p.1 p.2) u
      have c1 := ratO.mul_nonneg _ _ a1 (to_sub ratR ratO _ _ g2)
      have c2 := ratO.mul_nonneg _ _ hη.1 (to_sub ratR ratO _ _ a2)
      show ratO.le (ratR.mul (ratR.mul (ex N a) (pe N l)) (ex N y)) (ratR.add (ex N (ratR.add (ratR.add a (se l)) y)) ε)
      have e4 : ratR.add (ratR.add a (se l)) y = ratR.add (ratR.add (se l) y) a := by lib_ring
      rw [e4]
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c1 c2) (to_sub ratR ratO _ _ g4)) hη.1) (Eq.symm ?_)
      show _ = ratR.add (ratR.add (ex N (ratR.add (ratR.add (se l) y) a)) ε) (ratR.neg (ratR.mul (ratR.mul (ex N a) (pe N l)) (ex N y)))
      have e5 : ε = ratR.add (ratR.mul (ratR.add ratR.one (ratR.add (ex N1 M) (ratR.add ratR.one ratR.one))) η) (ratR.mul (ratR.add ratR.one (ratR.add (ex N1 M) (ratR.add ratR.one ratR.one))) η) := by
        rw [e, h2]
      rw [e5]
      have e6 := e.symm
      rw [e6]
      show ratR.add (ratR.add (ratR.add _ (ratR.mul η (ratR.add (ratR.add (ex N1 M) (ratR.add ratR.one ratR.one)) (ratR.neg (ex N a))))) _) η = _
      generalize ex N (ratR.add (ratR.add (se l) y) a) = x1
      generalize ex N (ratR.add (se l) y) = x2
      generalize ex N a = x3
      generalize ex N y = x4
      generalize ex N1 M = x5
      generalize pe N l = x6
      lib_ring

end ExpBump
#print axioms ExpBump.o1
#print axioms ExpBump.pw0
#print axioms ExpBump.join
#print axioms ExpBump.fin
#print axioms ExpBump.ex0
#print axioms ExpBump.bump
#print axioms ExpBump.term
#print axioms ExpBump.se_ab
#print axioms ExpBump.many

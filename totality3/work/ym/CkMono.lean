/-
  ym/CkMono — T45, CL1-b3 (Band0, region of BandP, step 47m-15dr): **the mean of the function of a cell against the length of the grid**.
  a_k = ∫ ((1 + re)/2)^k is the mean of the function of the cell at one link.  In ym/CellLat the box and the doubled box have grids of G₁ and G₂ points in each direction and cells
  with the orders k and k₀.  The powers with the number of the links must cancel exactly, since a ratio near 1 to such a power is not bounded by a power of the coupling.
    mono    (k + 1)(k + 2)(k + 3) a_k² falls in k
    one     **G₂³ a_k ≤ G₁³ a_k₀ if k₀ ≤ k and (k₀ + 3) G₂² ≤ (k + 1) G₁²**
    all     the same to the power n
  The numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellRep
import ym.LinkMass
import ym.PolyLoss
import ym.FamLim
import ym.RingZ
import ym.StepPair

namespace CkMono

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert to_sub nn_add)
open GaussSum (sm)
open SliceGp (Un)
open SU2Char (cN)
open LinkIntegral (pwR)
open LinkMass (ck ck_s stp)
open YMChain (Pos)

theorem o1 : ratO.le ratR.zero ratR.one := RootLow.o1
theorem cn0 (n : Nat) : ratO.le ratR.zero (cN ratR n) := SU2CharExp.cN_nn ratR ratO o1 n
theorem cnp (n : Nat) : Pos ratR ratO (cN ratR (n + 1)) := SU2CharExp.pos_of_ge_one ratR ratO o1 HaarGenS.one_ne _ (Nat.succ_le_succ (Nat.zero_le n))

theorem pwm (x y : Q) (x0 : ratO.le ratR.zero x) (h : ratO.le x y) : ∀ n, ratO.le (pwR ratR x n) (pwR ratR y n) := fun n => by
  have k : ratO.le ratR.zero (pwR ratR x n) ∧ ratO.le (pwR ratR x n) (pwR ratR y n) := by
    induction n with
    | zero => exact ⟨o1, ratO.le_refl _⟩
    | succ n ih =>
      have y0 := ratO.le_trans _ _ _ x0 h
      have e : ∀ z : Q, pwR ratR z (n + 1) = ratR.mul (pwR ratR z n) z := fun z => by
        first
        | rfl
        | exact ratR.mul_comm _ _
      rw [e, e]
      refine ⟨ratO.mul_nonneg _ _ ih.1 x0, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ ih.2) y0) (ratO.mul_nonneg _ _ ih.1 (to_sub ratR ratO _ _ h))) ?_⟩
      generalize pwR ratR x n = a
      generalize pwR ratR y n = b
      lib_ring
  exact k.2

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (hx : ChiExp.Exa w l D)

/-- (k + 1)(k + 2)(k + 3) a_k² -/
def qk (k : Nat) : Q := ratR.mul (cN ratR (k + 3)) (ratR.mul (cN ratR (k + 2)) (ratR.mul (cN ratR (k + 1)) (ratR.mul (ck w l k) (ck w l k))))

theorem qk_nn (k : Nat) : ratO.le ratR.zero (qk w l k) := ratO.mul_nonneg _ _ (cn0 _) (ratO.mul_nonneg _ _ (cn0 _) (ratO.mul_nonneg _ _ (cn0 _) (TwistGap.sq0 ratR ratO _)))

include hx in
theorem mono_1 (k : Nat) (h : k + 1 ≤ D) : ratO.le (qk w l (k + 1)) (qk w l k) := by
  have r := ck_s w l D hx k h
  have e6 : cN ratR ((k + 1) * ((k + 3 + (k + 3)) * (k + 3 + (k + 3)))) = ratR.mul (cN ratR (k + 1)) (ratR.mul (ratR.add (cN ratR (k + 3)) (cN ratR (k + 3))) (ratR.add (cN ratR (k + 3)) (cN ratR (k + 3)))) := by
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2Char.cN_add ratR (k + 3) (k + 3)]
  refine stp (cN ratR (k + 1)) (cN ratR (k + 2)) (cN ratR (k + 3)) (cN ratR (k + 4)) (cN ratR (2 * k + 3)) (qk w l k) (ratR.mul (cN ratR 3) (cN ratR k)) (ck w l k) (ck w l (k + 1))
    ?_ (cn0 _) (qk_nn w l k) (ratO.mul_nonneg _ _ (cn0 3) (cn0 k)) ?_ r (ratO.le_refl _)
  · rw [← e6]
    refine SU2CharExp.pos_of_ge_one ratR ratO o1 HaarGenS.one_ne _ ?_
    have a : 1 ≤ k + 3 + (k + 3) := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (k + 2))) (Nat.le_add_right (k + 3) (k + 3))
    exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (Nat.mul_le_mul a a)
  · rw [← e6, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2Char.cN_add]
    exact congrArg (cN ratR) (by lib_nat)

include hx in
/-- **it falls** -/
theorem mono (k : Nat) : ∀ j, k + j ≤ D → ratO.le (qk w l (k + j)) (qk w l k)
  | 0, _ => ratO.le_refl _
  | j + 1, h => ratO.le_trans _ _ _ (mono_1 w l D hx (k + j) h) (mono k j (Nat.le_trans (Nat.le_succ _) h))

/-- numbers: from the squares -/
theorem nums (p1 p2 p3 q1 q2 q3 ca c0 g1 g2 : Q) (P : Pos ratR ratO p3) (a1 : ratO.le ratR.zero p1) (a12 : ratO.le p1 p2) (a23 : ratO.le p2 p3)
    (b1 : ratO.le ratR.zero q1) (b12 : ratO.le q1 q2) (b23 : ratO.le q2 q3) (h : ratO.le (ratR.mul q3 (ratR.mul q2 (ratR.mul q1 (ratR.mul ca ca)))) (ratR.mul p3 (ratR.mul p2 (ratR.mul p1 (ratR.mul c0 c0)))))
    (g : ratO.le (ratR.mul p3 (ratR.mul g2 g2)) (ratR.mul q1 (ratR.mul g1 g1))) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul g2 (ratR.mul g2 g2)) ca) (ratR.mul (ratR.mul g2 (ratR.mul g2 g2)) ca)) (ratR.mul (ratR.mul (ratR.mul g1 (ratR.mul g1 g1)) c0) (ratR.mul (ratR.mul g1 (ratR.mul g1 g1)) c0)) := by
  have s := TwistGap.sq0 ratR ratO
  have m3 : ∀ a b : Q, ratO.le ratR.zero a → ratO.le a b → ratO.le (ratR.mul a (ratR.mul a a)) (ratR.mul b (ratR.mul b b)) := fun a b a0 ab => by
    have d := to_sub ratR ratO _ _ ab
    have b0 := ratO.le_trans _ _ _ a0 ab
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ d (nn_add ratR ratO _ _ (s b) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 b0) (s a)))) ?_
    lib_ring
  have G := m3 _ _ (ratO.mul_nonneg _ _ P.1 (s g2)) g
  have q20 := ratO.le_trans _ _ _ b1 b12
  have p20 := ratO.le_trans _ _ _ a1 a12
  -- the three factors against one
  have Q1 : ratO.le (ratR.mul q1 (ratR.mul q1 q1)) (ratR.mul q3 (ratR.mul q2 q1)) := by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ b1 (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ q20 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b23) (to_sub ratR ratO _ _ b12))) (ratO.mul_nonneg _ _ b1 (to_sub ratR ratO _ _ b12)))) ?_
    lib_ring
  have P1 : ratO.le (ratR.mul p3 (ratR.mul p2 p1)) (ratR.mul p3 (ratR.mul p3 p3)) := by
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ P.1 (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ P.1 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a23) (to_sub ratR ratO _ _ a12))) (ratO.mul_nonneg _ _ a1 (to_sub ratR ratO _ _ a23)))) ?_
    lib_ring
  have PP : Pos ratR ratO (ratR.mul p3 (ratR.mul p3 p3)) := B2Box.pos_mul ratR ratO _ _ P (B2Box.pos_mul ratR ratO _ _ P P)
  refine R2a7Skip.cancel ratR ratO _ _ _ PP ?_
  have g6 : ratO.le ratR.zero (ratR.mul (ratR.mul g1 (ratR.mul g1 g1)) (ratR.mul g1 (ratR.mul g1 g1))) := s _
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ (s ca) (to_sub ratR ratO _ _ G)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ g6 (s ca)) (to_sub ratR ratO _ _ Q1)))
    (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ g6 (to_sub ratR ratO _ _ h)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ g6 (s c0)) (to_sub ratR ratO _ _ P1)))) ?_
  ring_z

include hx in
/-- **one link** -/
theorem one (w0 : ∀ u, ratO.le ratR.zero (w u)) (k0 j g1 g2 : Nat) (h : k0 + j ≤ D) (hg : (k0 + 3) * (g2 * g2) ≤ (k0 + j + 1) * (g1 * g1)) :
    ratO.le (ratR.mul (ratR.mul (cN ratR g2) (ratR.mul (cN ratR g2) (cN ratR g2))) (ck w l (k0 + j))) (ratR.mul (ratR.mul (cN ratR g1) (ratR.mul (cN ratR g1) (cN ratR g1))) (ck w l k0)) := by
  have cm : ∀ a b, a ≤ b → ratO.le (cN ratR a) (cN ratR b) := fun a b h => CellRep.cn_mo a b h
  have c0 : ratO.le ratR.zero (ck w l k0) := CubeMono.I_nn ratR ratO w l w0 _ (fun u => PolyCut.pw_nn ratR ratO o1 _ (ratO.mul_nonneg _ _ StepPair.hf_nn (TrunStep.wb u.1 u.2).1) k0)
  have g : ratO.le (ratR.mul (cN ratR (k0 + 3)) (ratR.mul (cN ratR g2) (cN ratR g2))) (ratR.mul (cN ratR (k0 + j + 1)) (ratR.mul (cN ratR g1) (cN ratR g1))) := by
    rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
    exact cm _ _ hg
  refine PolyLoss.rtQ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cn0 _) (ratO.mul_nonneg _ _ (cn0 _) (cn0 _))) c0) ?_
  exact nums (cN ratR (k0 + 1)) (cN ratR (k0 + 2)) (cN ratR (k0 + 3)) (cN ratR (k0 + j + 1)) (cN ratR (k0 + j + 2)) (cN ratR (k0 + j + 3)) _ _ _ _ (cnp _) (cn0 _) (cm _ _ (Nat.le_succ _)) (cm _ _ (Nat.le_succ _))
    (cn0 _) (cm _ _ (Nat.le_succ _)) (cm _ _ (Nat.le_succ _)) (mono w l D hx k0 j h) g

include hx in
/-- **all links** -/
theorem all (w0 : ∀ u, ratO.le ratR.zero (w u)) (k0 j g1 g2 : Nat) (h : k0 + j ≤ D) (hg : (k0 + 3) * (g2 * g2) ≤ (k0 + j + 1) * (g1 * g1)) (n : Nat) :
    ratO.le (ratR.mul (pwR ratR (ratR.mul (cN ratR g2) (ratR.mul (cN ratR g2) (cN ratR g2))) n) (pwR ratR (ck w l (k0 + j)) n)) (ratR.mul (pwR ratR (ratR.mul (cN ratR g1) (ratR.mul (cN ratR g1) (cN ratR g1))) n) (pwR ratR (ck w l k0) n)) := by
  rw [← FamLim.pw_mulR, ← FamLim.pw_mulR]
  have c1 : ratO.le ratR.zero (ck w l (k0 + j)) := CubeMono.I_nn ratR ratO w l w0 _ (fun u => PolyCut.pw_nn ratR ratO o1 _ (ratO.mul_nonneg _ _ StepPair.hf_nn (TrunStep.wb u.1 u.2).1) (k0 + j))
  exact pwm _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (cn0 _) (ratO.mul_nonneg _ _ (cn0 _) (cn0 _))) c1) (one w l D hx w0 k0 j g1 g2 h hg) n
end

end CkMono
#print axioms CkMono.o1
#print axioms CkMono.cn0
#print axioms CkMono.cnp
#print axioms CkMono.qk_nn
#print axioms CkMono.mono_1
#print axioms CkMono.mono
#print axioms CkMono.nums
#print axioms CkMono.one
#print axioms CkMono.all
#print axioms CkMono.pwm

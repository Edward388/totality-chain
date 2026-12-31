/-
  ym/CstPow — T45, CL1-b3 (Band0, region of BandP, step 47m-15fq): **the constant of the loss is at most a power of E**.
    cn_pw sz_pw   powers of natural numbers and the numbers of classes, as powers of rational numbers
    mu_e          1 ≤ E⁴ μ for μ = y^223 z⁴
    kd ka up      the constants of the two determinants
    main          **Kt (2K)² (2 U) ≤ C E^s Ka²** with C and s depending on p only
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PwBd
import ym.WPick
import ym.LatShift

namespace CstPow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open SU2Char (cN)
open LinkIntegral (pwR)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)
open PeakSum (cn)
open OneRat (cm)
open MonNum (m m_mul nn mono)
open YMChain (Pos)
open PwBd (Pb)
open BoxTwo (Ka)
open BoxAny (Kd)
open PivRan (Kc)

theorem c1e : cN ratR 1 = ratR.one := by decide

theorem cn_pw (a : Nat) : ∀ n, cN ratR (a ^ n) = pwR ratR (cN ratR a) n
  | 0 => c1e
  | n + 1 => by
    show cN ratR (a ^ n * a) = ratR.mul (pwR ratR (cN ratR a) n) (cN ratR a)
    rw [cm, cn_pw a n]

theorem pr_c (M : Nat) : ∀ a b, cN ratR (GridKey.pr M a b) = ratR.add (ratR.mul (cN ratR a) (cN ratR M)) (cN ratR b)
  | 0, b => by
    show cN ratR b = ratR.add (ratR.mul ratR.zero (cN ratR M)) (cN ratR b)
    generalize cN ratR b = x
    generalize cN ratR M = y
    lib_ring
  | a + 1, b => by
    show cN ratR (M + GridKey.pr M a b) = _
    rw [SU2Char.cN_add ratR M, pr_c M a b, SU2Char.cN_add ratR a 1, c1e]
    generalize cN ratR b = x
    generalize cN ratR M = y
    generalize cN ratR a = z
    lib_ring

theorem sz_pw (M : Nat) : ∀ n, cN ratR (GridKey.sz M n) = pwR ratR (cN ratR M) n
  | 0 => c1e
  | n + 1 => by
    show cN ratR (GridKey.pr M (GridKey.sz M n) 0) = ratR.mul (pwR ratR (cN ratR M) n) (cN ratR M)
    rw [pr_c, sz_pw M n]
    show ratR.add _ ratR.zero = _
    generalize ratR.mul (pwR ratR (cN ratR M) n) (cN ratR M) = x
    lib_ring

/-- the data -/
structure Dt where
  W : Nat
  E : Nat
  v : Nat
  y : Q
  z : Q

def mu (d : Dt) : Q := m d.y d.z 223 4
def ee (d : Dt) : Q := cN ratR d.E

/-- the conditions -/
def Hd (d : Dt) : Prop := (1 ≤ d.W ∧ d.W ≤ d.E) ∧ ratR.mul (cN ratR d.E) (m d.y d.z 60 1) = ratR.one ∧ (ratO.le ratR.zero d.y ∧ ratO.le ratR.zero d.z ∧ ratO.le d.z ratR.one) ∧
  ratO.le (ratR.mul (cN ratR 65536) d.y) ratR.one ∧ ratO.le (ratR.mul (cN ratR (d.v + d.v)) d.y) ratR.one

theorem he (d : Dt) (h : Hd d) : ratO.le ratR.one (ee d) := RatPick.one_c (Nat.le_trans h.1.1 h.1.2)

theorem mu_e (d : Dt) (h : Hd d) : ratO.le ratR.one (ratR.mul (cN ratR (d.E ^ 4)) (mu d)) := by
  obtain ⟨_, hz, ⟨y0, z0, z1⟩, yb, _⟩ := h
  have e := WidNum.e_pw d.E d.y d.z hz 4
  change ratR.mul (cN ratR (d.E ^ 4)) (m d.y d.z 240 4) = ratR.one at e
  have k := mono d.y d.z y0 z0 z1 (ErrNum.y4 d.y y0 yb) 223 4 17 0
  change ratO.le (m d.y d.z 240 4) (m d.y d.z 223 4) at k
  rw [← e]
  exact mm _ _ _ _ (cn _) (nn d.y d.z y0 z0 223 4) (ratO.le_refl _) k

theorem mu_0 (d : Dt) (h : Hd d) : ratO.le ratR.zero (mu d) := nn d.y d.z h.2.2.1.1 h.2.2.1.2.1 223 4

theorem mu_1 (d : Dt) (h : Hd d) : ratO.le (mu d) ratR.one := by
  obtain ⟨_, hz, ⟨y0, z0, z1⟩, yb, _⟩ := h
  have k := mono d.y d.z y0 z0 z1 (ErrNum.y4 d.y y0 yb) 0 0 223 4
  change ratO.le (m d.y d.z 223 4) (m d.y d.z 0 0) at k
  rw [show m d.y d.z 0 0 = ratR.one from by
    show ratR.mul ratR.one ratR.one = ratR.one
    lib_ring] at k
  exact k

theorem mu_p (d : Dt) (h : Hd d) : Pos ratR ratO (mu d) := by
  refine LatShift.pos_r _ _ (cn (d.E ^ 4)) (ratO.le_trans _ _ _ (mu_e d h) (R2aAbs.leq ratR ratO _ _ ?_))
  generalize cN ratR (d.E ^ 4) = x
  generalize mu d = u
  lib_ring

theorem pbN (f : Dt → Nat) (g : Dt → Q) (hg : Pb Hd ee g) (h : ∀ d, Hd d → ratO.le (cN ratR (f d)) (g d)) : Pb Hd ee (fun d => cN ratR (f d)) :=
  PwBd.le Hd ee _ g hg (fun d hd => ⟨cn _, h d hd⟩)

theorem bE (n : Nat) : Pb Hd ee (fun d => cN ratR (d.E ^ n)) :=
  pbN _ _ (PwBd.pw Hd ee he _ (PwBd.self Hd ee he) n) (fun d _ => R2aAbs.leq ratR ratO _ _ (cn_pw d.E n))

theorem bW (n : Nat) : Pb Hd ee (fun d => cN ratR (d.W ^ n)) :=
  pbN _ _ (bE n) (fun d h => RatPick.cmo (LamPick.pw_mono _ _ h.1.2 n))

theorem bm : Pb Hd ee mu := PwBd.le Hd ee _ _ (PwBd.cst Hd ee he ratR.one o1) (fun d h => ⟨mu_0 d h, mu_1 d h⟩)

theorem bi : Pb Hd ee (fun d => invQ (mu d)) := by
  refine PwBd.le Hd ee _ _ (bE 4) (fun d h => ?_)
  have p := mu_p d h
  have e : ratR.mul (mu d) (invQ (mu d)) = ratR.one := mul_invQ _ p.2
  have k := mu_e d h
  have i0 : ratO.le ratR.zero (invQ (mu d)) := by
    refine LatPow.cnl (mu d) _ _ p ?_
    rw [e]
    exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by
      generalize mu d = u
      lib_ring)) o1
  refine ⟨i0, LatPow.cnl (mu d) _ _ p ?_⟩
  rw [e]
  refine ratO.le_trans _ _ _ k (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _))

/-- the factor of the sites -/
theorem bs (d : Dt) (h : Hd d) : ratO.le (PivGau.pc (ratR.add ratR.one (ratR.mul (mu d) (ratR.mul (cN ratR (d.v + d.v)) (cN ratR (d.v + d.v))))) (d.v + d.v)) (ratR.add ratR.one ratR.one) := by
  have hm := mu_0 d h
  obtain ⟨_, hz, ⟨y0, z0, z1⟩, yb, hv⟩ := h
  have ε0 : ratO.le ratR.zero (ratR.mul (mu d) (ratR.mul (cN ratR (d.v + d.v)) (cN ratR (d.v + d.v)))) := mn hm (mn (cn _) (cn _))
  have c := cn (d.v + d.v)
  have key : ratO.le (ratR.add (ratR.mul (cN ratR (d.v + d.v)) (ratR.mul (mu d) (ratR.mul (cN ratR (d.v + d.v)) (cN ratR (d.v + d.v))))) (ratR.mul (cN ratR (d.v + d.v)) (ratR.mul (mu d) (ratR.mul (cN ratR (d.v + d.v)) (cN ratR (d.v + d.v)))))) ratR.one := by
    have q := nn d.y d.z y0 z0
    have p := ErrNum.pay d.y d.z y0 z0 yb 2 (by decide) 219 4
    have k := mono d.y d.z y0 z0 z1 (ErrNum.y4 d.y y0 yb) 0 0 219 4
    change ratO.le (m d.y d.z 219 4) (m d.y d.z 0 0) at k
    rw [show m d.y d.z 0 0 = ratR.one from by
      show ratR.mul ratR.one ratR.one = ratR.one
      lib_ring] at k
    change ratO.le (ratR.mul (cN ratR 2) (m d.y d.z 220 4)) (m d.y d.z 219 4) at p
    rw [StpPick.c2e] at p
    have e : mu d = ratR.mul (m d.y d.z 220 4) (ratR.mul d.y (ratR.mul d.y d.y)) := by
      have a := m_mul d.y d.z 220 4 3 0
      change ratR.mul (m d.y d.z 220 4) (m d.y d.z 3 0) = mu d at a
      rw [← a]
      refine congrArg (ratR.mul (m d.y d.z 220 4)) ?_
      show ratR.mul (ratR.mul (ratR.mul (ratR.mul ratR.one d.y) d.y) d.y) ratR.one = _
      generalize d.y = y
      lib_ring
    rw [e]
    have cy := mn c y0
    have c2 := mm _ _ _ _ cy (ratO.le_trans _ _ _ cy hv) hv hv
    have c3 := mm _ _ _ _ (mn cy cy) (ratO.le_trans _ _ _ cy hv) c2 hv
    have q' := q 220 4
    have pk := ratO.le_trans _ _ _ p k
    generalize m d.y d.z 220 4 = x at q' pk ⊢
    generalize cN ratR (d.v + d.v) = a at c3 ⊢
    generalize d.y = y at c3 ⊢
    refine of_cert ratR ratO _ _ _ (an (mn (an q' q') (sb c3)) (sb pk)) ?_
    lib_ring
  have a := RatPow.bern _ ε0 (d.v + d.v) key
  rw [← GauAny.pc_pw] at a
  refine ratO.le_trans _ _ _ a (of_cert ratR ratO _ _ _ (sb key) ?_)
  generalize ratR.mul (cN ratR (d.v + d.v)) (ratR.mul (mu d) (ratR.mul (cN ratR (d.v + d.v)) (cN ratR (d.v + d.v)))) = x
  lib_ring

theorem bKc : ratO.le ratR.zero Kc := PivRan.kc_nn

theorem t0 : ratO.le ratR.zero OpHodge.t2 := an o1 o1

theorem kd (p : Nat) : Pb Hd ee (fun d => Kd p d.v (mu d) (cN ratR (d.E ^ 4))) := by
  have K := fun (c : Q) c0 => PwBd.cst Hd ee he c c0
  have M := fun f g => PwBd.mul Hd ee f g
  have A := fun f g => PwBd.add Hd ee he f g
  have T := K _ t0
  have T' := K _ (show ratO.le ratR.zero RootLow.t2 from an o1 o1)
  have F := K (GaussLoss.fo ratR) (ModeRat.fo_p).1
  have hKs : Pb Hd ee (fun d => BoxAny.Ks p (cN ratR (d.E ^ 4))) :=
    M _ _ F (M _ _ F (M _ _ (M _ _ (K _ (ModeRat.k2_nn p)) (A _ _ (K _ o1) (bE 4))) (M _ _ (K _ (ModeRat.k2_nn p)) (A _ _ (K _ o1) (bE 4)))))
  have hKg : Pb Hd ee (fun d => GaugeLow.Kg 4 (mu d)) :=
    M _ _ T' (A _ _ (K _ o1) (M _ _ T' (M _ _ (M _ _ (K _ (cn 4)) (M _ _ T T)) bi)))
  have hCr : Pb Hd ee (fun d => RootUp.Cr 4 (mu d)) := A _ _ (M _ _ (K _ (cn 4)) (M _ _ T T)) bm
  have hS : Pb Hd ee (fun d => PivGau.pc (ratR.add ratR.one (ratR.mul (mu d) (ratR.mul (cN ratR (d.v + d.v)) (cN ratR (d.v + d.v))))) (d.v + d.v)) :=
    PwBd.le Hd ee _ _ (K _ (an o1 o1)) (fun d h => ⟨PivGau.pr_nn _ (fun _ => an o1 (mn (mu_0 d h) (mn (cn _) (cn _)))) _, bs d h⟩)
  exact M _ _ (M _ _ (PwBd.pc Hd ee he _ hCr 2) hS) (M _ _ hKs (PwBd.pc Hd ee he _ hKg 2))

theorem ka (p : Nat) : Pb Hd ee (fun d => Ka p (mu d)) :=
  PwBd.mul Hd ee _ _ (PwBd.pc Hd ee he _ (PwBd.mul Hd ee _ _ bm bm) 2) (PwBd.cst Hd ee he _ (mn (ModeRat.k1_nn p) (ModeRat.k1_nn p)))

/-- the constant -/
def Ct (p : Nat) (d : Dt) : Q :=
  ratR.mul LatShift.Kt (ratR.mul (ratR.mul (ratR.add (cN ratR (GridKey.sz (GridKey.sz (d.E ^ 4 * d.W ^ 13 + d.E ^ 4 * d.W ^ 13 + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (d.E ^ 4 * d.W ^ 13 + d.E ^ 4 * d.W ^ 13 + 1) 4) 4))) (ratR.add (cN ratR (GridKey.sz (GridKey.sz (d.E ^ 4 * d.W ^ 13 + d.E ^ 4 * d.W ^ 13 + 1) 4) 4)) (cN ratR (GridKey.sz (GridKey.sz (d.E ^ 4 * d.W ^ 13 + d.E ^ 4 * d.W ^ 13 + 1) 4) 4)))) (ratR.mul (LatShift.Uu d.W (Kd p d.v (mu d) (cN ratR (d.E ^ 4))) (Ka p (mu d)) (ratR.add Kc (mu d))) (ratR.add ratR.one ratR.one)))

theorem kt0 : ratO.le ratR.zero LatShift.Kt := by
  have t0 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := an o1 o1
  have s0 := LatExp.s16_0
  exact mn (mn t0 (mn t0 (mn t0 (mn t0 t0)))) (mn (mn (mn t0 t0) t0) (mn (mn (mn t0 (mn s0 s0)) (mn t0 (mn s0 s0))) (mn (mn t0 t0) s0)))

theorem bct (p : Nat) : Pb Hd ee (Ct p) := by
  have K := fun (c : Q) c0 => PwBd.cst Hd ee he c c0
  have M := fun f g => PwBd.mul Hd ee f g
  have A := fun f g => PwBd.add Hd ee he f g
  have T := K _ (an o1 o1)
  have h1 : Pb Hd ee (fun d => cN ratR (d.E ^ 4 * d.W ^ 13 + d.E ^ 4 * d.W ^ 13 + 1)) :=
    pbN _ _ (A _ _ (A _ _ (M _ _ (bE 4) (bW 13)) (M _ _ (bE 4) (bW 13))) (K _ o1)) (fun d _ => R2aAbs.leq ratR ratO _ _ (by
      rw [SU2Char.cN_add ratR (d.E ^ 4 * d.W ^ 13 + d.E ^ 4 * d.W ^ 13) 1, SU2Char.cN_add ratR (d.E ^ 4 * d.W ^ 13), c1e, cm]))
  have hk : Pb Hd ee (fun d => cN ratR (GridKey.sz (GridKey.sz (d.E ^ 4 * d.W ^ 13 + d.E ^ 4 * d.W ^ 13 + 1) 4) 4)) :=
    pbN _ _ (PwBd.pw Hd ee he _ (PwBd.pw Hd ee he _ h1 4) 4) (fun d _ => R2aAbs.leq ratR ratO _ _ (by rw [sz_pw, sz_pw]))
  have hK := A _ _ hk hk
  have hkk := A _ _ (K _ bKc) bm
  have hu := A _ _ (K _ o1) (M _ _ (M _ _ (bW 27) T) (M _ _ (M _ _ (kd p) (A _ _ (kd p) (ka p))) (M _ _ hkk hkk)))
  exact M _ _ (K _ kt0) (M _ _ (M _ _ hK hK) (M _ _ hu T))

theorem k1_1 (p : Nat) : ratO.le ratR.one (ModeRat.k1 p) := by
  have g : ∀ n, ratO.le ratR.one (TwGroup.pw ratR (cN ratR 3) n) := fun n => by
    induction n with
    | zero => exact ratO.le_refl _
    | succ n ih =>
      show ratO.le ratR.one (ratR.mul (TwGroup.pw ratR (cN ratR 3) n) (cN ratR 3))
      have a := mm _ _ _ _ o1 (cn 3) ih (RatPick.one_c (by decide : 1 ≤ 3))
      rw [ratR.one_mul] at a
      exact a
  exact g _

theorem ka_1 (p : Nat) (d : Dt) (h : Hd d) : ratO.le ratR.one (ratR.mul (ratR.mul (ratR.mul (cN ratR (d.E ^ 4)) (cN ratR (d.E ^ 4))) (ratR.mul (cN ratR (d.E ^ 4)) (cN ratR (d.E ^ 4)))) (Ka p (mu d))) := by
  have a := mu_e d h
  have k := k1_1 p
  have a0 := ratO.le_trans _ _ _ o1 a
  have k0 := ratO.le_trans _ _ _ o1 k
  have a2 := mm _ _ _ _ o1 a0 a a
  have a4 := mm _ _ _ _ (mn o1 o1) (mn a0 a0) a2 a2
  have k2 := mm _ _ _ _ o1 k0 k k
  have f := mm _ _ _ _ (mn (mn o1 o1) (mn o1 o1)) (mn k0 k0) a4 k2
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ f (R2aAbs.leq ratR ratO _ _ ?_))
  · lib_ring
  · show _ = ratR.mul _ (ratR.mul (ratR.mul (ratR.mul (mu d) (mu d)) (ratR.mul (ratR.mul (mu d) (mu d)) ratR.one)) (ratR.mul (ModeRat.k1 p) (ModeRat.k1 p)))
    generalize cN ratR (d.E ^ 4) = x
    generalize mu d = u
    generalize ModeRat.k1 p = w
    lib_ring

/-- **the constant of the loss is at most a power of E** -/
theorem main (p : Nat) : ∃ (C : Q) (s : Nat), ratO.le ratR.zero C ∧ ∀ d, Hd d → ratO.le (Ct p d) (ratR.mul (ratR.mul C (pwR ratR (cN ratR d.E) s)) (ratR.mul (Ka p (mu d)) (Ka p (mu d)))) := by
  have w := PwBd.mul Hd ee _ _ (PwBd.mul Hd ee _ _ (bE 4) (bE 4)) (PwBd.mul Hd ee _ _ (bE 4) (bE 4))
  obtain ⟨C, s, C0, h1⟩ := PwBd.mul Hd ee _ _ (bct p) (PwBd.mul Hd ee _ _ w w)
  obtain ⟨_, _, _, h2⟩ := bct p
  obtain ⟨_, _, _, h3⟩ := ka p
  refine ⟨C, s, C0, fun d h => ?_⟩
  have a := ka_1 p d h
  have b := (h1 d h).2
  have c0 := (h2 d h).1
  have k0 := (h3 d h).1
  have a2 := mm _ _ _ _ o1 (ratO.le_trans _ _ _ o1 a) a a
  change ratO.le (ratR.mul (Ct p d) (ratR.mul (ratR.mul (ratR.mul (cN ratR (d.E ^ 4)) (cN ratR (d.E ^ 4))) (ratR.mul (cN ratR (d.E ^ 4)) (cN ratR (d.E ^ 4)))) (ratR.mul (ratR.mul (cN ratR (d.E ^ 4)) (cN ratR (d.E ^ 4))) (ratR.mul (cN ratR (d.E ^ 4)) (cN ratR (d.E ^ 4)))))) (ratR.mul C (pwR ratR (cN ratR d.E) s)) at b
  change ratO.le ratR.zero (Ka p (mu d)) at k0
  generalize ratR.mul (ratR.mul (cN ratR (d.E ^ 4)) (cN ratR (d.E ^ 4))) (ratR.mul (cN ratR (d.E ^ 4)) (cN ratR (d.E ^ 4))) = x at a2 b
  generalize ratR.mul C (pwR ratR (cN ratR d.E) s) = g at b ⊢
  generalize Ka p (mu d) = k at a2 k0 ⊢
  generalize Ct p d = t at b c0 ⊢
  refine of_cert ratR ratO _ _ _ (an (mn c0 (sb a2)) (mn (mn k0 k0) (sb b))) ?_
  lib_ring

end CstPow
#print axioms CstPow.c1e
#print axioms CstPow.cn_pw
#print axioms CstPow.pr_c
#print axioms CstPow.sz_pw
#print axioms CstPow.he
#print axioms CstPow.mu_e
#print axioms CstPow.mu_0
#print axioms CstPow.mu_1
#print axioms CstPow.mu_p
#print axioms CstPow.pbN
#print axioms CstPow.bE
#print axioms CstPow.bW
#print axioms CstPow.bm
#print axioms CstPow.bi
#print axioms CstPow.bs
#print axioms CstPow.bKc
#print axioms CstPow.t0
#print axioms CstPow.kd
#print axioms CstPow.ka
#print axioms CstPow.kt0
#print axioms CstPow.bct
#print axioms CstPow.k1_1
#print axioms CstPow.ka_1
#print axioms CstPow.main

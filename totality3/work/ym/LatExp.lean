/-
  ym/LatExp — T45, CL1-b3 (Band0, region of BandP, step 47m-15fl): **the constants in the exponents cancel**.
    cp_b    the products of the error factors are at most 2
    ex2     e₂ ≤ 16
    q_b     the factor of the box: Q ≤ 512 ex(d) ex(p) if the exponent is d + p, up to a number ≤ 2
    m_b     ex(p) ex(p) ex(d') ≤ 36 ex(K₂) if p + p + d' = K₂ + 1
    fin     so for the means Z, Z' without the constants: Z² a ≤ C Z'
    nP2     the box with the time doubled has twice as many plaquettes
    b_two   and b₂ + 1 = 2 b links outside the trees
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LatPow
import ym.LinkNum

namespace LatExp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open YMChain (Pos)
open SU2Char (cN)
open LinkIntegral (pwR)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm)
open ExpGain (ex ex_nn)
open TreeExp (T4 cp)
open ActUp (Qa)
open TreeAll
open AxOne hiding ex
open BoxPlq (PL lb lx lp D6)
open BoxAt (nB)
open BoxLow (nP)
open LatPow (cnl pp_mul)

theorem cp_pw (ε : Q) : ∀ n, cp ε n = pwR ratR (ratR.add ratR.one (ratR.add ε ε)) n
  | 0 => rfl
  | n + 1 => by
    show ratR.mul (ratR.add ratR.one (ratR.add ε ε)) (cp ε n) = ratR.mul (pwR ratR (ratR.add ratR.one (ratR.add ε ε)) n) (ratR.add ratR.one (ratR.add ε ε))
    rw [cp_pw ε n, ratR.mul_comm]

theorem cp_b (ε : Q) (hε : ratO.le ratR.zero ε) (n : Nat) (h : ratO.le (ratR.mul (cN ratR 4) (ratR.mul (cN ratR n) ε)) ratR.one) : ratO.le (cp ε n) (ratR.add ratR.one ratR.one) := by
  rw [cp_pw]
  have e : ratR.add (ratR.mul (cN ratR n) (ratR.add ε ε)) (ratR.mul (cN ratR n) (ratR.add ε ε)) = ratR.mul (cN ratR 4) (ratR.mul (cN ratR n) ε) := by
    rw [ErrNum.c4e]
    generalize cN ratR n = k
    lib_ring
  have b := RatPow.bern (ratR.add ε ε) (an hε hε) n (by
    rw [e]
    exact h)
  rw [e] at b
  exact ratO.le_trans _ _ _ b (of_cert ratR ratO _ _ _ (sb h) (by
    generalize ratR.mul (cN ratR 4) (ratR.mul (cN ratR n) ε) = x
    lib_ring))

/-- the number 16 -/
def s16 : Q := ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))

theorem s16_1 : ratO.le ratR.one s16 := by
  refine of_cert ratR ratO _ _ _ (an (an (an o1 o1) (an o1 o1)) (an (an (an o1 o1) (an o1 o1)) (an (an (an o1 o1) (an o1 o1)) (an o1 (an o1 o1))))) ?_
  unfold s16
  lib_ring

theorem s16_0 : ratO.le ratR.zero s16 := ratO.le_trans _ _ _ o1 s16_1

theorem ex_1 (N : Nat) (x : Q) (x0 : ratO.le ratR.zero x) : ratO.le ratR.one (ex N x) := ActLim.ex_one_le _ x0 N

theorem ex2 (N : Nat) : ratO.le (ex N (ratR.add ratR.one ratR.one)) s16 := by
  obtain ⟨a, a0⟩ := RatPick.inv 2 (by decide)
  rw [StpPick.c2e] at a a0
  generalize invQ (ratR.add ratR.one ratR.one) = i at a a0
  have i2 : ratR.add i i = ratR.one := by
    rw [← a]
    lib_ring
  have i1 : ratO.le i ratR.one := of_cert ratR ratO _ _ _ a0 (by
    rw [← i2]
    lib_ring)
  have g := TreeExp.geo i a0 i1 N
  have e : ratO.le (ex N i) (ratR.add ratR.one ratR.one) := by
    generalize ex N i = x at g
    refine of_cert ratR ratO _ _ _ (an (sb g) (sb g)) ?_
    refine Eq.trans (b := ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.add i i))) x))) (by
      rw [i2]
      lib_ring) (by lib_ring)
  have e0 := ex_nn N i a0
  have f := TrunStep.ex_low N i i a0 a0
  rw [i2] at f
  have f1 := ratO.le_trans _ _ _ f (mm _ _ _ _ e0 (an o1 o1) e e)
  have k := TrunStep.ex_low N ratR.one ratR.one o1 o1
  exact ratO.le_trans _ _ _ k (mm _ _ _ _ (ex_nn N _ o1) (mn (an o1 o1) (an o1 o1)) f1 f1)

set_option maxHeartbeats 2000000 in
/-- **the factor of the box** -/
theorem q_b (ε : Q) (hε : ratO.le ratR.zero ε) (n M N : Nat) (h : ratO.le (ratR.mul (cN ratR 4) (ratR.mul (cN ratR (n * (M + 1) + 1)) ε)) ratR.one) (d p er : Q) (d0 : ratO.le ratR.zero d) (p0 : ratO.le ratR.zero p) (e0 : ratO.le ratR.zero er) (e2 : ratO.le er (ratR.add ratR.one ratR.one)) :
    ratO.le (Qa ε n M N (ratR.add (ratR.add d p) er) ratR.one) (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul s16 s16)) (ratR.mul (ex (N + 1) d) (ex (N + 1) p))) := by
  have a := cp_b ε hε _ h
  have t0 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := an o1 o1
  have b1 := TrunStep.ex_mo (N + 1) (ratR.add (ratR.add d p) er) (ratR.add (ratR.add d p) (ratR.add ratR.one ratR.one)) (an (an d0 p0) e0) (of_cert ratR ratO _ _ _ (sb e2) (by lib_ring))
  have b2 := TrunStep.ex_low (N + 1) (ratR.add d p) (ratR.add ratR.one ratR.one) (an d0 p0) t0
  have b3 := TrunStep.ex_low (N + 1) d p d0 p0
  have b4 := ex2 (N + 1)
  have x0 := ex_nn (N + 1) _ d0
  have x1 := ex_nn (N + 1) _ p0
  have x2 := ex_nn (N + 1) _ t0
  have x3 := ex_nn (N + 1) _ (an d0 p0)
  have b5 := ratO.le_trans _ _ _ b1 (ratO.le_trans _ _ _ b2 (mm _ _ _ _ x3 s16_0 b3 b4))
  have x4 := ex_nn (N + 1) _ (an (an d0 p0) e0)
  have c := mm _ _ _ _ (TreeExp.cp_nn ε hε (n * (M + 1) + 1)) (mn (mn (mn x0 x1) s16_0) s16_0) a (mm _ _ _ _ x4 s16_0 b5 b4)
  unfold Qa
  refine ratO.le_trans _ _ _ c (R2aAbs.leq ratR ratO _ _ ?_)
  generalize s16 = s
  generalize ex (N + 1) d = a1
  generalize ex (N + 1) p = a2
  lib_ring

/-- **the exponents of the doubled box** -/
theorem m_b (B ε : Q) (hε : ratO.le ratR.zero ε) (ε1 : ratO.le (ratR.add ε ε) ratR.one) (N : Nat) (P : T4 B ε N) (p d' K2 : Q) (p0 : ratO.le ratR.zero p) (d0 : ratO.le ratR.zero d') (k0 : ratO.le ratR.zero K2) (e : ratR.add (ratR.add p p) d' = ratR.add K2 ratR.one) (hB : ratO.le (ratR.add K2 ratR.one) B) :
    ratO.le (ratR.mul (ratR.mul (ex N p) (ex N p)) (ex N d')) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) s16) (ex N K2)) := by
  have z : ratO.le (ratR.add p p) B := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ d0 (by
    rw [← e]
    lib_ring)) hB
  have z1 : ratO.le p B := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ p0 (by lib_ring)) z
  have z2 : ratO.le d' B := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (an p0 p0) (by
    rw [← e]
    lib_ring)) hB
  have B0 := ratO.le_trans _ _ _ p0 z1
  have t0 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := an o1 o1
  have a1 := P p p (ratR.add p p) ratR.zero ⟨p0, z1⟩ ⟨p0, z1⟩ ⟨an p0 p0, z⟩ ⟨ratO.le_refl _, B0⟩ (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  have a2 := P (ratR.add p p) d' (ratR.add K2 ratR.one) ratR.zero ⟨an p0 p0, z⟩ ⟨d0, z2⟩ ⟨an k0 o1, hB⟩ ⟨ratO.le_refl _, B0⟩ (R2aAbs.leq ratR ratO _ _ (by
    rw [e]
    lib_ring))
  rw [TreeExp.ex0] at a1 a2
  have ct : ratO.le (ratR.add ratR.one (ratR.add ε ε)) (ratR.add ratR.one ratR.one) := of_cert ratR ratO _ _ _ (sb ε1) (by lib_ring)
  have x1 := ex_nn N _ (an p0 p0)
  have x2 := ex_nn N _ d0
  have x3 := ex_nn N _ (an k0 o1)
  have x4 := ex_nn N _ k0
  have b1 : ratO.le (ex N (ratR.add K2 ratR.one)) (ratR.mul (ex N K2) s16) := by
    have u := TrunStep.ex_low N K2 ratR.one k0 o1
    refine ratO.le_trans _ _ _ u (mm _ _ _ _ x4 s16_0 (ratO.le_refl _) (ratO.le_trans _ _ _ (TrunStep.ex_mo N _ _ o1 (of_cert ratR ratO _ _ _ o1 (by lib_ring))) (ex2 N)))
  have c1 := ratO.le_trans _ _ _ a1 (mm _ _ _ _ (an o1 (an hε hε)) (mn x1 o1) ct (ratO.le_refl _))
  have c2 := ratO.le_trans _ _ _ a2 (mm _ _ _ _ (an o1 (an hε hε)) (mn (mn x4 s16_0) o1) ct (mm _ _ _ _ x3 o1 b1 (ratO.le_refl _)))
  refine of_cert ratR ratO _ _ _ (an (mn x2 (sb c1)) (mn t0 (sb c2))) ?_
  generalize s16 = s
  generalize ex N p = a
  generalize ex N (ratR.add p p) = b
  generalize ex N d' = c
  generalize ex N K2 = k
  lib_ring

set_option maxHeartbeats 2000000 in
/-- **the means without the constants** -/
theorem fin (Z Z' F F' ed ep ed' e2 a X X' q r r2 : Q) (hed : Pos ratR ratO ed) (he2 : Pos ratR ratO e2) (z0 : ratO.le ratR.zero Z) (z0' : ratO.le ratR.zero Z') (f0 : ratO.le ratR.zero F) (ep0 : ratO.le ratR.zero ep) (ed0 : ratO.le ratR.zero ed') (a0 : ratO.le ratR.zero a) (X0 : ratO.le ratR.zero X) (X0' : ratO.le ratR.zero X') (q0 : ratO.le ratR.zero q) (r0 : ratO.le ratR.zero r)
    (h1 : ratO.le (ratR.mul ed Z) (ratR.mul (ratR.add ratR.one ratR.one) F)) (h2 : ratO.le F' (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul ed' Z'))) (h3 : ratO.le q (ratR.mul r (ratR.mul ed ep))) (h4 : ratO.le (ratR.mul (ratR.mul ep ep) ed') (ratR.mul r2 e2))
    (h : ratO.le (ratR.mul (ratR.mul F F) (ratR.mul e2 a)) (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))))) (ratR.mul X (ratR.mul q q))) X') F')) :
    ratO.le (ratR.mul (ratR.mul Z Z) a) (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))))) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul r r) r2))) (ratR.mul X X')) Z') := by
  have t0 : ratO.le ratR.zero (ratR.add ratR.one ratR.one) := an o1 o1
  have t5 : ratO.le ratR.zero (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))))) := mn t0 (mn t0 (mn t0 (mn t0 t0)))
  have e0 := hed.1
  have k0 := he2.1
  have s1 := mm _ _ _ _ (mn e0 z0) (mn t0 f0) h1 h1
  have s2 := mm _ _ _ _ q0 (mn r0 (mn e0 ep0)) h3 h3
  refine cnl _ _ _ (pp_mul _ _ (pp_mul _ _ hed hed) he2) ?_
  generalize (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))))) = t at h t5 ⊢
  refine of_cert ratR ratO _ _ _ (an (an (an (mn (mn k0 a0) (sb s1)) (mn (mn t0 t0) (sb h))) (an (mn (mn (mn t0 t0) (mn (mn t5 (mn X0 (mn q0 q0))) X0')) (sb h2)) (mn (mn (mn (mn (mn t0 t0) t0) (mn t5 (mn X0 X0'))) (mn ed0 z0')) (sb s2)))) (mn (mn (mn (mn (mn t0 t0) t0) (mn t5 (mn X0 X0'))) (mn z0' (mn (mn r0 r0) (mn e0 e0)))) (sb h4))) ?_
  lib_ring

/-! ## the counts -/

theorem ln_ap {A : Type} : ∀ l m : List A, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show (l ++ m).length + 1 = l.length + 1 + m.length
    rw [ln_ap l m]
    lib_nat
theorem ln_mp {A C : Type} (f : A → C) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (ln_mp f l)
theorem ln_lp : ∀ j, (lp j).length = 2 ^ j
  | 0 => rfl
  | j + 1 => by
    show ((lp j).map Sum.inl ++ (lp j).map Sum.inr).length = 2 ^ j * 2
    rw [ln_ap, ln_mp, ln_mp, ln_lp j]
    lib_nat
theorem ln_lx {Y Z : Type} (m : List Z) : ∀ l : List Y, (lx m l).length = l.length * m.length
  | [] => (Nat.zero_mul _).symm
  | y :: l => by
    show (m.map (fun z => (y, z)) ++ lx m l).length = (l.length + 1) * m.length
    rw [ln_ap, ln_mp, ln_lx m l]
    lib_nat
theorem ln_PL {Z : Type} (nx : Nat → Z → Z) (L : List Z) : ∀ D : List (Nat × Nat), (PL nx L D).length = D.length * L.length
  | [] => (Nat.zero_mul _).symm
  | d :: D => by
    show (L.map (BoxPlq.q1 nx d) ++ PL nx L D).length = (D.length + 1) * L.length
    rw [ln_ap, ln_mp, ln_PL nx L D]
    lib_nat

theorem nP_e (i j : Nat) : nP i j = cN ratR (6 * (2 ^ i * (2 ^ j * (2 ^ j * 2 ^ j)))) := by
  unfold BoxLow.nP
  rw [ln_PL]
  show cN ratR (6 * (lx (lx (lx (lp j) (lp j)) (lp j)) (lp i)).length) = _
  rw [ln_lx, ln_lx, ln_lx, ln_lp, ln_lp]

theorem nP2 (i j : Nat) : nP (i + 1) j = ratR.add (nP i j) (nP i j) := by
  rw [nP_e, nP_e, ← SU2Char.cN_add]
  refine congrArg (cN ratR) ?_
  show 6 * (2 ^ i * 2 * (2 ^ j * (2 ^ j * 2 ^ j))) = _
  generalize 2 ^ i = a
  generalize 2 ^ j * (2 ^ j * 2 ^ j) = b
  lib_nat

theorem v_e {i j : Nat} (T : Trs i j) : T.v + 1 = 2 ^ i * (2 ^ j * (2 ^ j * 2 ^ j)) := by
  rw [T.hv, OnePt.nj_mul i, OnePt.nj_mul j (NumSys.nj j (NumSys.nj j 1)), OnePt.nj_mul j (NumSys.nj j 1), LinkNum.nj_two, LinkNum.nj_two]

theorem b_e {i j : Nat} {T : Trs i j} (S : Sg T) : S.b = 4 + T.v * 3 := TreeLink.ad_c T.v _ _ (S.hM.symm.trans (by lib_nat))

theorem b_two {i j : Nat} {T : Trs i j} {T2 : Trs (i + 1) j} (S : Sg T) (S2 : Sg T2) : S2.b + 1 = S.b + S.b := by
  have a := v_e T
  have b := v_e T2
  have e : T2.v = T.v + 1 + T.v := by
    have k : T2.v + 1 = T.v + 1 + T.v + 1 := by
      rw [b]
      show 2 ^ i * 2 * _ = _
      rw [show T.v + 1 + T.v + 1 = (T.v + 1) * 2 by lib_nat, a]
      generalize 2 ^ i = x
      generalize 2 ^ j * (2 ^ j * 2 ^ j) = y
      lib_nat
    exact Nat.succ.inj k
  rw [b_e S, b_e S2, e]
  lib_nat

end LatExp
#print axioms LatExp.cp_pw
#print axioms LatExp.cp_b
#print axioms LatExp.s16_1
#print axioms LatExp.s16_0
#print axioms LatExp.ex_1
#print axioms LatExp.ex2
#print axioms LatExp.q_b
#print axioms LatExp.m_b
#print axioms LatExp.fin
#print axioms LatExp.ln_ap
#print axioms LatExp.ln_mp
#print axioms LatExp.ln_lp
#print axioms LatExp.ln_lx
#print axioms LatExp.ln_PL
#print axioms LatExp.nP_e
#print axioms LatExp.nP2
#print axioms LatExp.v_e
#print axioms LatExp.b_e
#print axioms LatExp.b_two

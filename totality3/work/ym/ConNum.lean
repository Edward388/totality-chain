/-
  ym/ConNum — T45, CL1-b3 (Band0, region of BandP, step 47m-15ff): **the constants of ym/LatWt.lat: the remainder zl and the condition dl**.
    three   the coordinates of a box are three for every link outside the tree
    ck_lo   (k + 2)² times the mean of the function of a link is at least 1
    len     (number of the points of the grid) · ck^b ≤ 2^b S₁^b when G³ ck ≤ 2 S₁
    ex_g    ex(K' − S₀) 2^d ≤ ex(K' − a) for S₀ ≥ a + d + 1 at all large orders;  ex_h: ex K' ≤ 2 ex(K' − a) for 2a ≤ 1
    zl_a    the remainder, from these facts, for rational numbers
    dl      twice 2^(−k₂) is at most ck^b when 2 ((k + 2)²)^b ≤ 2^k₂
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.WidNum
import ym.LatWt
import ym.BoxFloor
import ym.CkMono

namespace ConNum

open YMChain (Pos)
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open SU2Char (cN)
open LinkIntegral (pwR)
open LinkNear (mn an sb)
open RatPow (o1)
open GridIt (mm pl pl_nn)
open PeakSum (cn)
open OneRat (cm)
open StpPick (c2e)
open ExpGain (ex ex_nn)
open LinkMass (ck)
open AxOne hiding ex
open TreeAll
open SliceGp (Un unG)
open GaussSum (sm)
open PolyInv (Ri Li)
open LinkInv (Pd)
open PivGau (JJ)
open PivGrid (J1)

/-- three coordinates for every link outside the tree -/
theorem three {i j : Nat} {T : Trs i j} (S : Sg T) : T.b + S.b = S.b + S.b + S.b := by
  have a : S.b = 4 + T.v * 3 := TreeLink.ad_c T.v _ _ (S.hM.symm.trans (by lib_nat))
  have a2 : T.b = 8 + T.v * 6 := TreeLink.ad_c (T.v + T.v) _ _ (T.hM.symm.trans (by lib_nat))
  rw [a, a2]
  lib_nat

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w0 : ∀ u, ratO.le ratR.zero (w u)) (w1 : sm ratR w l = ratR.one) (hq : ChiExp.Exa w l D)

include w1 hq in
/-- **the mean of the function of a link from below** -/
theorem ck_lo : ∀ k, k ≤ D → ratO.le ratR.one (ratR.mul (cN ratR ((k + 2) * (k + 2))) (ck w l k))
  | 0, _ => by
    rw [LinkMass.ck_0 w l w1, ratR.mul_comm, ratR.one_mul]
    exact RatPick.one_c (by decide)
  | k + 1, h => by
    have ih := ck_lo k (Nat.le_trans (Nat.le_succ k) h)
    have s := LinkMass.ck_s w l D hq k h
    have e3 : cN ratR (k + 3) = ratR.add ratR.one (cN ratR (k + 2)) := rfl
    have e2 : cN ratR (2 * k + 3) = ratR.add (ratR.add (cN ratR (k + 2)) (cN ratR (k + 2))) (ratR.neg ratR.one) := by
      have q : ratR.add (cN ratR (2 * k + 3)) ratR.one = ratR.add (cN ratR (k + 2)) (cN ratR (k + 2)) := by
        rw [← SU2Char.cN_add, show k + 2 + (k + 2) = 1 + (2 * k + 3) from by lib_nat, SU2Char.cN_add ratR 1 (2 * k + 3)]
        show _ = ratR.add (ratR.add ratR.one ratR.zero) _
        lib_ring
      rw [← q]
      generalize cN ratR (2 * k + 3) = r
      lib_ring
    have x2 : ratO.le (cN ratR 2) (cN ratR (k + 2)) := RatPick.cmo (Nat.le_add_left 2 k)
    rw [c2e] at x2
    rw [cm] at ih ⊢
    show ratO.le ratR.one (ratR.mul (ratR.mul (cN ratR (k + 3)) (cN ratR (k + 3))) (ck w l (k + 1)))
    rw [e3] at s ⊢
    rw [e2] at s
    generalize cN ratR (k + 2) = x at ih s x2 ⊢
    generalize ck w l (k + 1) = c' at s ⊢
    have c0 : ratO.le ratR.zero (ck w l k) := by
      have x0 := ratO.le_trans _ _ _ (an o1 o1) x2
      cases ratO.le_total ratR.zero (ck w l k) with
      | inl h => exact h
      | inr h =>
        have n := mn (mn x0 x0) (sb h)
        have t := ratO.le_trans _ _ _ ih (of_cert ratR ratO _ _ _ n (?_ : ratR.add ratR.zero (ratR.neg (ratR.mul (ratR.mul x x) (ck w l k))) = _))
        · exact absurd (ratO.le_antisymm _ _ t o1) HaarGenS.one_ne
        · generalize ck w l k = c
          lib_ring
    generalize ck w l k = c at ih s c0
    refine ErrNum.hv _ _ ?_
    have e : ratR.add (ratR.mul (ratR.mul (ratR.add ratR.one x) (ratR.add ratR.one x)) c') (ratR.mul (ratR.mul (ratR.add ratR.one x) (ratR.add ratR.one x)) c') = ratR.mul (ratR.add ratR.one x) (ratR.mul (ratR.add (ratR.add x x) (ratR.neg ratR.one)) c) := by
      rw [← s]
      lib_ring
    rw [e]
    have q := mn c0 (sb x2)
    exact of_cert ratR ratO _ _ _ (an (an (sb ih) (sb ih)) (an q c0)) (by lib_ring)

include w1 hq in
/-- **the condition dl** -/
theorem dl (k : Nat) (hk : k ≤ D) (b k2 : Nat) (h : 2 * ((k + 2) * (k + 2)) ^ b ≤ 2 ^ k2) (δ : Q) (δ0 : ratO.le ratR.zero δ) (hδ : ratR.mul δ (pwR ratR (ratR.add ratR.one ratR.one) k2) = ratR.one) :
    ratO.le (ratR.add δ δ) (pwR ratR (ck w l k) b) := by
  have a := CkMono.pwm ratR.one _ o1 (ck_lo w l D w1 hq k hk) b
  rw [LinkIntegral.pw_one', WidNum.pw_m, ← WidNum.cpw] at a
  have c := RatPick.cmo h
  rw [cm, WidNum.cpw 2 k2, c2e] at c
  have p0 : ratO.le ratR.zero (pwR ratR (ck w l k) b) := by
    have z := cn (((k + 2) * (k + 2)) ^ b)
    cases ratO.le_total ratR.zero (pwR ratR (ck w l k) b) with
    | inl h => exact h
    | inr h =>
      have t := ratO.le_trans _ _ _ a (of_cert ratR ratO _ _ _ (mn z (sb h)) (?_ : ratR.add ratR.zero (ratR.neg (ratR.mul (cN ratR (((k + 2) * (k + 2)) ^ b)) (pwR ratR (ck w l k) b))) = _))
      · exact absurd (ratO.le_antisymm _ _ t o1) HaarGenS.one_ne
      · generalize pwR ratR (ck w l k) b = c
        lib_ring
  generalize pwR ratR (ck w l k) b = v at a p0 ⊢
  generalize cN ratR (((k + 2) * (k + 2)) ^ b) = n at a c
  generalize pwR ratR (ratR.add ratR.one ratR.one) k2 = t at c hδ
  -- 2 δ ≤ 2 δ n v ≤ δ t v = v
  refine of_cert ratR ratO _ _ _ (an (mn (an δ0 δ0) (sb a)) (mn (mn δ0 p0) (sb c))) ?_
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul δ t) v) (ratR.neg (ratR.add δ δ))) (by rw [hδ, ratR.one_mul]) ?_
  lib_ring

end

theorem s1 (c : Q) : ∀ G, BlockSum.sN ratR (fun _ => c) G = ratR.mul c (cN ratR G)
  | 0 => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring
  | G + 1 => by
    show ratR.add (BlockSum.sN ratR (fun _ => c) G) c = ratR.mul c (ratR.add ratR.one (cN ratR G))
    rw [s1 c G]
    lib_ring

theorem jc (G : Nat) : ∀ (n : Nat) (c : Q), JJ (J1 G) n (fun _ => c) = ratR.mul c (pwR ratR (cN ratR G) n)
  | 0, c => by
    show c = ratR.mul c ratR.one
    lib_ring
  | n + 1, c => by
    show JJ (J1 G) n (fun _ => BlockSum.sN ratR (fun _ => c) G) = ratR.mul c (ratR.mul (pwR ratR (cN ratR G) n) (cN ratR G))
    rw [s1, jc G n]
    lib_ring

/-- the number of the points -/
theorem jj1 (G n : Nat) : JJ (J1 G) n (fun _ => ratR.one) = pwR ratR (cN ratR G) n := by rw [jc, ratR.one_mul]

/-- **the number of the points against the sums of the links** -/
theorem len (G b n : Nat) (e : n = b + b + b) (c S1 : Q) (c0 : ratO.le ratR.zero c) (h : ratO.le (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) c))) (ratR.mul (ratR.add ratR.one ratR.one) S1)) :
    ratO.le (ratR.mul (JJ (J1 G) n (fun _ => ratR.one)) (pwR ratR c b)) (ratR.mul (cN ratR (2 ^ b)) (pl S1 b)) := by
  have g := cn G
  have p := CkMono.pwm _ _ (mn g (mn g (mn g c0))) h b
  rw [WidNum.pw_m, WidNum.pw_m, WidNum.pw_m, WidNum.pw_m, ← c2e, ← WidNum.cpw 2 b, ← CellRat.pl_pw S1 b] at p
  rw [jj1, e, MonNum.pw_ad, MonNum.pw_ad]
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) p
  generalize pwR ratR (cN ratR G) b = q
  generalize pwR ratR c b = r
  lib_ring

/-- **the exponential gains** -/
theorem ex_g (K' S0 a : Q) (d : Nat) (h0 : ratO.le S0 K') (h : ratO.le (ratR.add a (cN ratR (d + 1))) S0) (n : Nat) (hn : ratO.le (ratR.add (ratR.add K' (ratR.neg S0)) (ratR.add K' (ratR.neg S0))) (cN ratR (n + 1))) :
    ratO.le (ratR.mul (cN ratR (2 ^ d)) (ex (n + (d + 1)) (ratR.add K' (ratR.neg S0)))) (ex (n + (d + 1)) (ratR.add K' (ratR.neg a))) := by
  have x0 := sb h0
  refine ratO.le_trans _ _ _ (ExpGain.ex_gain _ x0 n d hn) (TrunStep.ex_mo _ _ _ (an x0 (cn _)) (of_cert ratR ratO _ _ _ (sb h) ?_))
  generalize cN ratR (d + 1) = c
  lib_ring

/-- the exponential loses at most a factor 2 -/
theorem ex_h (K' a : Q) (N : Nat) (a0 : ratO.le ratR.zero a) (h : ratO.le (ratR.add a a) ratR.one) (hK : ratO.le a K') : ratO.le (ex N K') (ratR.mul (ratR.add ratR.one ratR.one) (ex N (ratR.add K' (ratR.neg a)))) := by
  have x0 := sb hK
  have p := TrunStep.ex_low N _ _ x0 a0
  rw [show ratR.add (ratR.add K' (ratR.neg a)) a = K' by lib_ring] at p
  have a1 : ratO.le a ratR.one := of_cert ratR ratO _ _ _ (an (sb h) a0) (by lib_ring)
  have g := TreeExp.geo a a0 a1 N
  have e0 := ex_nn N a a0
  have y0 := ex_nn N _ x0
  generalize ex N (ratR.add K' (ratR.neg a)) = y at p y0 ⊢
  generalize ex N a = z at p g e0
  have w := mn y0 (an (an (sb g) (sb g)) (mn e0 (sb h)))
  exact of_cert ratR ratO _ _ _ (an (sb p) w) (by lib_ring)

/-- **the remainder, for rational numbers** -/
theorem zl_a (KK B Qs R L V E0 Ea er F τ : Q) (c : Nat) (c1 : 1 ≤ c) (K1 : ratO.le ratR.one (ratR.mul KK B)) (K0 : ratO.le ratR.zero KK) (hR : ratR.add R R = Qs) (Q0 : ratO.le ratR.zero Qs)
    (h1 : ratO.le (ratR.mul L V) (ratR.mul B Qs)) (h2 : ratO.le ratR.one (ratR.mul B Qs)) (e00 : ratO.le ratR.zero E0) (ea0 : ratO.le ratR.zero Ea) (h3 : ratO.le (ratR.mul (cN ratR c) E0) Ea) (h4 : ratO.le (ratR.mul (cN ratR c) er) Ea)
    (hF : ratO.le (ratR.mul Ea τ) F) (hτ : ratO.le (ratR.mul (cN ratR 10) (ratR.mul KK B)) (ratR.mul (cN ratR c) τ)) (B0 : ratO.le ratR.zero B) :
    ratO.le (ratR.add (ratR.add (ratR.mul KK (ratR.add (ratR.mul (ratR.mul E0 L) V) er)) (ratR.mul R E0)) (ratR.add (ratR.mul KK (ratR.add (ratR.mul (ratR.mul E0 L) V) er)) (ratR.mul R E0))) (ratR.mul R F) := by
  obtain ⟨ic, ic0⟩ := RatPick.inv c c1
  generalize LibRat.invQ (cN ratR c) = i at ic ic0
  generalize cN ratR c = cc at ic h3 h4 hτ
  have g3 : ratO.le E0 (ratR.mul i Ea) := by
    refine of_cert ratR ratO _ _ _ (mn ic0 (sb h3)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul i Ea) (ratR.neg (ratR.mul (ratR.mul cc i) E0))) (by rw [ic, ratR.one_mul]) ?_
    lib_ring
  have g4 : ratO.le er (ratR.mul i Ea) := by
    refine of_cert ratR ratO _ _ _ (mn ic0 (sb h4)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul i Ea) (ratR.neg (ratR.mul (ratR.mul cc i) er))) (by rw [ic, ratR.one_mul]) ?_
    lib_ring
  have gt : ratO.le (ratR.mul (ratR.mul (cN ratR 10) (ratR.mul KK B)) i) τ := by
    refine of_cert ratR ratO _ _ _ (mn ic0 (sb hτ)) ?_
    generalize cN ratR 10 = t
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul cc i) τ) (ratR.neg (ratR.mul (ratR.mul t (ratR.mul KK B)) i))) (by rw [ic, ratR.one_mul]) ?_
    lib_ring
  have c10 : cN ratR 10 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) ratR.one) := by rw [show (10 : Nat) = 2 * 5 from rfl, cm, c2e, ErrNum.c5e]
  rw [c10] at gt
  have T0 : ratO.le ratR.zero (ratR.mul i Ea) := mn ic0 ea0
  have p1 := mn K0 (sb (mm _ _ _ _ e00 (mn B0 Q0) g3 h1))
  have p2 := mn K0 (an (sb g4) (mn T0 (sb h2)))
  have p3 := an (mn Q0 (sb g3)) (mn (mn Q0 T0) (sb K1))
  have p4 := mn Q0 (an (sb hF) (mn ea0 (sb gt)))
  subst hR
  refine ErrNum.hv _ _ (of_cert ratR ratO _ _ _ (an (an (an (an p1 p1) (an p1 p1)) (an (an p2 p2) (an p2 p2))) (an (an p3 p3) p4)) ?_)
  lib_ring

end ConNum
#print axioms ConNum.three
#print axioms ConNum.ck_lo
#print axioms ConNum.dl
#print axioms ConNum.jj1
#print axioms ConNum.len
#print axioms ConNum.ex_g
#print axioms ConNum.ex_h
#print axioms ConNum.zl_a
#print axioms ConNum.s1
#print axioms ConNum.jc

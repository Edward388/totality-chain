/-
  bsd/StepN.lean — T39 (goal G289f-4c): the chord step on descent classes of E_n over Q, n a rational parameter and
  classes over a certified list of primes ps (bsd/TransStep2.step fixes n = 42486, ps = [2, 3, 73, 97]).
  P₁ (class (β₁, β₂)), P₂ (class (γ₁, γ₂)), x₁ ≠ x₂, both away from E[2], P₃ the third chord point, δ = β ⊕ γ. Then
  P₃ is away from E[2] with class δ, or P₃ ∈ E[2] and δ is determined by the classes of the differences of the roots
  (supplied as data TorData: e − e′ = cls κ · m²).
    xor4L, xorL_lenL     bit-list algebra
    TorData              the six values e − e′ (e ≠ e′ ∈ {0, n, −n}) as classes times squares
    NDn …                x, x − n, x + n nonzero
    stepN                the dichotomy
  Lean 4 core plus bsd/TransStepL, bsd/PtAddN.
-/
import bsd.TransStepL
import bsd.PtAddN

namespace StepN
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL QModelN TransStepL PtAddN

theorem xorL_nil : ∀ l : List Bool, xorL l [] = []
  | [] => rfl
  | _ :: _ => rfl

theorem xor4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := TransStep.xor4 a b c d

theorem xor4L : ∀ a b c d : List Bool, xorL (xorL a b) (xorL c d) = xorL (xorL a c) (xorL b d)
  | [], _, _, _ => rfl
  | _ :: _, [], c, _ => (xorL_nil (xorL _ c)).symm
  | _ :: _, _ :: _, [], _ => xorL_nil _
  | _ :: _, _ :: _, _ :: _, [] => rfl
  | a :: as, b :: bs, c :: cs, d :: ds => by
    show (xor (xor a b) (xor c d)) :: xorL (xorL as bs) (xorL cs ds)
      = (xor (xor a c) (xor b d)) :: xorL (xorL as cs) (xorL bs ds)
    rw [xor4 a b c d, xor4L as bs cs ds]

theorem xorL_lenL (ps : List Nat) (a b : List Bool) (ha : a.length = ps.length) (hb : b.length = ps.length) :
    (xorL a b).length = ps.length := (xorL_len a b (ha.trans hb.symm)).trans ha

theorem ne_of_num' {x : Q} (h : x.num ≠ 0) : x ≠ zeroQ := fun h0 => h (num_eq_zero_of x h0)

theorem T_neQ (k c T : Q) (hc : c ≠ zeroQ) (e : c = ratR.mul k (ratR.mul T T)) : T ≠ zeroQ :=
  fun h0 => hc (by rw [e, h0]; show ratR.mul k (ratR.mul ratR.zero ratR.zero) = ratR.zero; lib_ring)

/-- the six root differences as classes times nonzero integer squares -/
structure TorData (n : Q) (ps : List Nat) where
  k0n : Bool
  b0n : List Bool
  m0n : Int
  k0m : Bool
  b0m : List Bool
  m0m : Int
  kn0 : Bool
  bn0 : List Bool
  mn0 : Int
  knm : Bool
  bnm : List Bool
  mnm : Int
  km0 : Bool
  bm0 : List Bool
  mm0 : Int
  kmn : Bool
  bmn : List Bool
  mmn : Int
  l0n : b0n.length = ps.length
  l0m : b0m.length = ps.length
  ln0 : bn0.length = ps.length
  lnm : bnm.length = ps.length
  lm0 : bm0.length = ps.length
  lmn : bmn.length = ps.length
  h0n : m0n ≠ 0
  h0m : m0m ≠ 0
  hn0 : mn0 ≠ 0
  hnm : mnm ≠ 0
  hm0 : mm0 ≠ 0
  hmn : mmn ≠ 0
  e0n : sub ratR zeroQ n = castQ (clsL k0n ps b0n * (m0n * m0n))
  e0m : sub ratR zeroQ (negQ n) = castQ (clsL k0m ps b0m * (m0m * m0m))
  en0 : sub ratR n zeroQ = castQ (clsL kn0 ps bn0 * (mn0 * mn0))
  enm : sub ratR n (negQ n) = castQ (clsL knm ps bnm * (mnm * mnm))
  em0 : sub ratR (negQ n) zeroQ = castQ (clsL km0 ps bm0 * (mm0 * mm0))
  emn : sub ratR (negQ n) n = castQ (clsL kmn ps bmn * (mmn * mmn))

/-- **The chord step, general n.** -/
theorem stepN (n : Q) (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (D : TorData n ps)
    (x1 y1 x2 y2 : Q) (o1 : OnEn n x1 y1) (o2 : OnEn n x2 y2) (h12 : x1 ≠ x2)
    (s1 s2 t1 t2 : Bool) (b1 b2 c1 c2 : List Bool) (lb1 : b1.length = ps.length) (lb2 : b2.length = ps.length)
    (lc1 : c1.length = ps.length) (lc2 : c2.length = ps.length)
    (hc1 : HCn n ps x1 s1 b1 s2 b2) (hc2 : HCn n ps x2 t1 c1 t2 c2) (nd1 : NDn n x1) (nd2 : NDn n x2) :
    (NDn n (x3n n x1 y1 x2 y2) ∧ HCn n ps (x3n n x1 y1 x2 y2) (xor s1 t1) (xorL b1 c1) (xor s2 t2) (xorL b2 c2)) ∨
    (x3n n x1 y1 x2 y2 = zeroQ ∧ (xor s2 t2 = D.k0n ∧ xorL b2 c2 = D.b0n) ∧
      (xor (xor s1 t1) (xor s2 t2) = D.k0m ∧ xorL (xorL b1 c1) (xorL b2 c2) = D.b0m)) ∨
    (x3n n x1 y1 x2 y2 = n ∧ (xor s1 t1 = D.kn0 ∧ xorL b1 c1 = D.bn0) ∧
      (xor (xor s1 t1) (xor s2 t2) = D.knm ∧ xorL (xorL b1 c1) (xorL b2 c2) = D.bnm)) ∨
    (x3n n x1 y1 x2 y2 = negQ n ∧ (xor s1 t1 = D.km0 ∧ xorL b1 c1 = D.bm0) ∧
      (xor s2 t2 = D.kmn ∧ xorL b2 c2 = D.bmn)) := by
  obtain ⟨nx1, nxn1, nxm1⟩ := nd1
  obtain ⟨nx2, nxn2, nxm2⟩ := nd2
  obtain ⟨T1, eT1⟩ := cls3n n x1 y1 ps o1 s1 s2 b1 b2 lb1 lb2 hc1 nx1 nxn1
  obtain ⟨T2, eT2⟩ := cls3n n x2 y2 ps o2 t1 t2 c1 c2 lc1 lc2 hc2 nx2 nxn2
  obtain ⟨u1, r1, _, _, ex1, exn1⟩ := hc1
  obtain ⟨u2, r2, _, _, ex2, exn2⟩ := hc2
  have ex1' : sub ratR x1 zeroQ = ratR.mul (cqL ps s1 b1) (ratR.mul u1 u1) := (TransStep.sub0 x1).trans ex1
  have ex2' : sub ratR x2 zeroQ = ratR.mul (cqL ps t1 c1) (ratR.mul u2 u2) := (TransStep.sub0 x2).trans ex2
  have hab0 : ratR.mul (sub ratR x1 zeroQ) (sub ratR x2 zeroQ) ≠ zeroQ := by
    rw [TransStep.sub0 x1, TransStep.sub0 x2]; exact TransStep.mul_ne _ _ nx1 nx2
  have habn := TransStep.mul_ne _ _ nxn1 nxn2
  have habm := TransStep.mul_ne _ _ nxm1 nxm2
  have ch0 := chord_Qn n x1 y1 x2 y2 h12 o1 o2 zeroQ (Or.inl rfl)
  have chn := chord_Qn n x1 y1 x2 y2 h12 o1 o2 n (Or.inr (Or.inl rfl))
  have chm := chord_Qn n x1 y1 x2 y2 h12 o1 o2 (negQ n) (Or.inr (Or.inr rfl))
  have c0 := third_cqL ps s1 t1 b1 c1 lb1 lc1 _ _ _ u1 u2 _ ex1' ex2' hab0 ch0
  have cn := third_cqL ps s2 t2 b2 c2 lb2 lc2 _ _ _ r1 r2 _ exn1 exn2 habn chn
  have cm := third_cqL ps (xor s1 s2) (xor t1 t2) (xorL b1 b2) (xorL c1 c2)
    (xorL_lenL ps b1 b2 lb1 lb2) (xorL_lenL ps c1 c2 lc1 lc2) _ _ _ T1 T2 _ eT1 eT2 habm chm
  rw [xor4 s1 s2 t1 t2, xor4L b1 b2 c1 c2] at cm
  have l1 := xorL_lenL ps b1 c1 lb1 lc1
  have l2 := xorL_lenL ps b2 c2 lb2 lc2
  have l12 := xorL_lenL ps _ _ l1 l2
  cases Int.decEq (x3n n x1 y1 x2 y2).num 0 with
  | isTrue h0 =>
    right; left
    have hz : x3n n x1 y1 x2 y2 = zeroQ := zero_eq _ h0
    obtain ⟨Tn, eTn⟩ := cn
    obtain ⟨Tm, eTm⟩ := cm
    rw [hz, D.e0n] at eTn
    rw [hz, D.e0m] at eTm
    exact ⟨hz, bits_of_eqL ps hc hp _ _ _ _ D.l0n l2 _ D.h0n Tn eTn,
      bits_of_eqL ps hc hp _ _ _ _ D.l0m l12 _ D.h0m Tm eTm⟩
  | isFalse h0 =>
    have hz : x3n n x1 y1 x2 y2 ≠ zeroQ := ne_of_num' h0
    cases Int.decEq (sub ratR (x3n n x1 y1 x2 y2) n).num 0 with
    | isTrue h1 =>
      right; right; left
      have hn : x3n n x1 y1 x2 y2 = n := LibVieta.sub_zero_eq ratR _ _ (zero_eq _ h1)
      obtain ⟨A, eA⟩ := c0
      obtain ⟨Tm, eTm⟩ := cm
      rw [hn, D.en0] at eA
      rw [hn, D.enm] at eTm
      exact ⟨hn, bits_of_eqL ps hc hp _ _ _ _ D.ln0 l1 _ D.hn0 A eA,
        bits_of_eqL ps hc hp _ _ _ _ D.lnm l12 _ D.hnm Tm eTm⟩
    | isFalse h1 =>
      have hn : sub ratR (x3n n x1 y1 x2 y2) n ≠ zeroQ := ne_of_num' h1
      cases Int.decEq (sub ratR (x3n n x1 y1 x2 y2) (negQ n)).num 0 with
      | isTrue h2 =>
        right; right; right
        have hm : x3n n x1 y1 x2 y2 = negQ n := LibVieta.sub_zero_eq ratR _ _ (zero_eq _ h2)
        obtain ⟨A, eA⟩ := c0
        obtain ⟨B, eB⟩ := cn
        rw [hm, D.em0] at eA
        rw [hm, D.emn] at eB
        exact ⟨hm, bits_of_eqL ps hc hp _ _ _ _ D.lm0 l1 _ D.hm0 A eA,
          bits_of_eqL ps hc hp _ _ _ _ D.lmn l2 _ D.hmn B eB⟩
      | isFalse h2 =>
        left
        have hm : sub ratR (x3n n x1 y1 x2 y2) (negQ n) ≠ zeroQ := ne_of_num' h2
        obtain ⟨A, eA⟩ := c0
        obtain ⟨B, eB⟩ := cn
        have h0' : sub ratR (x3n n x1 y1 x2 y2) zeroQ ≠ zeroQ := by rw [TransStep.sub0]; exact hz
        refine ⟨⟨hz, hn, hm⟩, ?_⟩
        exact ⟨A, B, T_neQ _ _ A h0' eA, T_neQ _ _ B hn eB, (TransStep.sub0 _).symm.trans eA, eB⟩

end StepN

#print axioms StepN.xorL_nil
#print axioms StepN.xor4
#print axioms StepN.xor4L
#print axioms StepN.xorL_lenL
#print axioms StepN.ne_of_num'
#print axioms StepN.T_neQ
#print axioms StepN.stepN

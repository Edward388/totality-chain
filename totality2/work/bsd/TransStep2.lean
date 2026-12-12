/-
  bsd/TransStep2.lean — T39 (goal G289e-6b): the chord step on descent classes of E_42486 over Q.
  P₁ (class (β₁, β₂)), P₂ (class (γ₁, γ₂)), x₁ ≠ x₂, both away from E[2]; P₃ the third chord point. Then either P₃ is away
  from E[2] with class (β₁ ⊕ γ₁, β₂ ⊕ γ₂), or P₃ ∈ E[2] and (β₁ ⊕ γ₁, β₂ ⊕ γ₂) is the class of that torsion point
  ((−1, −n), (n, 2), (−n, −2n)), which lies in V.
    const_sub     (a/1) − (b/1) = (a − b)/1 without evaluating normQ
    tor_*         the values x − e at torsion points as castQ (cls κ · m²)
    step          the dichotomy
  Lean 4 core plus bsd/TransStep, bsd/TransQ.
-/
import bsd.TransStep

namespace TransStep2
open DetChain LibRing LibRat LibInt QModel QCls B5S TransStep TransQ

def inVB (δ1 δ2 : B5) : Bool := VSet.inV δ1.s δ1.a δ1.b δ1.c δ1.d δ2.s δ2.a δ2.b δ2.c δ2.d

theorem const_sub (a b : Int) : sub ratR (normQ a 1 one_pos') (normQ b 1 one_pos')
    = normQ (a * Int.ofNat 1 + -b * Int.ofNat 1) (1 * 1) (mul_pos' one_pos' one_pos') :=
  calc sub ratR (normQ a 1 one_pos') (normQ b 1 one_pos')
      = ratR.add (normQ a 1 one_pos') (ratR.neg (normQ b 1 one_pos')) := rfl
    _ = ratR.add (normQ a 1 one_pos') (normQ (-b) 1 one_pos') := congrArg (ratR.add _) (rneg b 1 one_pos')
    _ = _ := radd a (-b) 1 1 one_pos' one_pos'

theorem zero_n1 : zeroQ = normQ 0 1 one_pos' := rfl
theorem n_n1 : nQ = normQ 42486 1 one_pos' := rfl

def KT0 : B5 := ⟨true, true, true, true, true⟩      -- −42486
def KN : B5 := ⟨false, true, true, true, true⟩      -- 42486
def K2N : B5 := ⟨false, false, true, true, true⟩    -- 21243 (2n = 21243·2²)
def Km2N : B5 := ⟨true, false, true, true, true⟩    -- −21243 (−2n)

theorem cval (a b : Int) (κ : B5) (m : Int) (h : (a * Int.ofNat 1 + -b * Int.ofNat 1) * Int.ofNat 1 = κ.cls * (m * m) * Int.ofNat (1 * 1)) :
    sub ratR (normQ a 1 one_pos') (normQ b 1 one_pos') = castQ (κ.cls * (m * m)) :=
  (const_sub a b).trans ((normQ_eq_iff _ _ _ _ _ _).2 h)

theorem tor_0n : sub ratR zeroQ nQ = castQ (KT0.cls * (1 * 1)) := cval 0 42486 KT0 1 rfl
theorem tor_0m : sub ratR zeroQ (negQ nQ) = castQ (KN.cls * (1 * 1)) := by
  rw [negQ_nQ]; exact cval 0 (-42486) KN 1 rfl
theorem tor_n0 : sub ratR nQ zeroQ = castQ (KN.cls * (1 * 1)) := cval 42486 0 KN 1 rfl
theorem tor_nm : sub ratR nQ (negQ nQ) = castQ (K2N.cls * (2 * 2)) := by
  rw [negQ_nQ]; exact cval 42486 (-42486) K2N 2 rfl
theorem tor_m0 : sub ratR (negQ nQ) zeroQ = castQ (KT0.cls * (1 * 1)) := by
  rw [negQ_nQ]; exact cval (-42486) 0 KT0 1 rfl
theorem tor_mn : sub ratR (negQ nQ) nQ = castQ (Km2N.cls * (2 * 2)) := by
  rw [negQ_nQ]; exact cval (-42486) 42486 Km2N 2 rfl

theorem one_ne : (1 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)
theorem two_ne : (2 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

theorem solve2 (δ1 δ2 K12 K1 : B5) (h12 : δ1.xor δ2 = K12) (h1 : δ1 = K1) : δ2 = K12.xor K1 := by
  rw [← h12, h1]
  obtain ⟨s1, a1, b1, c1, d1⟩ := K1
  obtain ⟨s2, a2, b2, c2, d2⟩ := δ2
  show B5.mk s2 a2 b2 c2 d2
    = B5.mk (xor (xor s1 s2) s1) (xor (xor a1 a2) a1) (xor (xor b1 b2) b1) (xor (xor c1 c2) c1) (xor (xor d1 d2) d1)
  have e : ∀ x k : Bool, x = xor (xor k x) k := by intro x k; cases x <;> cases k <;> rfl
  rw [← e s2 s1, ← e a2 a1, ← e b2 b1, ← e c2 c1, ← e d2 d1]

theorem ne_of_num {x : Q} (h : x.num ≠ 0) : x ≠ zeroQ := fun h0 => h (num_eq_zero_of x h0)

/-- **The chord step.** -/
theorem step (x1 y1 x2 y2 : Q) (o1 : OnE x1 y1) (o2 : OnE x2 y2) (h12 : x1 ≠ x2)
    (β1 β2 γ1 γ2 : B5) (hc1 : HC x1 β1 β2) (hc2 : HC x2 γ1 γ2) (nd1 : ND x1) (nd2 : ND x2) :
    (ND (x3 x1 y1 x2 y2) ∧ HC (x3 x1 y1 x2 y2) (β1.xor γ1) (β2.xor γ2)) ∨ inVB (β1.xor γ1) (β2.xor γ2) = true := by
  obtain ⟨nx1, nxn1, nxm1⟩ := nd1
  obtain ⟨nx2, nxn2, nxm2⟩ := nd2
  obtain ⟨T1, eT1⟩ := cls3 x1 y1 o1 β1 β2 hc1 nx1 nxn1
  obtain ⟨T2, eT2⟩ := cls3 x2 y2 o2 γ1 γ2 hc2 nx2 nxn2
  obtain ⟨s1, r1, _, _, ex1, exn1⟩ := hc1
  obtain ⟨s2, r2, _, _, ex2, exn2⟩ := hc2
  have ex1' : sub ratR x1 zeroQ = ratR.mul (cq β1) (ratR.mul s1 s1) := (sub0 x1).trans ex1
  have ex2' : sub ratR x2 zeroQ = ratR.mul (cq γ1) (ratR.mul s2 s2) := (sub0 x2).trans ex2
  have hab0 : ratR.mul (sub ratR x1 zeroQ) (sub ratR x2 zeroQ) ≠ zeroQ := by
    rw [sub0 x1, sub0 x2]; exact mul_ne _ _ nx1 nx2
  have habn := mul_ne _ _ nxn1 nxn2
  have habm := mul_ne _ _ nxm1 nxm2
  have ch0 := chord_Q x1 y1 x2 y2 h12 o1 o2 zeroQ (Or.inl rfl)
  have chn := chord_Q x1 y1 x2 y2 h12 o1 o2 nQ (Or.inr (Or.inl rfl))
  have chm := chord_Q x1 y1 x2 y2 h12 o1 o2 (negQ nQ) (Or.inr (Or.inr rfl))
  -- the three coordinates of P₃ as classes (whenever defined)
  have c0 := third_cq β1 γ1 _ _ _ s1 s2 _ ex1' ex2' hab0 ch0
  have cn := third_cq β2 γ2 _ _ _ r1 r2 _ exn1 exn2 habn chn
  have cm := third_cq (β1.xor β2) (γ1.xor γ2) _ _ _ T1 T2 _ eT1 eT2 habm chm
  have hx4 := xor4B β1 β2 γ1 γ2
  cases Int.decEq (x3 x1 y1 x2 y2).num 0 with
  | isTrue h0 =>
    -- P₃ = (0, 0)
    right
    have hz : x3 x1 y1 x2 y2 = zeroQ := zero_eq _ h0
    obtain ⟨Tn, eTn⟩ := cn
    obtain ⟨Tm, eTm⟩ := cm
    rw [hz, tor_0n] at eTn
    rw [hz, tor_0m] at eTm
    have d2 := bits_of_eq KT0 _ 1 one_ne Tn eTn
    have d12 := bits_of_eq KN _ 1 one_ne Tm eTm
    rw [hx4] at d12
    rw [solve _ _ _ _ d12 d2, d2]; rfl
  | isFalse h0 =>
    have hz : x3 x1 y1 x2 y2 ≠ zeroQ := ne_of_num h0
    cases Int.decEq (sub ratR (x3 x1 y1 x2 y2) nQ).num 0 with
    | isTrue h1 =>
      -- P₃ = (n, 0)
      right
      have hn : x3 x1 y1 x2 y2 = nQ := LibVieta.sub_zero_eq ratR _ _ (zero_eq _ h1)
      obtain ⟨T0', eT0⟩ := c0
      obtain ⟨Tm, eTm⟩ := cm
      rw [hn, tor_n0] at eT0
      rw [hn, tor_nm] at eTm
      have d1 := bits_of_eq KN _ 1 one_ne T0' eT0
      have d12 := bits_of_eq K2N _ 2 two_ne Tm eTm
      rw [hx4] at d12
      rw [solve2 _ _ _ _ d12 d1, d1]; rfl
    | isFalse h1 =>
      have hn : sub ratR (x3 x1 y1 x2 y2) nQ ≠ zeroQ := ne_of_num h1
      cases Int.decEq (sub ratR (x3 x1 y1 x2 y2) (negQ nQ)).num 0 with
      | isTrue h2 =>
        -- P₃ = (−n, 0)
        right
        have hm : x3 x1 y1 x2 y2 = negQ nQ := LibVieta.sub_zero_eq ratR _ _ (zero_eq _ h2)
        obtain ⟨T0', eT0⟩ := c0
        obtain ⟨Tn, eTn⟩ := cn
        rw [hm, tor_m0] at eT0
        rw [hm, tor_mn] at eTn
        have d1 := bits_of_eq KT0 _ 1 one_ne T0' eT0
        have d2 := bits_of_eq Km2N _ 2 two_ne Tn eTn
        rw [d1, d2]; rfl
      | isFalse h2 =>
        -- P₃ away from E[2]
        left
        have hm : sub ratR (x3 x1 y1 x2 y2) (negQ nQ) ≠ zeroQ := ne_of_num h2
        obtain ⟨A, eA⟩ := c0
        obtain ⟨B, eB⟩ := cn
        have h0' : sub ratR (x3 x1 y1 x2 y2) zeroQ ≠ zeroQ := by rw [sub0]; exact hz
        refine ⟨⟨hz, hn, hm⟩, ?_⟩
        unfold HC HasCls
        exact ⟨A, B, T_ne _ _ A h0' eA, T_ne _ _ B hn eB, (sub0 _).symm.trans eA, eB⟩

end TransStep2

#print axioms TransStep2.const_sub
#print axioms TransStep2.zero_n1
#print axioms TransStep2.n_n1
#print axioms TransStep2.cval
#print axioms TransStep2.tor_0n
#print axioms TransStep2.tor_0m
#print axioms TransStep2.tor_n0
#print axioms TransStep2.tor_nm
#print axioms TransStep2.tor_m0
#print axioms TransStep2.tor_mn
#print axioms TransStep2.one_ne
#print axioms TransStep2.two_ne
#print axioms TransStep2.solve2
#print axioms TransStep2.ne_of_num
#print axioms TransStep2.step

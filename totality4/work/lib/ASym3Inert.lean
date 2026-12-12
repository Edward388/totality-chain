/-
  lib/ASym3Inert.lean — T46 shared library (G2665, for agent1 (Sym³ at inert prime powers, exact)):
    cv_smul         (A f) ∗ g = A (f ∗ g)
    even_conv       f(2a) = A^a, g(2b) = A^b, both zero at odd indices  ⇒  (f ∗ g)(2s) = (s + 1) A^s, (f ∗ g)(2s+1) = 0
    powZ_mul'       x^b y^b = (x y)^b,  x^(2b) = (x x)^b
    sym3_inert_pow  inert q:  a_{Sym³ f}(q^{2s}) = (s + 1) (−q³)^s,   a_{Sym³ f}(q^{2s+1}) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARhoBound

namespace LibASym3Inert
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q

theorem cv_smul (A : Int) : ∀ (k : Nat) (f g : Nat → Int), cv intR (fun i => A * f i) g k = A * cv intR f g k
  | 0, f, g => by
    show A * f 0 * g 0 = A * (f 0 * g 0)
    generalize f 0 = X; generalize g 0 = Y; lib_int
  | k + 1, f, g => by
    show A * f 0 * g (k + 1) + cv intR (fun i => A * f (i + 1)) g k = A * (f 0 * g (k + 1) + cv intR (fun i => f (i + 1)) g k)
    rw [cv_smul A k (fun i => f (i + 1)) g]
    generalize f 0 = X; generalize g (k + 1) = Y; generalize cv intR (fun i => f (i + 1)) g k = Z; lib_int

def EvenP (f : Nat → Int) (A : Int) : Prop := ∀ a, f (2 * a) = powZ A a ∧ f (2 * a + 1) = 0

theorem shift2 (f : Nat → Int) (A : Int) (hf : EvenP f A) (i : Nat) : f (i + 2) = A * f i := by
  obtain ⟨a, ha⟩ := LibARSGlobal.parity i
  cases ha with
  | inl he =>
    rw [he, show 2 * a + 2 = 2 * (a + 1) by lib_nat, (hf (a + 1)).1, (hf a).1]; rfl
  | inr ho =>
    rw [ho, show 2 * a + 1 + 2 = 2 * (a + 1) + 1 by lib_nat, (hf (a + 1)).2, (hf a).2]
    show (0 : Int) = A * 0; lib_int

theorem conv_step (f g : Nat → Int) (A : Int) (hf : EvenP f A) (k : Nat) :
    cv intR f g (k + 2) = g (k + 2) + A * cv intR f g k := by
  show f 0 * g (k + 2) + (f (0 + 1) * g (k + 1) + cv intR (fun i => f (i + 1 + 1)) g k) = _
  rw [cv_ext intR k (fun i => f (i + 1 + 1)) (fun i => A * f i) g g (fun i => shift2 f A hf i) (fun _ => rfl),
    cv_smul A k f g]
  have h0 : f 0 = 1 := (hf 0).1
  have h1 : f (0 + 1) = 0 := (hf 0).2
  rw [h0, h1]
  generalize g (k + 2) = X; generalize g (k + 1) = Y; generalize cv intR f g k = Z; lib_int

/-- **Convolution of two even sequences.** -/
theorem even_conv (f g : Nat → Int) (A : Int) (hf : EvenP f A) (hg : EvenP g A) :
    ∀ s, cv intR f g (2 * s) = ((s + 1 : Nat) : Int) * powZ A s ∧ cv intR f g (2 * s + 1) = 0
  | 0 => by
    refine ⟨?_, ?_⟩
    · show f 0 * g 0 = ((0 + 1 : Nat) : Int) * 1
      rw [(hf 0).1, (hg 0).1]; rfl
    · show f 0 * g 1 + (f 1 * g 0) = 0
      rw [show f 1 = f (2 * 0 + 1) from rfl, show g 1 = g (2 * 0 + 1) from rfl, (hf 0).2, (hg 0).2]
      generalize f 0 = X; generalize g 0 = Y; lib_int
  | s + 1 => by
    obtain ⟨h0, h1⟩ := even_conv f g A hf hg s
    refine ⟨?_, ?_⟩
    · rw [show 2 * (s + 1) = 2 * s + 2 by lib_nat, conv_step f g A hf, h0,
        show 2 * s + 2 = 2 * (s + 1) by lib_nat, (hg (s + 1)).1]
      show A * powZ A s + A * (((s + 1 : Nat) : Int) * powZ A s) = (((s + 1 : Nat) : Int) + 1) * (A * powZ A s)
      generalize powZ A s = P; generalize ((s + 1 : Nat) : Int) = S; lib_int
    · rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 2 by lib_nat, conv_step f g A hf, h1,
        show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by lib_nat, (hg (s + 1)).2]
      show (0 : Int) + A * 0 = 0; lib_int

theorem powZ_mul' (x y : Int) : ∀ b, powZ x b * powZ y b = powZ (x * y) b
  | 0 => rfl
  | b + 1 => by
    show x * powZ x b * (y * powZ y b) = x * y * powZ (x * y) b
    rw [← powZ_mul' x y b]
    generalize powZ x b = X; generalize powZ y b = Y; lib_int

theorem powZ_two (x : Int) : ∀ b, powZ x (2 * b) = powZ (x * x) b
  | 0 => rfl
  | b + 1 => by
    rw [show 2 * (b + 1) = 2 * b + 1 + 1 by lib_nat]
    show x * (x * powZ x (2 * b)) = x * x * powZ (x * x) b
    rw [powZ_two x b]; generalize powZ (x * x) b = P; lib_int

/-- **Sym³ at inert prime powers.** -/
theorem sym3_inert_pow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (s : Nat) :
    sym3c k e (q ^ (2 * s)) = ((s + 1 : Nat) : Int) * powZ ((q : Int) * (q : Int) * -(q : Int)) s ∧
    sym3c k e (q ^ (2 * s + 1)) = 0 := by
  have hJ := aJ_inert_Vj k e 3 h1d hp hn hpm hK q hqP.1 hI hqd hneg
  have hZ := aZ_inert_V k e h1d hp hn hpm hK q hqP.1 hI hqd hneg
  have hf : EvenP (fun i => (aJ k e 3 (pN q i)).1) ((q : Int) * (q : Int) * -(q : Int)) := fun a => by
    obtain ⟨e0, e1⟩ := v0_even (-powZ (-(q : Int)) 3) a
    refine ⟨?_, ?_⟩
    · show (aJ k e 3 (pN q (2 * a))).1 = _
      rw [hJ, e0]
      congr 1
      show -(-((-(q : Int)) * ((-(q : Int)) * ((-(q : Int)) * 1)))) = _
      generalize (q : Int) = Q; lib_int
    · show (aJ k e 3 (pN q (2 * a + 1))).1 = 0
      rw [hJ, e1]
  have hg : EvenP (fun i => powZ (q : Int) i * aZ k e (pN q i)) ((q : Int) * (q : Int) * -(q : Int)) := fun b => by
    obtain ⟨e0, e1⟩ := v0_even (q : Int) b
    refine ⟨?_, ?_⟩
    · show powZ (q : Int) (2 * b) * aZ k e (pN q (2 * b)) = _
      rw [hZ, e0, powZ_two, powZ_mul']
    · show powZ (q : Int) (2 * b + 1) * aZ k e (pN q (2 * b + 1)) = 0
      rw [hZ, e1]; generalize powZ (q : Int) (2 * b + 1) = X; lib_int
  have hc := even_conv _ _ _ hf hg s
  rw [sym3c_pow k e hqP, sym3c_pow k e hqP]
  exact hc

end LibASym3Inert

#print axioms LibASym3Inert.cv_smul
#print axioms LibASym3Inert.shift2
#print axioms LibASym3Inert.conv_step
#print axioms LibASym3Inert.even_conv
#print axioms LibASym3Inert.powZ_mul'
#print axioms LibASym3Inert.powZ_two
#print axioms LibASym3Inert.sym3_inert_pow

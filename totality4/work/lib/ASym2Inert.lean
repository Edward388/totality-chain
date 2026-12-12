/-
  lib/ASym2Inert.lean — T46 shared library (G2668, for agent1 (Sym² at inert prime powers, exact)):
    geo_conv        f(2a) = A^a, f(odd) = 0, g(j) = B^j, B² = A  ⇒  (f ∗ g)(2s) = (s+1) A^s, (f ∗ g)(2s+1) = (s+1) A^s B
    sym2_inert_pow  inert q:  a_{Sym² f}(q^{2s}) = (s+1) (q²)^s,   a_{Sym² f}(q^{2s+1}) = (s+1) (q²)^s (−q)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym3Inert

namespace LibASym2Inert
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert

/-- **Even sequence convolved with a geometric one.** -/
theorem geo_conv (f : Nat → Int) (A B : Int) (hf : EvenP f A) (hB : B * B = A) :
    ∀ s, cv intR f (powZ B) (2 * s) = ((s + 1 : Nat) : Int) * powZ A s ∧
      cv intR f (powZ B) (2 * s + 1) = ((s + 1 : Nat) : Int) * powZ A s * B
  | 0 => by
    refine ⟨?_, ?_⟩
    · show f 0 * 1 = ((0 + 1 : Nat) : Int) * 1
      rw [(hf 0).1]; rfl
    · show f 0 * (B * 1) + f 1 * 1 = ((0 + 1 : Nat) : Int) * 1 * B
      rw [show f 1 = f (2 * 0 + 1) from rfl, (hf 0).1, (hf 0).2]
      show (1 : Int) * (B * 1) + 0 * 1 = 1 * 1 * B; lib_int
  | s + 1 => by
    obtain ⟨h0, h1⟩ := geo_conv f A B hf hB s
    have hp2 : powZ B (2 * s + 2) = powZ A (s + 1) := by
      rw [show 2 * s + 2 = 2 * (s + 1) by lib_nat, powZ_two, hB]
    refine ⟨?_, ?_⟩
    · rw [show 2 * (s + 1) = 2 * s + 2 by lib_nat, conv_step f _ A hf, h0, hp2]
      show A * powZ A s + A * (((s + 1 : Nat) : Int) * powZ A s) = (((s + 1 : Nat) : Int) + 1) * (A * powZ A s)
      generalize powZ A s = P; generalize ((s + 1 : Nat) : Int) = S; lib_int
    · rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 2 by lib_nat, conv_step f _ A hf, h1]
      show B * powZ B (2 * s + 2) + A * (((s + 1 : Nat) : Int) * powZ A s * B) =
        (((s + 1 : Nat) : Int) + 1) * (A * powZ A s) * B
      rw [hp2]
      show B * (A * powZ A s) + A * (((s + 1 : Nat) : Int) * powZ A s * B) = _
      generalize powZ A s = P; generalize ((s + 1 : Nat) : Int) = S; lib_int

/-- **Sym² at inert prime powers.** -/
theorem sym2_inert_pow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (s : Nat) :
    gEf k e 0 1 (q ^ (2 * s)) = ((s + 1 : Nat) : Int) * powZ ((q : Int) * (q : Int)) s ∧
    gEf k e 0 1 (q ^ (2 * s + 1)) = ((s + 1 : Nat) : Int) * powZ ((q : Int) * (q : Int)) s * -(q : Int) := by
  have hJ := aJ_inert_Vj k e 2 h1d hp hn hpm hK q hqP.1 hI hqd hneg
  have e1 : ∀ m, gEf k e 0 1 (q ^ m) = cv intR (fun i => comp k e 0 2 (q ^ i)) (powZ (-(q : Int))) m := fun m => by
    show dconv intR (comp k e 0 (2 * (0 + 1))) (gEf k e (0 + 1) 0) (q ^ m) = _
    rw [dconv_pow intR hqP]
    refine cv_ext intR m _ _ _ _ (fun _ => rfl) (fun j => ?_)
    show chiD k e (q ^ j) * ((q ^ j : Nat) : Int) * 1 = powZ (-(q : Int)) j
    rw [chiD_inert k e h1d hp hn hpm hK hqP hI hqd hneg j, ← powZ_nat, powZ_mul',
      show (-1 : Int) * (q : Int) = -(q : Int) by generalize (q : Int) = Q; lib_int]
    generalize powZ (-(q : Int)) j = X; lib_int
  have hf : EvenP (fun i => comp k e 0 2 (q ^ i)) ((q : Int) * (q : Int)) := fun a => by
    obtain ⟨e0, e1'⟩ := v0_even (-powZ (-(q : Int)) 2) a
    have hc : ∀ i, comp k e 0 2 (q ^ i) = V 0 (-powZ (-(q : Int)) 2) i := fun i => by
      show powZ ((q ^ i : Nat) : Int) 0 * (aJ k e 2 (q ^ i)).1 = _
      rw [← pN_pow, hJ]; show 1 * V 0 (-powZ (-(q : Int)) 2) i = _
      generalize V 0 (-powZ (-(q : Int)) 2) i = X; lib_int
    refine ⟨?_, ?_⟩
    · show comp k e 0 2 (q ^ (2 * a)) = _
      rw [hc, e0, show -(-powZ (-(q : Int)) 2) = (q : Int) * (q : Int) by
        show -(-((-(q : Int)) * ((-(q : Int)) * 1))) = _; generalize (q : Int) = Q; lib_int]
    · show comp k e 0 2 (q ^ (2 * a + 1)) = 0
      rw [hc, e1']
  have hB : (-(q : Int)) * (-(q : Int)) = (q : Int) * (q : Int) := by generalize (q : Int) = Q; lib_int
  obtain ⟨g0, g1⟩ := geo_conv _ _ _ hf hB s
  rw [e1, e1]
  exact ⟨g0, g1⟩

end LibASym2Inert

#print axioms LibASym2Inert.geo_conv
#print axioms LibASym2Inert.sym2_inert_pow

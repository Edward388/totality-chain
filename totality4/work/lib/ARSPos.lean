/-
  lib/ARSPos.lean — T46 shared library (G2650, for agent1 (positivity from Rankin–Selberg, Landau-type arguments)):
    NN              z = (N : Int) for some N : Nat     (nonnegativity without Int order lemmas)
    nn_sum          a list sum of nonnegative values is nonnegative
    dconv_nn        f, g ≥ 0 ⇒ f ⋆ g ≥ 0
    nu_nn, rsL_nn   ν ≥ 0, (a² ⋆ ν)(n) ≥ 0
    sym2_pos        class number one, d ∤ n:  Σ_{m | n} a_{Sym² f}(m) · (n/m) ≥ 0      (from L(f×f)ζ(2s−2) = ζ(s−1)L(Sym² f))
    sym2_pos7, sym2_pos163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARSGlobal2
import lib.ARamanujan

namespace LibARSPos
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym2L LibASymNL LibASymNQ LibASym3G LibASymNG LibAChi LibInertA LibDirConv LibDirConvPow LibAJMult2 LibAMult
  LibSum LibARSGlobal LibSqInd LibARamanujan LibASymNE LibAEuler LibAHeckeRel LibARSGlobal2 LibDivSum

def NN (z : Int) : Prop := ∃ N : Nat, z = (N : Int)

theorem nn_sum (f : Nat → Int) (h : ∀ x, NN (f x)) : ∀ l, NN (sum (toSemi intR) f l)
  | [] => ⟨0, rfl⟩
  | a :: l => by
    obtain ⟨N, hN⟩ := h a
    obtain ⟨M, hM⟩ := nn_sum f h l
    refine ⟨N + M, ?_⟩
    show (toSemi intR).add (f a) (sum (toSemi intR) f l) = _
    rw [hN, hM]; rfl

theorem dconv_nn (f g : Nat → Int) (hf : ∀ x, NN (f x)) (hg : ∀ x, NN (g x)) (n : Nat) : NN (dconv intR f g n) := by
  unfold dconv
  apply nn_sum
  intro d
  obtain ⟨N, hN⟩ := hf d
  obtain ⟨M, hM⟩ := hg (cof n d)
  refine ⟨N * M, ?_⟩
  show intR.mul (f d) (g (cof n d)) = _
  rw [hN, hM]; rfl

theorem nu_nn (n : Nat) : NN (nu n) := by
  cases hs : sqb n n with
  | true => exact ⟨n, by unfold nu; rw [hs]⟩
  | false => exact ⟨0, by unfold nu; rw [hs]; rfl⟩

theorem rsL_nn (k e n : Nat) : NN (rsL k e n) :=
  dconv_nn _ _ (fun x => ⟨_, (natAbs_mul_self' (aZ k e x)).symm⟩) nu_nn n

/-- **Positivity of ζ(s−1)L(Sym² f) away from d.** -/
theorem sym2_pos (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (h2 : 2 ≠ e + 1)
    (n : Nat) (hn0 : 0 < n) (hd : ¬ (e + 1) ∣ n) : NN (dconv intR (gEf k e 0 1) idN n) := by
  have h := rs_global k e h1d hp hn hpm hK hE hM hMJ hDich h2 n hn0 hd
  show NN (rsR k e n)
  rw [← h]; exact rsL_nn k e n

open LibNormAll in
theorem sym2_pos7 (n : Nat) (hn0 : 0 < n) (hd : ¬ 7 ∣ n) : NN (dconv intR (gEf 0 6 0 1) idN n) := by
  have h := rs_global7 n hn0 hd
  show NN (rsR 0 6 n); rw [← h]; exact rsL_nn 0 6 n

theorem sym2_pos163 (n : Nat) (hn0 : 0 < n) (hd : ¬ 163 ∣ n) : NN (dconv intR (gEf 39 162 0 1) idN n) := by
  have h := rs_global163 n hn0 hd
  show NN (rsR 39 162 n); rw [← h]; exact rsL_nn 39 162 n

end LibARSPos

#print axioms LibARSPos.nn_sum
#print axioms LibARSPos.dconv_nn
#print axioms LibARSPos.nu_nn
#print axioms LibARSPos.rsL_nn
#print axioms LibARSPos.sym2_pos
#print axioms LibARSPos.sym2_pos7
#print axioms LibARSPos.sym2_pos163

/-
  lib/ASelfTwist.lean — T46 shared library (G2615, for agent1 (CM forms have self-twist: f ⊗ χ_d = f)):
    powZ_one         1^i = 1
    negone_even      (−1)^{2i} = 1
    twist_pow        p prime ≠ d (split or inert):  χ_d(p^m) aZ(p^m) = aZ(p^m)
    self_twist       class number one, every prime split or inert:  d ∤ n ⇒ χ_d(n) aZ(n) = aZ(n)
    self_twist7, self_twist163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ARSGlobal2
import lib.ARSPair2
import lib.AOrdIff

namespace LibASelfTwist
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibHeckeS LibAJRec LibAHeckeJ LibARat
  LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAPn LibFactorStrict
  LibASym3L LibASym3G LibAChi LibInertA LibDirConv LibDirConvPow LibAJMult2 LibAMult
  LibAHeckeRel LibAEuler LibARSGlobal LibARSGlobal2 LibARSPair2 LibNormSplit

theorem powZ_one : ∀ i, powZ (1 : Int) i = 1
  | 0 => rfl
  | i + 1 => by show 1 * powZ 1 i = 1; rw [powZ_one i]; lib_int

theorem negone_even (i : Nat) : powZ (-1 : Int) (2 * i) = 1 := by
  rw [← powZ_sq, show (-1 : Int) * -1 = 1 by lib_int, powZ_one]

theorem twist_pow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hDich : Dich ((k + 2 : Nat) : Int)) {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (m : Nat) :
    chiD k e (p ^ m) * aZ k e (p ^ m) = aZ k e (p ^ m) := by
  have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => by
    cases hpP.2 (e + 1) (idv_natAbs h) with
    | inl h' => rw [h'] at h1d; exact Nat.lt_irrefl 1 h1d
    | inr h' => exact hpd h'.symm
  cases hDich p hpP with
  | inl hs =>
    obtain ⟨π, hπ⟩ := hs
    obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
    obtain ⟨x, y⟩ := π'
    rw [chiD_split k e h1d hp hn hpm hK hpP hpd x y hπ'N hπ'n m]
    generalize aZ k e (p ^ m) = A; lib_int
  | inr hI =>
    rw [chiD_inert k e h1d hp hn hpm hK hpP hI hqd (hneg_of_euler k e h1d hn hE hpP hI hpd) m]
    have hv : aZ k e (p ^ m) = V 0 (p : Int) m := by
      rw [← pN_pow, aZ_pow_all k e h1d hn hE p hpP hpd m, aZ_inert k e p hpP.1 hI]
    rw [hv]
    obtain ⟨i, h⟩ := LibARSGlobal.parity m
    cases h with
    | inl h => rw [h, negone_even]; generalize V 0 (p : Int) (2 * i) = A; lib_int
    | inr h => rw [h, (LibAOrdIff.v0_even (p : Int) i).2]; generalize powZ (-1) (2 * i + 1) = A; lib_int

/-- **CM forms are their own χ_d-twist** (away from d). -/
theorem self_twist (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hMJ : MultJStmt k e 0) (hDich : Dich ((k + 2 : Nat) : Int)) (h2 : 2 ≠ e + 1) :
    ∀ n, 0 < n → ¬ (e + 1) ∣ n → chiD k e n * aZ k e n = aZ k e n := fun n hn0 hd =>
  mult_unique_away (e + 1) (fun n => chiD k e n * aZ k e n) (aZ k e)
    (mul_mult _ _ (chiD_mult k e hK hMJ) (aZ_mult' k e hK hM)) (aZ_mult' k e hK hM)
    (twist_pow k e h1d hp hn hpm hK hE hDich LibMultUnique.prime2 h2 0)
    (fun _ j hpP hpd => twist_pow k e h1d hp hn hpm hK hE hDich hpP hpd (j + 1)) n n (Nat.le_refl n) hn0 hd

open LibNormAll in
theorem self_twist7 : ∀ n, 0 < n → ¬ 7 ∣ n → chiD 0 6 n * aZ 0 6 n = aZ 0 6 n :=
  self_twist 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 (amultJ7 0) dich7 (by decide)

theorem self_twist163 : ∀ n, 0 < n → ¬ 163 ∣ n → chiD 39 162 n * aZ 39 162 n = aZ 39 162 n :=
  self_twist 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163 (amultJ163 0)
    (dich_Kodd 19 LibRepClassOne.rep163) (by decide)

end LibASelfTwist

#print axioms LibASelfTwist.powZ_one
#print axioms LibASelfTwist.negone_even
#print axioms LibASelfTwist.twist_pow
#print axioms LibASelfTwist.self_twist
#print axioms LibASelfTwist.self_twist7
#print axioms LibASelfTwist.self_twist163

/-
  lib/ASymSplitPow.lean — T46 shared library (G2685, for agent1 (all symmetric powers at split prime powers)):
    cv_mod_l        f(0) = 1, P | f(t+1), P | g(m)  ⇒  P | (f ∗ g)(m)          (m ≥ 1, via cv_comm and cv_mod)
    gEf_pdvd        p | gEf_{i+1,r}(p^{j+1})
    gOf_pdvd        p | gOf_{i+1,r}(p^{j+1})
    symE_split_pow  split p:  a_{Sym^{2r} f}(p^m) ≠ 0       (r ≥ 1; ≡ (L_{2r})^m mod p)
    symO_split_pow  split p:  a_{Sym^{2r+1} f}(p^m) ≠ 0     (≡ (L_{2r+1})^m mod p)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymOddPrime

namespace LibASymSplitPow
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD LibASym2Supp LibASymNPrime LibASymOddPrime LibASym3Supp

theorem cv_mod_l (P : Int) (f g : Nat → Int) (h0 : f 0 = 1) (hf : ∀ t, IDv P (f (t + 1))) (j : Nat)
    (hg : IDv P (g (j + 1))) : IDv P (cv intR f g (j + 1)) := by
  rw [cv_comm intR]
  obtain ⟨X, hX⟩ := cv_mod P f h0 hf (j + 1) g
  obtain ⟨c, hc⟩ := hg
  exact ⟨c + X, by rw [hX, hc]; generalize P = Q; lib_int⟩

theorem pow_pdvd (p : Nat) (j : Nat) : IDv (p : Int) (((p ^ (j + 1) : Nat) : Int)) :=
  ⟨((p ^ j : Nat) : Int), by
    show ((p ^ j * p : Nat) : Int) = (p : Int) * ((p ^ j : Nat) : Int)
    show ((p ^ j : Nat) : Int) * (p : Int) = _; generalize (p : Int) = A; generalize ((p ^ j : Nat) : Int) = B; lib_int⟩

theorem comp_pdvd (k e : Nat) (p : Nat) (i j t : Nat) : IDv (p : Int) (comp k e (i + 1) j (p ^ (t + 1))) := by
  obtain ⟨c, hc⟩ := pow_pdvd p t
  exact ⟨c * powZ ((p ^ (t + 1) : Nat) : Int) i * (aJ k e j (p ^ (t + 1))).1, by
    show ((p ^ (t + 1) : Nat) : Int) * powZ ((p ^ (t + 1) : Nat) : Int) i * (aJ k e j (p ^ (t + 1))).1 = _
    rw [hc]; generalize powZ (((p : Int) * c)) i = A; generalize (aJ k e j (p ^ (t + 1))).1 = B
    generalize (p : Int) = P; lib_int⟩

theorem comp0_one (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) (i j : Nat) (p : Nat) :
    comp k e i j (p ^ 0) = 1 := by rw [Nat.pow_zero]; exact comp_one k e h1d hn i j

theorem gEf_pdvd (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) {p : Nat} (hpP : LibPrimePow.Prime p) :
    ∀ r i j, IDv (p : Int) (gEf k e (i + 1) r (p ^ (j + 1)))
  | 0, i, j => by
    obtain ⟨c, hc⟩ := pow_pdvd p j
    exact ⟨chiD k e (p ^ (j + 1)) * c * powZ (chiD k e (p ^ (j + 1)) * ((p ^ (j + 1) : Nat) : Int)) i, by
      show chiD k e (p ^ (j + 1)) * ((p ^ (j + 1) : Nat) : Int) * powZ (chiD k e (p ^ (j + 1)) * ((p ^ (j + 1) : Nat) : Int)) i = _
      generalize powZ (chiD k e (p ^ (j + 1)) * ((p ^ (j + 1) : Nat) : Int)) i = A
      rw [hc]; generalize chiD k e (p ^ (j + 1)) = B; generalize (p : Int) = P; lib_int⟩
  | r + 1, i, j => by
    show IDv (p : Int) (dconv intR (comp k e (i + 1) (2 * (r + 1))) (gEf k e (i + 1 + 1) r) (p ^ (j + 1)))
    rw [dconv_pow intR hpP]
    exact cv_mod_l (p : Int) _ _ (comp0_one k e h1d hn _ _ p) (fun t => comp_pdvd k e p i _ t) j
      (gEf_pdvd k e h1d hn hpP r (i + 1) j)

theorem gOf_pdvd (k e : Nat) (h1d : 1 < e + 1) (hn : negT (e + 1) = true) {p : Nat} (hpP : LibPrimePow.Prime p) :
    ∀ r i j, IDv (p : Int) (gOf k e (i + 1) r (p ^ (j + 1)))
  | 0, i, j => comp_pdvd k e p i 1 j
  | r + 1, i, j => by
    show IDv (p : Int) (dconv intR (comp k e (i + 1) (2 * (r + 1) + 1)) (gOf k e (i + 1 + 1) r) (p ^ (j + 1)))
    rw [dconv_pow intR hpP]
    exact cv_mod_l (p : Int) _ _ (comp0_one k e h1d hn _ _ p) (fun t => comp_pdvd k e p i _ t) j
      (gOf_pdvd k e h1d hn hpP r (i + 1) j)

/-- From `value = aJ_J(p^m) + p X` to nonvanishing at a split prime. -/
theorem split_core (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (J m : Nat)
    (v X : Int) (hv : v = (aJ k e (J + 1) (p ^ m)).1 + (p : Int) * X) : v ≠ 0 := by
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ)
  have hord := ordinary k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ
  rw [ea] at hord
  have ht : ¬ p ∣ (2 * x + y).natAbs := fun h => hord (natAbs_idv h)
  have hL := ndvd_lucas hpP.2 hpP.1 ht J
  have hV : (aJ k e (J + 1) (p ^ m)).1 = V (lucas (2 * x + y) (p : Int) (J + 1)) ((p ^ (J + 1) : Nat) : Int) m := by
    rw [← pN_pow, aJ_pow k e (J + 1) h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ m, powI_nat]
  obtain ⟨c, hc⟩ := LibAFrobCong.v_cong (lucas (2 * x + y) (p : Int) (J + 1)) ((p ^ (J + 1) : Nat) : Int) m
  obtain ⟨b, hb⟩ := pow_pdvd p J
  rw [hv, hV]
  intro h0
  have hdv : IDv (p : Int) (powZ (lucas (2 * x + y) (p : Int) (J + 1)) m) := ⟨-(X + b * c), by
    have e3 : powZ (lucas (2 * x + y) (p : Int) (J + 1)) m =
        (V (lucas (2 * x + y) (p : Int) (J + 1)) ((p ^ (J + 1) : Nat) : Int) m + (p : Int) * X) - (p : Int) * X -
        (V (lucas (2 * x + y) (p : Int) (J + 1)) ((p ^ (J + 1) : Nat) : Int) m - powZ (lucas (2 * x + y) (p : Int) (J + 1)) m) := by
      generalize V (lucas (2 * x + y) (p : Int) (J + 1)) ((p ^ (J + 1) : Nat) : Int) m = A
      generalize powZ (lucas (2 * x + y) (p : Int) (J + 1)) m = B; generalize (p : Int) * X = C; lib_int
    rw [e3, h0, hc, hb]; generalize (p : Int) = P; lib_int⟩
  have h2 := idv_natAbs hdv
  rw [natAbs_powZ] at h2
  exact LibASymCoef.not_dvd_pow hpP.2 hpP.1 hL m h2

/-- **Odd symmetric powers at split prime powers.** -/
theorem symO_split_pow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (r m : Nat) :
    gOf k e 0 r (p ^ m) ≠ 0 := by
  cases r with
  | zero =>
    refine split_core k e h1d hp hn hpm hK hpP hpd x y hxy hπ 0 m _ 0 ?_
    show powZ ((p ^ m : Nat) : Int) 0 * (aJ k e 1 (p ^ m)).1 = _
    generalize (aJ k e 1 (p ^ m)).1 = A; generalize (p : Int) = P; show 1 * A = A + P * 0; lib_int
  | succ r =>
    have e1 : gOf k e 0 (r + 1) (p ^ m) =
        cv intR (fun t => comp k e 0 (2 * (r + 1) + 1) (p ^ t)) (fun t => gOf k e (0 + 1) r (p ^ t)) m := by
      show dconv intR (comp k e 0 (2 * (r + 1) + 1)) (gOf k e (0 + 1) r) (p ^ m) = _
      rw [dconv_pow intR hpP]
    obtain ⟨X, hX⟩ := cv_mod (p : Int) (fun t => gOf k e (0 + 1) r (p ^ t))
      (by rw [Nat.pow_zero]; exact gOf_one k e h1d hn r 1) (fun j => gOf_pdvd k e h1d hn hpP r 0 j) m
      (fun t => comp k e 0 (2 * (r + 1) + 1) (p ^ t))
    refine split_core k e h1d hp hn hpm hK hpP hpd x y hxy hπ (2 * r + 2) m _ X ?_
    rw [e1, hX]
    show powZ ((p ^ m : Nat) : Int) 0 * (aJ k e (2 * (r + 1) + 1) (p ^ m)).1 + _ = _
    rw [show 2 * (r + 1) + 1 = 2 * r + 2 + 1 by lib_nat]
    generalize (aJ k e (2 * r + 2 + 1) (p ^ m)).1 = A; generalize (p : Int) * X = B; show 1 * A + B = A + B; lib_int

/-- **Even symmetric powers (r ≥ 1) at split prime powers.** -/
theorem symE_split_pow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (r m : Nat) :
    gEf k e 0 (r + 1) (p ^ m) ≠ 0 := by
  have e1 : gEf k e 0 (r + 1) (p ^ m) =
      cv intR (fun t => comp k e 0 (2 * (r + 1)) (p ^ t)) (fun t => gEf k e (0 + 1) r (p ^ t)) m := by
    show dconv intR (comp k e 0 (2 * (r + 1))) (gEf k e (0 + 1) r) (p ^ m) = _
    rw [dconv_pow intR hpP]
  obtain ⟨X, hX⟩ := cv_mod (p : Int) (fun t => gEf k e (0 + 1) r (p ^ t))
    (by rw [Nat.pow_zero]; exact gEf_one k e h1d hp hn hK r 1) (fun j => gEf_pdvd k e h1d hn hpP r 0 j) m
    (fun t => comp k e 0 (2 * (r + 1)) (p ^ t))
  refine split_core k e h1d hp hn hpm hK hpP hpd x y hxy hπ (2 * r + 1) m _ X ?_
  rw [e1, hX]
  show powZ ((p ^ m : Nat) : Int) 0 * (aJ k e (2 * (r + 1)) (p ^ m)).1 + _ = _
  rw [show 2 * (r + 1) = 2 * r + 1 + 1 by lib_nat]
  generalize (aJ k e (2 * r + 1 + 1) (p ^ m)).1 = A; generalize (p : Int) * X = B; show 1 * A + B = A + B; lib_int

end LibASymSplitPow

#print axioms LibASymSplitPow.cv_mod_l
#print axioms LibASymSplitPow.pow_pdvd
#print axioms LibASymSplitPow.comp_pdvd
#print axioms LibASymSplitPow.gEf_pdvd
#print axioms LibASymSplitPow.gOf_pdvd
#print axioms LibASymSplitPow.split_core
#print axioms LibASymSplitPow.symO_split_pow
#print axioms LibASymSplitPow.symE_split_pow

#print axioms LibASymSplitPow.comp0_one

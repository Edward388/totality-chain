/-
  lib/ASym2Supp.lean — T46 shared library (G2672, for agent1 (support of the symmetric square coefficients)):
    cv_geo_mod      (f ∗ P^·)(m) = f(m) + P X                 (convolution with a geometric sequence, mod P)
    sym2_split_pow  split p:  a_{Sym² f}(p^m) ≠ 0             (≡ (t²)^m mod p, p ∤ t)
    sym2_ne_away    d ∤ n  ⇒  a_{Sym² f}(n) ≠ 0               (all primes ≠ d: split above, inert by ASym2Inert)
    sym2_support    n = d^a m, d ∤ m:  a_{Sym² f}(n) ≠ 0 ↔ a ≤ 1      (i.e. ↔ d² ∤ n)
    sym2_support7, sym2_support163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymRamD

namespace LibASym2Supp
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD

theorem cv_geo_mod (P : Int) : ∀ (m : Nat) (f : Nat → Int), ∃ X, cv intR f (powZ P) m = f m + P * X
  | 0, f => ⟨0, by show f 0 * 1 = f 0 + P * 0; generalize f 0 = A; lib_int⟩
  | m + 1, f => by
    obtain ⟨X, hX⟩ := cv_geo_mod P m (fun i => f (i + 1))
    refine ⟨f 0 * powZ P m + X, ?_⟩
    show f 0 * (P * powZ P m) + cv intR (fun i => f (i + 1)) (powZ P) m = _
    rw [hX]
    show f 0 * (P * powZ P m) + (f (m + 1) + P * X) = f (m + 1) + P * (f 0 * powZ P m + X)
    generalize f 0 = A; generalize powZ P m = B; generalize f (m + 1) = C; lib_int

/-- **Sym² at split prime powers is nonzero.** -/
theorem sym2_split_pow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    gEf k e 0 1 (p ^ m) ≠ 0 := by
  have e1 : gEf k e 0 1 (p ^ m) = cv intR (fun i => (aJ k e 2 (p ^ i)).1) (powZ (p : Int)) m := by
    show dconv intR (comp k e 0 (2 * (0 + 1))) (gEf k e (0 + 1) 0) (p ^ m) = _
    rw [dconv_pow intR hpP]
    refine cv_ext intR m _ _ _ _ (fun i => ?_) (fun j => ?_)
    · show powZ ((p ^ i : Nat) : Int) 0 * (aJ k e 2 (p ^ i)).1 = _
      generalize (aJ k e 2 (p ^ i)).1 = A; show 1 * A = A; lib_int
    · show chiD k e (p ^ j) * ((p ^ j : Nat) : Int) * 1 = powZ (p : Int) j
      rw [chiD_split k e h1d hp hn hpm hK hpP hpd x y hxy hπ j, LibASym3G.powZ_nat]
      generalize ((p ^ j : Nat) : Int) = A; lib_int
  obtain ⟨X, hX⟩ := cv_geo_mod (p : Int) m (fun i => (aJ k e 2 (p ^ i)).1)
  rw [e1, hX]
  intro h0
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ)
  have hord := ordinary k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ
  rw [ea] at hord
  have ht : ¬ p ∣ (2 * x + y).natAbs := fun h => hord (natAbs_idv h)
  have hL := ndvd_lucas hpP.2 hpP.1 ht 1
  have hV : (aJ k e 2 (p ^ m)).1 = V (lucas (2 * x + y) (p : Int) 2) ((p ^ 2 : Nat) : Int) m := by
    rw [← pN_pow, aJ_pow k e 2 h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ m, powI_nat]
  obtain ⟨c, hc⟩ := LibAFrobCong.v_cong (lucas (2 * x + y) (p : Int) 2) ((p ^ 2 : Nat) : Int) m
  have hdv : IDv (p : Int) (powZ (lucas (2 * x + y) (p : Int) 2) m) := ⟨-(X + (p : Int) * c), by
    have e2 : ((p ^ 2 : Nat) : Int) = (p : Int) * (p : Int) := by
      show ((1 * p * p : Nat) : Int) = _; rw [Nat.one_mul]; rfl
    rw [hV] at h0
    have e3 : powZ (lucas (2 * x + y) (p : Int) 2) m =
        (V (lucas (2 * x + y) (p : Int) 2) ((p ^ 2 : Nat) : Int) m + (p : Int) * X) - (p : Int) * X -
        (V (lucas (2 * x + y) (p : Int) 2) ((p ^ 2 : Nat) : Int) m - powZ (lucas (2 * x + y) (p : Int) 2) m) := by
      generalize V (lucas (2 * x + y) (p : Int) 2) ((p ^ 2 : Nat) : Int) m = A
      generalize powZ (lucas (2 * x + y) (p : Int) 2) m = B; generalize (p : Int) * X = C; lib_int
    rw [e3, h0, hc, e2]
    generalize (p : Int) = P; lib_int⟩
  have h2 := idv_natAbs hdv
  rw [natAbs_powZ] at h2
  exact LibASymCoef.not_dvd_pow hpP.2 hpP.1 (by exact hL) m h2

/-- **Sym² is nonzero away from d.** -/
theorem sym2_ne_away (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ n, 0 < n → ¬ (e + 1) ∣ n → gEf k e 0 1 n ≠ 0 := fun n hn0 hd => by
  have h := LibARSGlobal2.mult_unique_away (e + 1) (fun n => ((nzI (gEf k e 0 1 n) : Nat) : Int)) (fun _ => 1)
    (fun a b ha hb hc => by
      show ((nzI (gEf k e 0 1 (a * b)) : Nat) : Int) = ((nzI (gEf k e 0 1 a) : Nat) : Int) * ((nzI (gEf k e 0 1 b) : Nat) : Int)
      rw [gEf_mult k e hK hMJ 1 0 a b ha hb hc]
      show ((nzI (gEf k e 0 1 a * gEf k e 0 1 b) : Nat) : Int) = _
      rw [nzI_mul]; rfl)
    (fun _ _ _ _ _ => rfl)
    (by
      show ((nzI (gEf k e 0 1 1) : Nat) : Int) = 1
      have h := sym2_dpow k e h1d hp hn hK 0
      rw [Nat.pow_zero] at h; rw [h]; rfl)
    (fun p j hpP hpd => by
      show ((nzI (gEf k e 0 1 (p ^ (j + 1))) : Nat) : Int) = 1
      have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h' => by
        have := idv_natAbs h'
        cases hpP.2 (e + 1) this with
        | inl h1 => rw [h1] at h1d; exact Nat.lt_irrefl 1 h1d
        | inr h1 => exact hpd h1.symm
      have hne : gEf k e 0 1 (p ^ (j + 1)) ≠ 0 := by
        cases hDich p hpP with
        | inl hs =>
          obtain ⟨π, hπ⟩ := hs
          obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
          obtain ⟨x, y⟩ := π'
          exact sym2_split_pow k e h1d hp hn hpm hK hpP hpd x y hπ'N hπ'n (j + 1)
        | inr hI =>
          have hneg := LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd
          have hz := (int_ne_zero hpP.1)
          obtain ⟨i, hi⟩ := LibARSGlobal.parity (j + 1)
          obtain ⟨h0, h1⟩ := sym2_inert_pow k e h1d hp hn hpm hK hpP hI hqd hneg i
          have hS : ((i + 1 : Nat) : Int) ≠ 0 := fun h' => Nat.noConfusion (Int.ofNat.inj h')
          have hQ : powZ ((p : Int) * (p : Int)) i ≠ 0 := by
            apply powZ_ne_zero
            apply ne_of_nzI; rw [nzI_mul, nzI_ne _ hz.1]
          cases hi with
          | inl he =>
            rw [he, h0]; apply ne_of_nzI; rw [nzI_mul, nzI_ne _ hS, nzI_ne _ hQ]
          | inr ho =>
            rw [ho, h1]; apply ne_of_nzI; rw [nzI_mul, nzI_mul, nzI_ne _ hS, nzI_ne _ hQ, nzI_ne _ hz.2]
      rw [nzI_ne _ hne]; rfl) n n (Nat.le_refl n) hn0 hd
  intro h0
  have h' : ((nzI (gEf k e 0 1 n) : Nat) : Int) = 1 := h
  rw [h0] at h'
  exact absurd h' (fun h'' => nomatch h'')

theorem poly2_ne (a : Nat) : poly2 1 0 a ≠ 0 ↔ a ≤ 1 := by
  match a with
  | 0 => exact ⟨fun _ => Nat.zero_le 1, fun _ h => nomatch h⟩
  | 1 => exact ⟨fun _ => Nat.le_refl 1, fun _ h => nomatch h⟩
  | 2 => exact ⟨fun h => absurd rfl h, fun h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero 0)⟩
  | t + 3 => exact ⟨fun h => absurd rfl h, fun h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero (t + 1))⟩

/-- **Support of the Sym² coefficients.** -/
theorem sym2_support (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (a m : Nat) (hm : 0 < m) (hd : ¬ (e + 1) ∣ m) :
    gEf k e 0 1 ((e + 1) ^ a * m) ≠ 0 ↔ a ≤ 1 := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  have hc : Cop ((e + 1) ^ a) m := LibPrimePow.cop_pow hdP hd a
  rw [gEf_mult k e hK hMJ 1 0 _ m (LibMobiusPow.pw_pos (Nat.succ_pos e) a) hm hc]
  show gEf k e 0 1 ((e + 1) ^ a) * gEf k e 0 1 m ≠ 0 ↔ a ≤ 1
  rw [sym2_dpow k e h1d hp hn hK a]
  have hM := sym2_ne_away k e h1d hp hn hpm hK hE hMJ hDich m hm hd
  have hD : (((e + 1) ^ a : Nat) : Int) ≠ 0 := fun h' => by
    have h0 : (e + 1) ^ a = 0 := Int.ofNat.inj h'
    have := LibMobiusPow.pw_pos (Nat.succ_pos e) a
    rw [h0] at this; exact Nat.lt_irrefl 0 this
  refine ⟨fun h => (poly2_ne a).1 (fun h' => h ?_), fun h => ?_⟩
  · rw [h']
    generalize (((e + 1) ^ a : Nat) : Int) = X
    generalize gEf k e 0 1 m = Y
    lib_int
  apply ne_of_nzI
  rw [nzI_mul, nzI_mul, nzI_ne _ ((poly2_ne a).2 h), nzI_ne _ hD, nzI_ne _ hM]

open LibNormAll in
theorem sym2_support7 (a m : Nat) (hm : 0 < m) (hd : ¬ 7 ∣ m) : gEf 0 6 0 1 (7 ^ a * m) ≠ 0 ↔ a ≤ 1 :=
  sym2_support 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amultJ7 dich7 a m hm hd

theorem sym2_support163 (a m : Nat) (hm : 0 < m) (hd : ¬ 163 ∣ m) : gEf 39 162 0 1 (163 ^ a * m) ≠ 0 ↔ a ≤ 1 :=
  sym2_support 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) a m hm hd

end LibASym2Supp

#print axioms LibASym2Supp.cv_geo_mod
#print axioms LibASym2Supp.sym2_split_pow
#print axioms LibASym2Supp.sym2_ne_away
#print axioms LibASym2Supp.poly2_ne
#print axioms LibASym2Supp.sym2_support
#print axioms LibASym2Supp.sym2_support7
#print axioms LibASym2Supp.sym2_support163

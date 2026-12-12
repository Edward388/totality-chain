/-
  lib/ASym3Supp.lean — T46 shared library (G2675, for agent1 (support of the symmetric cube coefficients)):
    cv_mod          g(0) = 1, P | g(j+1)  ⇒  (f ∗ g)(m) = f(m) + P X
    sym3_split_pow  split p:  a_{Sym³ f}(p^m) ≠ 0              (≡ L₃^m mod p)
    nonvan3         class number one, every prime split or inert, all n > 0:
                      nzI (a_{Sym³ f}(n)) = nzI (aZ(n))         (Sym³ f and f have the same support)
    nonvan3_7, nonvan3_163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASym2Supp

namespace LibASym3Supp
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD LibASym2Supp

theorem cv_mod (P : Int) (g : Nat → Int) (h0 : g 0 = 1) (hg : ∀ j, IDv P (g (j + 1))) :
    ∀ (m : Nat) (f : Nat → Int), ∃ X, cv intR f g m = f m + P * X
  | 0, f => ⟨0, by show f 0 * g 0 = f 0 + P * 0; rw [h0]; generalize f 0 = A; lib_int⟩
  | m + 1, f => by
    obtain ⟨X, hX⟩ := cv_mod P g h0 hg m (fun i => f (i + 1))
    obtain ⟨c, hc⟩ := hg m
    refine ⟨f 0 * c + X, ?_⟩
    show f 0 * g (m + 1) + cv intR (fun i => f (i + 1)) g m = _
    rw [hX, hc]
    show f 0 * (P * c) + (f (m + 1) + P * X) = f (m + 1) + P * (f 0 * c + X)
    generalize f 0 = A; generalize f (m + 1) = C; lib_int

/-- **Sym³ at split prime powers is nonzero.** -/
theorem sym3_split_pow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {p : Nat} (hpP : LibPrimePow.Prime p) (hpd : p ≠ e + 1) (x y : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (hπ : Nrm (e + 1) ((k + 2 : Nat) : Int) (x, y)) (m : Nat) :
    sym3c k e (p ^ m) ≠ 0 := by
  rw [sym3c_pow k e hpP]
  obtain ⟨X, hX⟩ := cv_mod (p : Int) (fun i => powZ (p : Int) i * aZ k e (pN p i))
    (by show 1 * aZ k e 1 = 1; rw [aZ_one k e h1d hn]; rfl)
    (fun j => ⟨powZ (p : Int) j * aZ k e (pN p (j + 1)), by
      show (p : Int) * powZ (p : Int) j * aZ k e (pN p (j + 1)) = _
      generalize powZ (p : Int) j = A; generalize aZ k e (pN p (j + 1)) = B; generalize (p : Int) = P; lib_int⟩)
    m (fun i => (aJ k e 3 (pN p i)).1)
  rw [hX]
  intro h0
  have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ)
  have hord := ordinary k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ
  rw [ea] at hord
  have ht : ¬ p ∣ (2 * x + y).natAbs := fun h => hord (natAbs_idv h)
  have hL := ndvd_lucas hpP.2 hpP.1 ht 2
  have hV : (aJ k e 3 (pN p m)).1 = V (lucas (2 * x + y) (p : Int) 3) ((p ^ 3 : Nat) : Int) m := by
    rw [aJ_pow k e 3 h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hxy hπ m, powI_nat]
  obtain ⟨c, hc⟩ := LibAFrobCong.v_cong (lucas (2 * x + y) (p : Int) 3) ((p ^ 3 : Nat) : Int) m
  rw [hV] at h0
  have hdv : IDv (p : Int) (powZ (lucas (2 * x + y) (p : Int) 3) m) := ⟨-(X + (p : Int) * (p : Int) * c), by
    have e2 : ((p ^ 3 : Nat) : Int) = (p : Int) * (p : Int) * (p : Int) := by
      show ((1 * p * p * p : Nat) : Int) = _; rw [Nat.one_mul]; rfl
    have e3 : powZ (lucas (2 * x + y) (p : Int) 3) m =
        (V (lucas (2 * x + y) (p : Int) 3) ((p ^ 3 : Nat) : Int) m + (p : Int) * X) - (p : Int) * X -
        (V (lucas (2 * x + y) (p : Int) 3) ((p ^ 3 : Nat) : Int) m - powZ (lucas (2 * x + y) (p : Int) 3) m) := by
      generalize V (lucas (2 * x + y) (p : Int) 3) ((p ^ 3 : Nat) : Int) m = A
      generalize powZ (lucas (2 * x + y) (p : Int) 3) m = B; generalize (p : Int) * X = C; lib_int
    rw [e3, h0, hc, e2]
    generalize (p : Int) = P; lib_int⟩
  have h2 := idv_natAbs hdv
  rw [natAbs_powZ] at h2
  exact LibASymCoef.not_dvd_pow hpP.2 hpP.1 hL m h2

/-- **Sym³ f and f have the same support.** -/
theorem nonvan3 (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) :
    ∀ n, 0 < n → nzI (sym3c k e n) = nzI (aZ k e n) := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  refine mult_eq_nat (fun n => nzI (sym3c k e n)) (fun n => nzI (aZ k e n))
    (nz_mult (sym3c k e) (sym3c_mult k e hK hM (hMJ 3)))
    (nz_mult (aZ k e) (fun a b ha _ hc => aZ_mult k e hK hM a b ha hc)) ?_ ?_
  · show nzI (sym3c k e 1) = nzI (aZ k e 1)
    have h := sym3c_pow k e hdP 0
    rw [Nat.pow_zero] at h
    rw [h, aZ_one k e h1d hn]
    show nzI ((aJ k e 3 (pN (e + 1) 0)).1 * (powZ ((e + 1 : Nat) : Int) 0 * aZ k e (pN (e + 1) 0))) = nzI 1
    show nzI ((aJ k e 3 1).1 * (1 * aZ k e 1)) = nzI 1
    rw [aJ_one' k e 3 h1d hn, aZ_one k e h1d hn]; rfl
  · intro p i hpP
    show nzI (sym3c k e (p ^ (i + 1))) = nzI (aZ k e (p ^ (i + 1)))
    cases LibPrimePow.dvd_dec (e + 1) p (Nat.succ_pos e) with
    | inl hdp =>
      have hpd : p = e + 1 := by
        cases hpP.2 (e + 1) hdp with
        | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
        | inr h => exact h.symm
      have hz : aZ k e (p ^ (i + 1)) = 0 := by
        rw [show p ^ (i + 1) = (e + 1) * p ^ i by rw [hpd]; exact Nat.mul_comm _ _]
        exact td k e hdP.2 hK _
      rw [hz, hpd, sym3_dpow k e h1d hp hn hK i]
    | inr hndp =>
      have hpd : p ≠ e + 1 := fun h => hndp ⟨1, by rw [h, Nat.mul_one]⟩
      have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => hndp (idv_natAbs h)
      cases hDich p hpP with
      | inl hs =>
        obtain ⟨π, hπ⟩ := hs
        obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
        obtain ⟨x, y⟩ := π'
        have ha : aZ k e (p ^ (i + 1)) ≠ 0 := by
          rw [← pN_pow]; exact split_ne_zero k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n (i + 1)
        rw [nzI_ne _ (sym3_split_pow k e h1d hp hn hpm hK hpP hpd x y hπ'N hπ'n (i + 1)), nzI_ne _ ha]
      | inr hI =>
        have hneg := LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd
        obtain ⟨t, ht⟩ := LibARSGlobal.parity (i + 1)
        have hv := inert_even_ne_zero k e h1d hp hn hpm hK p hpP.1 hI hqd hneg t
        obtain ⟨s0, s1⟩ := sym3_inert_pow k e h1d hp hn hpm hK hpP hI hqd hneg t
        have hz := int_ne_zero hpP.1
        cases ht with
        | inl he =>
          have hS : ((t + 1 : Nat) : Int) ≠ 0 := fun h' => Nat.noConfusion (Int.ofNat.inj h')
          have hQ : (p : Int) * (p : Int) * -(p : Int) ≠ 0 := by
            apply ne_of_nzI; rw [nzI_mul, nzI_mul, nzI_ne _ hz.1, nzI_ne _ hz.2]
          rw [he, s0, ← pN_pow, nzI_mul, nzI_ne _ hS, nzI_ne _ (powZ_ne_zero hQ t), nzI_ne _ hv.2.1]
        | inr ho =>
          rw [ho, s1, ← pN_pow, hv.2.2]

open LibNormAll in
theorem nonvan3_7 (n : Nat) (hn0 : 0 < n) : nzI (sym3c 0 6 n) = nzI (aZ 0 6 n) :=
  nonvan3 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 amultJ7 dich7 n hn0

theorem nonvan3_163 (n : Nat) (hn0 : 0 < n) : nzI (sym3c 39 162 n) = nzI (aZ 39 162 n) :=
  nonvan3 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) n hn0

end LibASym3Supp

#print axioms LibASym3Supp.cv_mod
#print axioms LibASym3Supp.sym3_split_pow
#print axioms LibASym3Supp.nonvan3
#print axioms LibASym3Supp.nonvan3_7
#print axioms LibASym3Supp.nonvan3_163

/-
  lib/AJNonVan.lean — T46 shared library (G2652, for agent1 (support of the Hecke character power coefficients)):
    ndvd_lucas      p ∤ t ⇒ p ∤ L_{j+1}(t, p)                  (L_{j+1} ≡ t^{j+1} mod p)
    ndvd_V          p ∤ L ⇒ V_m(L, p^{j+1}) ≠ 0                (V_m ≡ L^m mod p^{j+1})
    int_ne_zero     1 < p ⇒ (p : Int) ≠ 0, −p ≠ 0
    nonvanJ         class number one, every prime split or inert, every j ≥ 1, all n > 0:
                      nzI (aJ_j(n)) = nzI (aZ(n))        (ψ^j and ψ have the same support)
    nonvanJ7, nonvanJ163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ANonVan
import lib.ARamGen

namespace LibAJNonVan
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L

theorem ndvd_lucas {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) {t : Int} (ht : ¬ p ∣ t.natAbs) (J : Nat) :
    ¬ p ∣ (lucas t (p : Int) (J + 1)).natAbs := fun h => by
  obtain ⟨c, hc⟩ := LibAFrobCong.lucas_cong t (p : Int) J
  obtain ⟨b, hb⟩ := natAbs_idv h
  have hdv : IDv (p : Int) (powZ t (J + 1)) := ⟨b - c, by
    have e1 : powZ t (J + 1) = lucas t (p : Int) (J + 1) - (lucas t (p : Int) (J + 1) - powZ t (J + 1)) := by
      generalize lucas t (p : Int) (J + 1) = A; generalize powZ t (J + 1) = B; lib_int
    rw [e1, hc, hb]; lib_int⟩
  have h2 := idv_natAbs hdv
  rw [natAbs_powZ] at h2
  exact LibASymCoef.not_dvd_pow hP hp1 ht (J + 1) h2

theorem ndvd_V {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (hp1 : 1 < p) {L : Int} (hL : ¬ p ∣ L.natAbs) (J m : Nat) :
    V L ((p ^ (J + 1) : Nat) : Int) m ≠ 0 := fun h0 => by
  obtain ⟨c, hc⟩ := LibAFrobCong.v_cong L ((p ^ (J + 1) : Nat) : Int) m
  rw [h0] at hc
  have hdv : IDv (p : Int) (powZ L m) := ⟨-(((p ^ J : Nat) : Int) * c), by
    have e : ((p ^ (J + 1) : Nat) : Int) = ((p ^ J : Nat) : Int) * (p : Int) := rfl
    rw [e] at hc
    have e2 : powZ L m = -((0 : Int) - powZ L m) := by generalize powZ L m = B; lib_int
    rw [e2, hc]
    generalize ((p ^ J : Nat) : Int) = X; generalize (p : Int) = Y; lib_int⟩
  have h2 := idv_natAbs hdv
  rw [natAbs_powZ] at h2
  exact LibASymCoef.not_dvd_pow hP hp1 hL m h2

theorem int_ne_zero {p : Nat} (hp1 : 1 < p) : (p : Int) ≠ 0 ∧ -(p : Int) ≠ 0 := by
  have h : (p : Int) ≠ 0 := fun h => by
    have : p = 0 := Int.ofNat.inj h
    rw [this] at hp1; exact Nat.not_succ_le_zero 1 hp1
  refine ⟨h, fun h' => h ?_⟩
  rw [show (p : Int) = -(-(p : Int)) by lib_int, h']; rfl

/-- **ψ^j and ψ have the same support.** -/
theorem nonvanJ (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (J : Nat) :
    ∀ n, 0 < n → nzI (aJ k e (J + 1) n).1 = nzI (aZ k e n) := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  have hd0 : 0 < e + 1 := Nat.succ_pos e
  refine mult_eq_nat (fun n => nzI (aJ k e (J + 1) n).1) (fun n => nzI (aZ k e n))
    (nz_mult (fun n => (aJ k e (J + 1) n).1) (aJ_mult_int k e (J + 1) hK (hMJ (J + 1))))
    (nz_mult (aZ k e) (fun a b ha _ hc => aZ_mult k e hK hM a b ha hc)) ?_ ?_
  · show nzI (aJ k e (J + 1) 1).1 = nzI (aZ k e 1)
    rw [aJ_one' k e (J + 1) h1d hn, aZ_one k e h1d hn]
  · intro p i hpP
    show nzI (aJ k e (J + 1) (p ^ (i + 1))).1 = nzI (aZ k e (p ^ (i + 1)))
    cases LibPrimePow.dvd_dec (e + 1) p hd0 with
    | inl hdp =>
      have hpd : p = e + 1 := by
        cases hpP.2 (e + 1) hdp with
        | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
        | inr h => exact h.symm
      have hz : aZ k e (p ^ (i + 1)) = 0 := by
        rw [show p ^ (i + 1) = (e + 1) * p ^ i by rw [hpd]; exact Nat.mul_comm _ _]
        exact td k e hdP.2 hK _
      have hdv : IDv ((e + 1 : Nat) : Int) ((p ^ (i + 1) : Nat) : Int) :=
        ⟨((p ^ i : Nat) : Int), by rw [hpd]; show (((e + 1) ^ i * (e + 1) : Nat) : Int) = (((e + 1) * (e + 1) ^ i : Nat) : Int); rw [Nat.mul_comm]⟩
      rw [hz, aJ_ram k e (J + 1) hdP.2 hK _ hdv]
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
        have ea : aZ k e p = 2 * x + y := congrArg Prod.fst (a_split k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n)
        have hord := ordinary k e h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n
        rw [ea] at hord
        have ht : ¬ p ∣ (2 * x + y).natAbs := fun h => hord (natAbs_idv h)
        have hL := ndvd_lucas hpP.2 hpP.1 ht J
        have hj : (aJ k e (J + 1) (p ^ (i + 1))).1 ≠ 0 := by
          rw [← pN_pow, aJ_pow k e (J + 1) h1d hp hn hpm hK hpP.2 hpP.1 hpd x y hπ'N hπ'n (i + 1), powI_nat]
          exact ndvd_V hpP.2 hpP.1 hL J (i + 1)
        rw [nzI_ne _ hj, nzI_ne _ ha]
      | inr hI =>
        have hneg := LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd
        have hVj := aJ_inert_Vj k e (J + 1) h1d hp hn hpm hK p hpP.1 hI hqd hneg
        obtain ⟨t, ht⟩ := LibARSGlobal.parity (i + 1)
        have hv := inert_even_ne_zero k e h1d hp hn hpm hK p hpP.1 hI hqd hneg t
        obtain ⟨e0, e1⟩ := v0_even (-powZ (-(p : Int)) (J + 1)) t
        cases ht with
        | inl he =>
          have hj : (aJ k e (J + 1) (p ^ (i + 1))).1 ≠ 0 := by
            rw [← pN_pow, hVj, he, e0]
            apply powZ_ne_zero
            rw [show -(-powZ (-(p : Int)) (J + 1)) = powZ (-(p : Int)) (J + 1) by
              generalize powZ (-(p : Int)) (J + 1) = Z; lib_int]
            exact powZ_ne_zero (int_ne_zero hpP.1).2 (J + 1)
          rw [nzI_ne _ hj, he, ← pN_pow, nzI_ne _ hv.2.1]
        | inr ho =>
          rw [← pN_pow, hVj, ho, e1, hv.2.2]

open LibNormAll in
theorem nonvanJ7 (J n : Nat) (hn0 : 0 < n) : nzI (aJ 0 6 (J + 1) n).1 = nzI (aZ 0 6 n) :=
  nonvanJ 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 amultJ7 dich7 J n hn0

theorem nonvanJ163 (J n : Nat) (hn0 : 0 < n) : nzI (aJ 39 162 (J + 1) n).1 = nzI (aZ 39 162 n) :=
  nonvanJ 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) J n hn0

end LibAJNonVan

#print axioms LibAJNonVan.ndvd_lucas
#print axioms LibAJNonVan.ndvd_V
#print axioms LibAJNonVan.int_ne_zero
#print axioms LibAJNonVan.nonvanJ
#print axioms LibAJNonVan.nonvanJ7
#print axioms LibAJNonVan.nonvanJ163

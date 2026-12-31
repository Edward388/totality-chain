/-
  lib/ASymOddSupp.lean — T46 shared library (G2687–G2688, for agent1 (support of all odd symmetric powers)):
    AltP            f(2a) = (−1)^a N_a with N_a ≥ 1 (N_a : Nat), f(2a+1) = 0
    alt_conv        AltP f, AltP g  ⇒  AltP (f ∗ g)                      (no cancellation: all terms share the sign)
    comp_alt        inert q, j odd:  t ↦ comp_{i,j}(q^t) satisfies AltP
    gOf_alt         inert q:  t ↦ gOf_{i,r}(q^t) satisfies AltP
    gOf_dpow        gOf_{i,r}(d^{m+1}) = 0
    nonvanO         class number one, every prime split or inert, every r, all n > 0:
                      nzI (a_{Sym^{2r+1} f}(n)) = nzI (aZ(n))
    nonvanO7, nonvanO163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymSplitPow

namespace LibASymOddSupp
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD LibASym2Supp LibASymNPrime LibASymOddPrime LibASym3Supp LibASymSplitPow

def AltP (f : Nat → Int) : Prop :=
  ∀ a, f (2 * a + 1) = 0 ∧ ∃ N : Nat, 0 < N ∧ f (2 * a) = powZ (-1) a * (N : Int)

theorem alt_shift2 (f : Nat → Int) (hf : AltP f) : AltP (fun i => -f (i + 2)) := fun a => by
  obtain ⟨o, N, hN, hE⟩ := hf (a + 1)
  refine ⟨?_, N, hN, ?_⟩
  · show -f (2 * a + 1 + 2) = 0
    rw [show 2 * a + 1 + 2 = 2 * (a + 1) + 1 by lib_nat, o]; rfl
  · show -f (2 * a + 2) = _
    rw [show 2 * a + 2 = 2 * (a + 1) by lib_nat, hE]
    show -((-1) * powZ (-1) a * (N : Int)) = _
    generalize powZ (-1 : Int) a = P; generalize (N : Int) = M; lib_int

theorem cv_neg (k : Nat) (f g : Nat → Int) : cv intR (fun i => -f (i + 2)) g k = -cv intR (fun i => f (i + 2)) g k := by
  have h := cv_smul (-1) k (fun i => f (i + 2)) g
  rw [cv_ext intR k (fun i => -f (i + 2)) (fun i => -1 * f (i + 2)) g g
    (fun i => by generalize f (i + 2) = X; show -X = -1 * X; lib_int) (fun _ => rfl), h]
  generalize cv intR (fun i => f (i + 2)) g k = Z; lib_int

theorem cv_two (k : Nat) (f g : Nat → Int) :
    cv intR f g (k + 2) = f 0 * g (k + 2) + f 1 * g (k + 1) + cv intR (fun i => f (i + 2)) g k := by
  show f 0 * g (k + 2) + (f (0 + 1) * g (k + 1) + cv intR (fun i => f (i + 1 + 1)) g k) = _
  generalize f 0 * g (k + 2) = A; generalize f (0 + 1) * g (k + 1) = B
  generalize cv intR (fun i => f (i + 1 + 1)) g k = C; lib_int

theorem pos_add {A B : Nat} (hA : 0 < A) : 0 < A + B := Nat.lt_of_lt_of_le hA (Nat.le_add_right A B)

/-- **Sign-alternating even sequences are closed under convolution.** -/
theorem alt_conv (g : Nat → Int) (hg : AltP g) : ∀ s (f : Nat → Int), AltP f →
    cv intR f g (2 * s + 1) = 0 ∧ ∃ M : Nat, 0 < M ∧ cv intR f g (2 * s) = powZ (-1) s * (M : Int)
  | 0, f, hf => by
    obtain ⟨fo, N, hN, fe⟩ := hf 0
    obtain ⟨go, K, hK, ge⟩ := hg 0
    refine ⟨?_, N * K, Nat.mul_pos hN hK, ?_⟩
    · show f 0 * g (2 * 0 + 1) + (f (2 * 0 + 1) * g 0) = 0
      rw [fo, go]; generalize f 0 = A; generalize g 0 = B; lib_int
    · show f (2 * 0) * g (2 * 0) = _
      rw [fe, ge]; show (1 : Int) * (N : Int) * (1 * (K : Int)) = 1 * ((N * K : Nat) : Int)
      show (1 : Int) * (N : Int) * (1 * (K : Int)) = 1 * ((N : Int) * (K : Int))
      generalize (N : Int) = X; generalize (K : Int) = Y; lib_int
  | s + 1, f, hf => by
    obtain ⟨ih_o, M, hM, ih_e⟩ := alt_conv g hg s (fun i => -f (i + 2)) (alt_shift2 f hf)
    rw [cv_neg] at ih_o ih_e
    obtain ⟨fo, N, hN, fe⟩ := hf 0
    have f1 : f 1 = 0 := fo
    have f0 : f 0 = 1 * (N : Int) := fe
    refine ⟨?_, ?_⟩
    · obtain ⟨go, _⟩ := hg (s + 1)
      rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 2 by lib_nat, cv_two, f1]
      rw [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by lib_nat, go]
      have h0 : cv intR (fun i => f (i + 2)) g (2 * s + 1) = 0 := by
        have := ih_o; generalize cv intR (fun i => f (i + 2)) g (2 * s + 1) = Z at this ⊢
        rw [show Z = -(-Z) by lib_int, this]; rfl
      rw [h0]; generalize g (2 * s + 1 + 1) = X; generalize f 0 = Y; lib_int
    · obtain ⟨_, K, hK, ge⟩ := hg (s + 1)
      refine ⟨N * K + M, pos_add (Nat.mul_pos hN hK), ?_⟩
      rw [show 2 * (s + 1) = 2 * s + 2 by lib_nat, cv_two, f1]
      rw [show 2 * s + 2 = 2 * (s + 1) by lib_nat, ge, f0]
      have h2 : cv intR (fun i => f (i + 2)) g (2 * s) = -(powZ (-1) s * (M : Int)) := by
        have := ih_e; generalize cv intR (fun i => f (i + 2)) g (2 * s) = Z at this ⊢
        rw [show Z = -(-Z) by lib_int, this]
      rw [h2]
      show 1 * (N : Int) * ((-1) * powZ (-1) s * (K : Int)) + 0 * g (2 * s + 1) + -(powZ (-1) s * (M : Int)) =
        (-1) * powZ (-1) s * (((N : Int) * (K : Int)) + (M : Int))
      generalize powZ (-1 : Int) s = P; generalize (N : Int) = X; generalize (K : Int) = Y; generalize (M : Int) = Z
      generalize g (2 * s + 1) = W; lib_int

theorem altP_of_alt (f g : Nat → Int) (hf : AltP f) (hg : AltP g) : AltP (fun t => cv intR f g t) := fun a =>
  alt_conv g hg a f hf

theorem negpow_odd (q : Nat) (c : Nat) : powZ (-(q : Int)) (2 * c + 1) = -((q ^ (2 * c + 1) : Nat) : Int) := by
  have h1 : powZ (-1 : Int) (2 * c) = 1 := by
    rw [powZ_two]; show powZ (1 : Int) c = 1; exact powZ_one' c
  have h2 : powZ (-(q : Int)) (2 * c + 1) = powZ (-1 : Int) (2 * c + 1) * powZ (q : Int) (2 * c + 1) := by
    rw [powZ_mul']; congr 1; generalize (q : Int) = Q; lib_int
  rw [h2, powZ_nat]
  show (-1) * powZ (-1 : Int) (2 * c) * _ = _
  rw [h1]; generalize ((q ^ (2 * c + 1) : Nat) : Int) = X; lib_int

theorem neg_pow_split (M : Int) (a : Nat) : powZ (-M) a = powZ (-1) a * powZ M a := by
  rw [powZ_mul']; congr 1; generalize M = X; lib_int

/-- Odd ψ^j-components at an inert prime alternate in sign on even powers. -/
theorem comp_alt (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (i c : Nat) : AltP (fun t => comp k e i (2 * c + 1) (q ^ t)) := fun a => by
  have hJ := aJ_inert_Vj k e (2 * c + 1) h1d hp hn hpm hK q hqP.1 hI hqd hneg
  obtain ⟨e0, e1⟩ := v0_even (-powZ (-(q : Int)) (2 * c + 1)) a
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hqP.1
  refine ⟨?_, (q ^ (2 * a)) ^ i * (q ^ (2 * c + 1)) ^ a,
    Nat.mul_pos (LibMobiusPow.pw_pos (LibMobiusPow.pw_pos hq0 _) _) (LibMobiusPow.pw_pos (LibMobiusPow.pw_pos hq0 _) _), ?_⟩
  · show powZ ((q ^ (2 * a + 1) : Nat) : Int) i * (aJ k e (2 * c + 1) (q ^ (2 * a + 1))).1 = 0
    rw [← pN_pow, hJ, e1]; generalize powZ ((pN q (2 * a + 1) : Nat) : Int) i = X; lib_int
  · show powZ ((q ^ (2 * a) : Nat) : Int) i * (aJ k e (2 * c + 1) (q ^ (2 * a))).1 = _
    rw [← pN_pow q (2 * a), hJ, e0, pN_pow, powZ_nat, negpow_odd,
      show -(-(-((q ^ (2 * c + 1) : Nat) : Int))) = -((q ^ (2 * c + 1) : Nat) : Int) by
        generalize ((q ^ (2 * c + 1) : Nat) : Int) = X; lib_int,
      neg_pow_split, powZ_nat]
    show ((q ^ (2 * a)) ^ i : Nat) * (powZ (-1 : Int) a * (((q ^ (2 * c + 1)) ^ a : Nat) : Int)) =
      powZ (-1 : Int) a * ((((q ^ (2 * a)) ^ i : Nat) : Int) * (((q ^ (2 * c + 1)) ^ a : Nat) : Int))
    generalize powZ (-1 : Int) a = P; generalize (((q ^ (2 * a)) ^ i : Nat) : Int) = A
    generalize (((q ^ (2 * c + 1)) ^ a : Nat) : Int) = B; lib_int

theorem gOf_cv (k e : Nat) {p : Nat} (hpP : LibPrimePow.Prime p) (i r t : Nat) :
    gOf k e i (r + 1) (p ^ t) =
      cv intR (fun u => comp k e i (2 * (r + 1) + 1) (p ^ u)) (fun u => gOf k e (i + 1) r (p ^ u)) t := by
  show dconv intR (comp k e i (2 * (r + 1) + 1)) (gOf k e (i + 1) r) (p ^ t) = _
  rw [dconv_pow intR hpP]

theorem gOf_alt (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) : ∀ r i, AltP (fun t => gOf k e i r (q ^ t))
  | 0, i => comp_alt k e h1d hp hn hpm hK hqP hI hqd hneg i 0
  | r + 1, i => fun a => by
    have h := altP_of_alt _ _ (comp_alt k e h1d hp hn hpm hK hqP hI hqd hneg i (r + 1))
      (gOf_alt k e h1d hp hn hpm hK hqP hI hqd hneg r (i + 1)) a
    obtain ⟨o, N, hN, ev⟩ := h
    refine ⟨?_, N, hN, ?_⟩
    · show gOf k e i (r + 1) (q ^ (2 * a + 1)) = 0
      rw [gOf_cv k e hqP]; exact o
    · show gOf k e i (r + 1) (q ^ (2 * a)) = _
      rw [gOf_cv k e hqP]; exact ev

theorem gOf_dpow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) : ∀ r i m, gOf k e i r ((e + 1) ^ (m + 1)) = 0
  | 0, i, m => by
    show powZ (((e + 1) ^ (m + 1) : Nat) : Int) i * (aJ k e 1 ((e + 1) ^ (m + 1))).1 = 0
    rw [aJ_ram k e 1 (prime_of_table h1d hp) hK _ (dpow_idv e m)]
    generalize powZ (((e + 1) ^ (m + 1) : Nat) : Int) i = X; show X * 0 = 0; lib_int
  | r + 1, i, m => by
    have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
    rw [gOf_cv k e hdP]
    obtain ⟨X, hX⟩ := cv_mod 0 (fun u => gOf k e (i + 1) r ((e + 1) ^ u))
      (by rw [Nat.pow_zero]; exact gOf_one k e h1d hn r (i + 1))
      (fun j => ⟨0, by show gOf k e (i + 1) r ((e + 1) ^ (j + 1)) = 0 * 0; rw [gOf_dpow k e h1d hp hn hK r (i + 1) j]; rfl⟩)
      (m + 1) (fun u => comp k e i (2 * (r + 1) + 1) ((e + 1) ^ u))
    rw [hX]
    show powZ (((e + 1) ^ (m + 1) : Nat) : Int) i * (aJ k e (2 * (r + 1) + 1) ((e + 1) ^ (m + 1))).1 + 0 * X = 0
    rw [aJ_ram k e _ (prime_of_table h1d hp) hK _ (dpow_idv e m)]
    generalize powZ (((e + 1) ^ (m + 1) : Nat) : Int) i = Y; show Y * 0 + 0 * X = 0; lib_int

/-- **Support of every odd symmetric power equals the support of f.** -/
theorem nonvanO (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hM : MultStmt k e) (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (r : Nat) :
    ∀ n, 0 < n → nzI (gOf k e 0 r n) = nzI (aZ k e n) := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  refine mult_eq_nat (fun n => nzI (gOf k e 0 r n)) (fun n => nzI (aZ k e n))
    (nz_mult (gOf k e 0 r) (gOf_mult k e hK hMJ r 0))
    (nz_mult (aZ k e) (fun a b ha _ hc => aZ_mult k e hK hM a b ha hc)) ?_ ?_
  · show nzI (gOf k e 0 r 1) = nzI (aZ k e 1)
    rw [gOf_one k e h1d hn r 0, aZ_one k e h1d hn]
  · intro p i hpP
    show nzI (gOf k e 0 r (p ^ (i + 1))) = nzI (aZ k e (p ^ (i + 1)))
    cases LibPrimePow.dvd_dec (e + 1) p (Nat.succ_pos e) with
    | inl hdp =>
      have hpd : p = e + 1 := by
        cases hpP.2 (e + 1) hdp with
        | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
        | inr h => exact h.symm
      have hz : aZ k e (p ^ (i + 1)) = 0 := by
        rw [show p ^ (i + 1) = (e + 1) * p ^ i by rw [hpd]; exact Nat.mul_comm _ _]
        exact td k e hdP.2 hK _
      rw [hz, hpd, gOf_dpow k e h1d hp hn hK r 0 i]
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
        rw [nzI_ne _ (symO_split_pow k e h1d hp hn hpm hK hpP hpd x y hπ'N hπ'n r (i + 1)), nzI_ne _ ha]
      | inr hI =>
        have hneg := LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd
        obtain ⟨t, ht⟩ := LibARSGlobal.parity (i + 1)
        have hv := inert_even_ne_zero k e h1d hp hn hpm hK p hpP.1 hI hqd hneg t
        obtain ⟨o, N, hN, ev⟩ := gOf_alt k e h1d hp hn hpm hK hpP hI hqd hneg r 0 t
        cases ht with
        | inl he =>
          have hNz : powZ (-1 : Int) t * (N : Int) ≠ 0 := by
            apply ne_of_nzI
            have h1 : (-1 : Int) ≠ 0 := fun h => Int.noConfusion h
            have h2 : (N : Int) ≠ 0 := fun h => by
              have : N = 0 := Int.ofNat.inj h
              rw [this] at hN; exact Nat.lt_irrefl 0 hN
            rw [nzI_mul, nzI_ne _ (powZ_ne_zero h1 t), nzI_ne _ h2]
          rw [he]
          have ev' : gOf k e 0 r (p ^ (2 * t)) = powZ (-1) t * (N : Int) := ev
          rw [ev', ← pN_pow, nzI_ne _ hNz, nzI_ne _ hv.2.1]
        | inr ho =>
          rw [ho]
          have o' : gOf k e 0 r (p ^ (2 * t + 1)) = 0 := o
          rw [o', ← pN_pow, hv.2.2]

open LibNormAll in
theorem nonvanO7 (r n : Nat) (hn0 : 0 < n) : nzI (gOf 0 6 0 r n) = nzI (aZ 0 6 n) :=
  nonvanO 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amult7 amultJ7 dich7 r n hn0

theorem nonvanO163 (r n : Nat) (hn0 : 0 < n) : nzI (gOf 39 162 0 r n) = nzI (aZ 39 162 n) :=
  nonvanO 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amult163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) r n hn0

end LibASymOddSupp

#print axioms LibASymOddSupp.alt_shift2
#print axioms LibASymOddSupp.cv_neg
#print axioms LibASymOddSupp.cv_two
#print axioms LibASymOddSupp.alt_conv
#print axioms LibASymOddSupp.altP_of_alt
#print axioms LibASymOddSupp.negpow_odd
#print axioms LibASymOddSupp.neg_pow_split
#print axioms LibASymOddSupp.comp_alt
#print axioms LibASymOddSupp.gOf_cv
#print axioms LibASymOddSupp.gOf_alt
#print axioms LibASymOddSupp.gOf_dpow
#print axioms LibASymOddSupp.nonvanO
#print axioms LibASymOddSupp.nonvanO7
#print axioms LibASymOddSupp.nonvanO163

#print axioms LibASymOddSupp.pos_add

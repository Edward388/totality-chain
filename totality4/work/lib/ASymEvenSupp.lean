/-
  lib/ASymEvenSupp.lean — T46 shared library (G2690–G2692, for agent1 (support of all even symmetric powers)):
    EvenPos, SgnP    f(2a) = N_a ≥ 1, f(2a+1) = 0;   g(t) = σ^t N_t with N_t ≥ 1
    sgn_conv         EvenPos f, SgnP σ g (σ² = 1)  ⇒  SgnP σ (f ∗ g)
    powZ_comm        (x^a)^b = (x^b)^a
    nzI_pow          nzI (X^(n+1)) = nzI X
    gEf_sgn          inert q:  t ↦ gEf_{i,r}(q^t) satisfies SgnP ((−1)^(i+r))
    gEf_dpow         gEf_{i,r}(d^m) = (χ(d^m) d^m)^(i+r)
    symE_support     class number one, every prime split or inert, all r, n > 0:
                       nzI (a_{Sym^{2r+2} f}(n)) = nzI (a_{Sym^2 f}(n))
    symE_support7, symE_support163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASymOddSupp

namespace LibASymEvenSupp
open DetChain LibNewton LibCvAlg LibInt LibAVPoly LibAWeil LibABound LibNormPiA LibDirConv LibDirConvPow
  LibARamanujan LibARamGlobal LibANzMult LibAMult LibARat LibAChi LibAHeckeAll LibAOrdIff LibAHeckeTp
  LibGcd LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibASum LibARec LibAEuler LibAHeckeRel
  LibFactorStrict LibARSPair2 LibAJMult2 LibASym3G LibAHeckeJ LibNormSplit LibAPn LibANonVan LibHeckeS LibAJRec
  LibAJInert LibASymCoef LibAOrd LibASym2L LibASymNE LibASymNG LibAJNonVan LibASym2Prime LibASym3L LibASym3Q
  LibASym3Inert LibASym2Inert LibASymRamD LibASym2Supp LibASymNPrime LibASymOddPrime LibASym3Supp LibASymSplitPow
  LibASymOddSupp

def EvenPos (f : Nat → Int) : Prop := ∀ a, f (2 * a + 1) = 0 ∧ ∃ N : Nat, 0 < N ∧ f (2 * a) = (N : Int)

def SgnP (σ : Int) (g : Nat → Int) : Prop := ∀ t, ∃ N : Nat, 0 < N ∧ g t = powZ σ t * (N : Int)

theorem evenPos_shift2 (f : Nat → Int) (hf : EvenPos f) : EvenPos (fun i => f (i + 2)) := fun a => by
  obtain ⟨o, N, hN, hE⟩ := hf (a + 1)
  refine ⟨?_, N, hN, ?_⟩
  · show f (2 * a + 1 + 2) = 0
    rw [show 2 * a + 1 + 2 = 2 * (a + 1) + 1 by lib_nat, o]
  · show f (2 * a + 2) = _
    rw [show 2 * a + 2 = 2 * (a + 1) by lib_nat, hE]

theorem pw2 (σ : Int) (hσ : σ * σ = 1) (t : Nat) : powZ σ (t + 2) = powZ σ t := by
  show σ * (σ * powZ σ t) = powZ σ t
  rw [show σ * (σ * powZ σ t) = (σ * σ) * powZ σ t by generalize powZ σ t = P; lib_int, hσ]
  generalize powZ σ t = P; lib_int

/-- **Sign patterns survive convolution with even positive sequences.** -/
theorem sgn_conv (σ : Int) (hσ : σ * σ = 1) (g : Nat → Int) (hg : SgnP σ g) : ∀ t (f : Nat → Int), EvenPos f →
    (∃ M : Nat, 0 < M ∧ cv intR f g t = powZ σ t * (M : Int)) ∧
    (∃ M : Nat, 0 < M ∧ cv intR f g (t + 1) = powZ σ (t + 1) * (M : Int))
  | 0, f, hf => by
    obtain ⟨fo, N, hN, fe⟩ := hf 0
    obtain ⟨K0, hK0, g0⟩ := hg 0
    obtain ⟨K1, hK1, g1⟩ := hg 1
    refine ⟨⟨N * K0, Nat.mul_pos hN hK0, ?_⟩, ⟨N * K1, Nat.mul_pos hN hK1, ?_⟩⟩
    · show f (2 * 0) * g 0 = 1 * ((N : Int) * (K0 : Int))
      rw [fe, g0]; show (N : Int) * (1 * (K0 : Int)) = _
      generalize (N : Int) = X; generalize (K0 : Int) = Y; lib_int
    · show f (2 * 0) * g 1 + f (2 * 0 + 1) * g 0 = powZ σ 1 * ((N : Int) * (K1 : Int))
      rw [fe, fo, g1]
      generalize (N : Int) = X; generalize (K1 : Int) = Y; generalize powZ σ 1 = S; generalize g 0 = Z; lib_int
  | t + 1, f, hf => by
    refine ⟨(sgn_conv σ hσ g hg t f hf).2, ?_⟩
    obtain ⟨M, hM, hc⟩ := (sgn_conv σ hσ g hg t (fun i => f (i + 2)) (evenPos_shift2 f hf)).1
    obtain ⟨fo, N, hN, fe⟩ := hf 0
    obtain ⟨K, hK, gk⟩ := hg (t + 2)
    refine ⟨N * K + M, LibASymOddSupp.pos_add (Nat.mul_pos hN hK), ?_⟩
    rw [show t + 1 + 1 = t + 2 by lib_nat, cv_two, hc, gk, pw2 σ hσ t]
    have f0 : f 0 = (N : Int) := fe
    have f1 : f 1 = 0 := fo
    rw [f0, f1]
    show (N : Int) * (powZ σ t * (K : Int)) + 0 * g (t + 1) + powZ σ t * (M : Int) =
      powZ σ t * ((N : Int) * (K : Int) + (M : Int))
    generalize (N : Int) = X; generalize (K : Int) = Y; generalize (M : Int) = Z; generalize powZ σ t = S
    generalize g (t + 1) = W; lib_int

theorem sgnP_conv (σ : Int) (hσ : σ * σ = 1) (f g : Nat → Int) (hf : EvenPos f) (hg : SgnP σ g) :
    SgnP σ (fun t => cv intR f g t) := fun t => (sgn_conv σ hσ g hg t f hf).1

theorem powZ_comm (x : Int) (a : Nat) : ∀ b, powZ (powZ x a) b = powZ (powZ x b) a
  | 0 => by show (1 : Int) = powZ 1 a; exact (powZ_one' a).symm
  | b + 1 => by
    show powZ x a * powZ (powZ x a) b = powZ (x * powZ x b) a
    rw [powZ_comm x a b, powZ_mul']

theorem negone_sq (i : Nat) : powZ (-1 : Int) i * powZ (-1 : Int) i = 1 := by
  rw [powZ_mul']; show powZ (1 : Int) i = 1; exact powZ_one' i

theorem nzI_pow (X : Int) (n : Nat) : nzI (powZ X (n + 1)) = nzI X := by
  match X with
  | Int.ofNat 0 =>
    show nzI (0 * powZ 0 n) = 0
    rw [show (0 : Int) * powZ 0 n = 0 by generalize powZ (0 : Int) n = Y; lib_int]; rfl
  | Int.ofNat (a + 1) =>
    have h : (Int.ofNat (a + 1)) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)
    rw [nzI_ne _ (powZ_ne_zero h _)]; rfl
  | Int.negSucc a =>
    have h : (Int.negSucc a) ≠ 0 := fun h => Int.noConfusion h
    rw [nzI_ne _ (powZ_ne_zero h _)]; rfl

theorem negpow_even (q c : Nat) : powZ (-(q : Int)) (2 * c) = (((q * q) ^ c : Nat) : Int) := by
  rw [powZ_two, show -(q : Int) * -(q : Int) = ((q * q : Nat) : Int) by
    show -(q : Int) * -(q : Int) = (q : Int) * (q : Int); generalize (q : Int) = Q; lib_int, powZ_nat]

theorem comp_evenPos (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (i c : Nat) : EvenPos (fun t => comp k e i (2 * c) (q ^ t)) := fun a => by
  have hJ := aJ_inert_Vj k e (2 * c) h1d hp hn hpm hK q hqP.1 hI hqd hneg
  obtain ⟨e0, e1⟩ := v0_even (-powZ (-(q : Int)) (2 * c)) a
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hqP.1
  refine ⟨?_, (q ^ (2 * a)) ^ i * ((q * q) ^ c) ^ a,
    Nat.mul_pos (LibMobiusPow.pw_pos (LibMobiusPow.pw_pos hq0 _) _)
      (LibMobiusPow.pw_pos (LibMobiusPow.pw_pos (Nat.mul_pos hq0 hq0) _) _), ?_⟩
  · show powZ ((q ^ (2 * a + 1) : Nat) : Int) i * (aJ k e (2 * c) (q ^ (2 * a + 1))).1 = 0
    rw [← pN_pow, hJ, e1]; generalize powZ ((pN q (2 * a + 1) : Nat) : Int) i = X; lib_int
  · show powZ ((q ^ (2 * a) : Nat) : Int) i * (aJ k e (2 * c) (q ^ (2 * a))).1 = _
    rw [← pN_pow q (2 * a), hJ, e0, pN_pow, powZ_nat, negpow_even,
      show -(-(((q * q) ^ c : Nat) : Int)) = (((q * q) ^ c : Nat) : Int) by
        generalize (((q * q) ^ c : Nat) : Int) = X; lib_int, powZ_nat]
    rfl

theorem lastF_sgn (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) (i : Nat) : SgnP (powZ (-1) i) (fun t => gEf k e i 0 (q ^ t)) := fun t => by
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hqP.1
  refine ⟨(q ^ t) ^ i, LibMobiusPow.pw_pos (LibMobiusPow.pw_pos hq0 _) _, ?_⟩
  show powZ (chiD k e (q ^ t) * ((q ^ t : Nat) : Int)) i = _
  rw [chiD_inert k e h1d hp hn hpm hK hqP hI hqd hneg t, ← powZ_mul', powZ_comm, powZ_nat]

theorem gEf_cv (k e : Nat) {p : Nat} (hpP : LibPrimePow.Prime p) (i r t : Nat) :
    gEf k e i (r + 1) (p ^ t) =
      cv intR (fun u => comp k e i (2 * (r + 1)) (p ^ u)) (fun u => gEf k e (i + 1) r (p ^ u)) t := by
  show dconv intR (comp k e i (2 * (r + 1))) (gEf k e (i + 1) r) (p ^ t) = _
  rw [dconv_pow intR hpP]

theorem gEf_sgn (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int))
    {q : Nat} (hqP : LibPrimePow.Prime q) (hI : Inert ((k + 2 : Nat) : Int) q) (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int))
    (hneg : aZ k e (q * q) = -(q : Int)) : ∀ r i, SgnP (powZ (-1) (i + r)) (fun t => gEf k e i r (q ^ t))
  | 0, i => lastF_sgn k e h1d hp hn hpm hK hqP hI hqd hneg i
  | r + 1, i => fun t => by
    have h := sgnP_conv (powZ (-1) (i + 1 + r)) (negone_sq _) _ _
      (comp_evenPos k e h1d hp hn hpm hK hqP hI hqd hneg i (r + 1))
      (gEf_sgn k e h1d hp hn hpm hK hqP hI hqd hneg r (i + 1)) t
    obtain ⟨N, hN, hv⟩ := h
    refine ⟨N, hN, ?_⟩
    show gEf k e i (r + 1) (q ^ t) = _
    rw [gEf_cv k e hqP, show i + (r + 1) = i + 1 + r by lib_nat]; exact hv

theorem sgn_ne (σ : Int) (hσ : σ * σ = 1) (t N : Nat) (hN : 0 < N) : powZ σ t * (N : Int) ≠ 0 := by
  apply ne_of_nzI
  have h1 : σ ≠ 0 := fun h => by rw [h] at hσ; exact Int.noConfusion hσ (fun h' => Nat.noConfusion h')
  have h2 : (N : Int) ≠ 0 := fun h => by
    have : N = 0 := Int.ofNat.inj h
    rw [this] at hN; exact Nat.lt_irrefl 0 hN
  rw [nzI_mul, nzI_ne _ (powZ_ne_zero h1 t), nzI_ne _ h2]

theorem gEf_dpow (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) :
    ∀ r i m, gEf k e i r ((e + 1) ^ m) = powZ (chiD k e ((e + 1) ^ m) * (((e + 1) ^ m : Nat) : Int)) (i + r)
  | 0, i, m => rfl
  | r + 1, i, m => by
    have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
    rw [gEf_cv k e hdP, cv_head m _ _ (fun u => by
      show powZ (((e + 1) ^ (u + 1) : Nat) : Int) i * (aJ k e (2 * (r + 1)) ((e + 1) ^ (u + 1))).1 = 0
      rw [aJ_ram k e _ hdP.2 hK _ (dpow_idv e u)]
      generalize powZ (((e + 1) ^ (u + 1) : Nat) : Int) i = X; show X * 0 = 0; lib_int)]
    show comp k e i (2 * (r + 1)) ((e + 1) ^ 0) * gEf k e (i + 1) r ((e + 1) ^ m) = _
    rw [Nat.pow_zero, comp_one k e h1d hn, gEf_dpow k e h1d hp hn hK r (i + 1) m,
      show i + 1 + r = i + (r + 1) by lib_nat]
    generalize powZ (chiD k e ((e + 1) ^ m) * (((e + 1) ^ m : Nat) : Int)) (i + (r + 1)) = X; lib_int

/-- **All even symmetric powers (≥ 2) have the support of Sym².** -/
theorem symE_support (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (hK : 4 * ((k + 2 : Nat) : Int) - 1 = ((e + 1 : Nat) : Int)) (hE : EulerStmt k e)
    (hMJ : ∀ j, MultJStmt k e j) (hDich : Dich ((k + 2 : Nat) : Int)) (r : Nat) :
    ∀ n, 0 < n → nzI (gEf k e 0 (r + 1) n) = nzI (gEf k e 0 1 n) := by
  have hdP : LibPrimePow.Prime (e + 1) := ⟨h1d, prime_of_table h1d hp⟩
  refine mult_eq_nat (fun n => nzI (gEf k e 0 (r + 1) n)) (fun n => nzI (gEf k e 0 1 n))
    (nz_mult _ (gEf_mult k e hK hMJ (r + 1) 0)) (nz_mult _ (gEf_mult k e hK hMJ 1 0)) ?_ ?_
  · show nzI (gEf k e 0 (r + 1) 1) = nzI (gEf k e 0 1 1)
    rw [gEf_one k e h1d hp hn hK, gEf_one k e h1d hp hn hK]
  · intro p i hpP
    show nzI (gEf k e 0 (r + 1) (p ^ (i + 1))) = nzI (gEf k e 0 1 (p ^ (i + 1)))
    cases LibPrimePow.dvd_dec (e + 1) p (Nat.succ_pos e) with
    | inl hdp =>
      have hpd : p = e + 1 := by
        cases hpP.2 (e + 1) hdp with
        | inl h => rw [h] at h1d; exact absurd h1d (Nat.lt_irrefl 1)
        | inr h => exact h.symm
      rw [hpd, gEf_dpow k e h1d hp hn hK, gEf_dpow k e h1d hp hn hK, nzI_pow, Nat.zero_add,
        show (1 : Nat) = 0 + 1 from rfl, nzI_pow]
    | inr hndp =>
      have hpd : p ≠ e + 1 := fun h => hndp ⟨1, by rw [h, Nat.mul_one]⟩
      have hqd : ¬ IDv ((e + 1 : Nat) : Int) (p : Int) := fun h => hndp (idv_natAbs h)
      cases hDich p hpP with
      | inl hs =>
        obtain ⟨π, hπ⟩ := hs
        obtain ⟨π', hπ'N, hπ'n, _⟩ := split_exists e h1d hp hn hpm _ hK hpP.2 hpd π hπ
        obtain ⟨x, y⟩ := π'
        rw [nzI_ne _ (symE_split_pow k e h1d hp hn hpm hK hpP hpd x y hπ'N hπ'n r (i + 1)),
          nzI_ne _ (symE_split_pow k e h1d hp hn hpm hK hpP hpd x y hπ'N hπ'n 0 (i + 1))]
      | inr hI =>
        have hneg := LibARSGlobal2.hneg_of_euler k e h1d hn hE hpP hI hpd
        obtain ⟨N, hN, hv⟩ := gEf_sgn k e h1d hp hn hpm hK hpP hI hqd hneg (r + 1) 0 (i + 1)
        obtain ⟨N', hN', hv'⟩ := gEf_sgn k e h1d hp hn hpm hK hpP hI hqd hneg 1 0 (i + 1)
        have a1 : gEf k e 0 (r + 1) (p ^ (i + 1)) = _ := hv
        have a2 : gEf k e 0 1 (p ^ (i + 1)) = _ := hv'
        rw [a1, a2, nzI_ne _ (sgn_ne _ (negone_sq _) _ N hN), nzI_ne _ (sgn_ne _ (negone_sq _) _ N' hN')]

open LibNormAll in
theorem symE_support7 (r n : Nat) (hn0 : 0 < n) : nzI (gEf 0 6 0 (r + 1) n) = nzI (gEf 0 6 0 1 n) :=
  symE_support 0 6 (by decide) (split3 t7).1 (split3 t7).2.1 (split3 t7).2.2 rfl euler7 amultJ7 dich7 r n hn0

theorem symE_support163 (r n : Nat) (hn0 : 0 < n) : nzI (gEf 39 162 0 (r + 1) n) = nzI (gEf 39 162 0 1 n) :=
  symE_support 39 162 (by decide) LibNormFactor.p163 LibNormFactor.n163 LibNormFactor.pm163 rfl euler163 amultJ163
    (dich_Kodd 19 LibRepClassOne.rep163) r n hn0

end LibASymEvenSupp

#print axioms LibASymEvenSupp.evenPos_shift2
#print axioms LibASymEvenSupp.pw2
#print axioms LibASymEvenSupp.sgn_conv
#print axioms LibASymEvenSupp.sgnP_conv
#print axioms LibASymEvenSupp.powZ_comm
#print axioms LibASymEvenSupp.negone_sq
#print axioms LibASymEvenSupp.nzI_pow
#print axioms LibASymEvenSupp.negpow_even
#print axioms LibASymEvenSupp.comp_evenPos
#print axioms LibASymEvenSupp.lastF_sgn
#print axioms LibASymEvenSupp.gEf_cv
#print axioms LibASymEvenSupp.gEf_sgn
#print axioms LibASymEvenSupp.sgn_ne
#print axioms LibASymEvenSupp.gEf_dpow
#print axioms LibASymEvenSupp.symE_support
#print axioms LibASymEvenSupp.symE_support7
#print axioms LibASymEvenSupp.symE_support163

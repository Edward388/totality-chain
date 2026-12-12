/-
  lang/CycPk — Φ_(p^(k+1))(y) = 1 + y^N + y^(2N) + … + y^((p−1)N), N = p^k, is irreducible over ℚ (P1j tool J2).
  With X = y^N, (X − 1) Φ = X^p − 1 (CycAut.geo). The shift f ↦ f(y + 1) is a ring map of ℤ[y] (Sh), so
  A = Φ(y + 1) satisfies A · ((y + 1)^N − 1) = (y + 1)^(Np) − 1. Modulo p, (y + 1)^N = y^N + 1 (Frobenius iterated in
  ℤ[y]/(p), FpPoly), hence y^N · A ≡ y^(Np) and every coefficient of A below (p − 1)N is divisible by p; the constant
  term is A(0) = Φ(1) = p. Eisenstein's criterion (EisenCrit) applies to A, and CompY1.irr_of_sh brings it back to Φ.
    nzv, Sh, Sh_add, Sh_mul, Sh_zero, Sh_one, Sh_Y, Sh_neg, Sh_pw, Sh_gs    the shift as a ring map
    c0, c0_add, c0_mul, c0_pw1, c0_gs1                                     the constant term as a ring map
    cf_mono_self, cf_mono_ne, cfPw, lt_step, ne_lt, van_gs, top_gs         coefficients of gs (y^N) m
    cfY, shiftN                                                            coefficients of y^N · g
    pw1, pw_one_gen, fk, cancelR                                           (a + 1)^(p^k) = a^(p^k) + 1 in characteristic p
    mk_one, mk_neg, cong_main                                              y^N · A = y^(Np) + Q p
    low, cA, one_le_pow                                                    p | A_i (i < (p − 1)N), A_0 = p
    phiPk_van, phiPk_top, phiPk_monic, phiPk_deg, phiPk_irr, nfCycPk       Φ_(p^(k+1)) and ℚ(ζ_(p^(k+1)))
  Lean 4 core plus lang/FpPoly, lang/CycAut, lang/CycloIrr; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.FpPoly
import lang.CycAut
import lang.CycloIrr
import lang.AutI
import lang.SplitI

namespace CycPk

open NumField ZPDeg ZPDeg2 ZPRing PDiv CycAut CompY1 FTAChain

theorem nzv (a : T) : nz a.1 = a := eqT _ _ fun i => cf_nz a.1 i

/-- f ↦ f(y + 1). -/
def Sh (a : T) : T := nz (sh1 a.1)

theorem Sh_add (a b : T) : Sh (polyR.add a b) = polyR.add (Sh a) (Sh b) :=
  (nz_peq _ _ (sh_congr _ _ (cf_nz (addZ a.1 b.1)))).trans ((nz_peq _ _ (sh_add a.1 b.1)).trans (nz_add _ _))

theorem Sh_mul (a b : T) : Sh (polyR.mul a b) = polyR.mul (Sh a) (Sh b) :=
  (nz_peq _ _ (sh_congr _ _ (cf_nz (mulZ a.1 b.1)))).trans ((nz_peq _ _ (sh_mul b.1 a.1)).trans (nz_mul _ _))

theorem Sh_zero : Sh polyR.zero = polyR.zero := rfl

theorem Sh_one : Sh polyR.one = polyR.one := rfl

theorem Sh_Y : Sh Y = polyR.add Y polyR.one := rfl

theorem Sh_neg (a : T) : Sh (polyR.neg a) = polyR.neg (Sh a) :=
  have h : polyR.add (Sh (polyR.neg a)) (Sh a) = polyR.zero :=
    (Sh_add _ _).symm.trans ((congrArg Sh (show polyR.add (polyR.neg a) a = polyR.zero by lib_ring)).trans Sh_zero)
  calc Sh (polyR.neg a) = polyR.add (polyR.add (Sh (polyR.neg a)) (Sh a)) (polyR.neg (Sh a)) := by lib_ring
    _ = polyR.add polyR.zero (polyR.neg (Sh a)) := by rw [h]
    _ = polyR.neg (Sh a) := by lib_ring

theorem Sh_pw (x : T) : ∀ n, Sh (Frobenius.pw polyR x n) = Frobenius.pw polyR (Sh x) n
  | 0 => Sh_one
  | n + 1 => by
    show Sh (polyR.mul (Frobenius.pw polyR x n) x) = polyR.mul (Frobenius.pw polyR (Sh x) n) (Sh x)
    rw [Sh_mul, Sh_pw x n]

theorem Sh_gs (x : T) : ∀ n, Sh (gs polyR x n) = gs polyR (Sh x) n
  | 0 => Sh_zero
  | n + 1 => by
    show Sh (polyR.add (gs polyR x n) (Frobenius.pw polyR x n)) = polyR.add (gs polyR (Sh x) n) (Frobenius.pw polyR (Sh x) n)
    rw [Sh_add, Sh_gs x n, Sh_pw]

/-- the constant term. -/
def c0 (a : T) : Int := cf a.1 0

theorem c0_add (a b : T) : c0 (polyR.add a b) = c0 a + c0 b := cfA a b 0

theorem c0_mul (a b : T) : c0 (polyR.mul a b) = c0 a * c0 b := (cfM a b 0).trans (ZPDeg3.cf_mul_zero b.1 a.1)

theorem c0_pw1 (x : T) (h : c0 x = 1) : ∀ n, c0 (Frobenius.pw polyR x n) = 1
  | 0 => rfl
  | n + 1 => by
    show c0 (polyR.mul (Frobenius.pw polyR x n) x) = 1
    (rw [c0_mul, c0_pw1 x h n, h]) <;> rfl

theorem c0_gs1 (x : T) (h : c0 x = 1) : ∀ n, c0 (gs polyR x n) = Int.ofNat n
  | 0 => rfl
  | n + 1 => by
    show c0 (polyR.add (gs polyR x n) (Frobenius.pw polyR x n)) = Int.ofNat n + 1
    rw [c0_add, c0_gs1 x h n, c0_pw1 x h n]

theorem cf_mono_self : ∀ a, cf (mono a) a = 1
  | 0 => rfl
  | a + 1 => cf_mono_self a

theorem cf_mono_ne : ∀ a i, (i = a → False) → cf (mono a) i = 0
  | 0, 0, h => (h rfl).elim
  | 0, i + 1, _ => cf_nil i
  | _ + 1, 0, _ => rfl
  | a + 1, i + 1, h => cf_mono_ne a i (fun e => h (congrArg Nat.succ e))

theorem cfPw (a i : Nat) : cf (Frobenius.pw polyR Y a).1 i = cf (mono a) i := by
  rw [← nz_mono, cf_nz]

theorem lt_step (N : Nat) (hN : 1 ≤ N) (m : Nat) : N * m < N * (m + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hN (N * m))

theorem ne_lt {a b : Nat} (h : a < b) (e : a = b) : False :=
  Nat.lt_irrefl a (Eq.subst (motive := fun x => a < x) e.symm h)

theorem cf_zeroT (i : Nat) : cf polyR.zero.1 i = 0 := cf_nil i

theorem van_gs (N : Nat) (hN : 1 ≤ N) : ∀ m i, N * m < i →
    cf (gs polyR (Frobenius.pw polyR Y N) (m + 1)).1 i = 0
  | 0, i, h => by
    show cf (polyR.add polyR.zero (Frobenius.pw polyR (Frobenius.pw polyR Y N) 0)).1 i = 0
    (rw [FpPoly.cfAddT, cf_zeroT, CycAut.pw_pw polyR Y N 0, cfPw, cf_mono_ne (N * 0) i (fun e => ne_lt h e.symm)]) <;> rfl
  | m + 1, i, h => by
    show cf (polyR.add (gs polyR (Frobenius.pw polyR Y N) (m + 1)) (Frobenius.pw polyR (Frobenius.pw polyR Y N) (m + 1))).1 i = 0
    (rw [FpPoly.cfAddT, van_gs N hN m i (Nat.lt_trans (lt_step N hN m) h), CycAut.pw_pw polyR Y N (m + 1), cfPw,
      cf_mono_ne (N * (m + 1)) i (fun e => ne_lt h e.symm)]) <;> rfl

theorem top_gs (N : Nat) (hN : 1 ≤ N) : ∀ m, cf (gs polyR (Frobenius.pw polyR Y N) (m + 1)).1 (N * m) = 1
  | 0 => by
    show cf (polyR.add polyR.zero (Frobenius.pw polyR (Frobenius.pw polyR Y N) 0)).1 (N * 0) = 1
    (rw [FpPoly.cfAddT, cf_zeroT, CycAut.pw_pw polyR Y N 0, cfPw, cf_mono_self]) <;> rfl
  | m + 1 => by
    show cf (polyR.add (gs polyR (Frobenius.pw polyR Y N) (m + 1)) (Frobenius.pw polyR (Frobenius.pw polyR Y N) (m + 1))).1
      (N * (m + 1)) = 1
    (rw [FpPoly.cfAddT, van_gs N hN m (N * (m + 1)) (lt_step N hN m), CycAut.pw_pw polyR Y N (m + 1), cfPw, cf_mono_self]) <;> rfl

theorem cfY (g : T) (i : Nat) : cf (polyR.mul Y g).1 (i + 1) = cf g.1 i := by
  have e : polyR.mul Y g = nz (0 :: g.1) := (congrArg (polyR.mul Y) (nzv g)).symm.trans (nz_cons0 g.1).symm
  (rw [e, cf_nz]) <;> rfl

theorem shiftN (g : T) (i : Nat) : ∀ N, cf (polyR.mul (Frobenius.pw polyR Y N) g).1 (i + N) = cf g.1 i
  | 0 => by
    show cf (polyR.mul polyR.one g).1 (i + 0) = cf g.1 i
    (rw [(by lib_ring : polyR.mul polyR.one g = g)]) <;> rfl
  | N + 1 => by
    show cf (polyR.mul (polyR.mul (Frobenius.pw polyR Y N) Y) g).1 (i + (N + 1)) = cf g.1 i
    rw [(by lib_ring : polyR.mul (polyR.mul (Frobenius.pw polyR Y N) Y) g = polyR.mul Y (polyR.mul (Frobenius.pw polyR Y N) g))]
    exact (cfY _ (i + N)).trans (shiftN g i N)

section
variable {R : Type} (K : DetChain.CRing R)

theorem pw1 (x : R) : Frobenius.pw K x 1 = x := K.one_mul x

theorem pw_one_gen : ∀ n, Frobenius.pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => (congrArg (fun z => K.mul z K.one) (pw_one_gen n)).trans (K.one_mul _)

/-- **(a + 1)^(p^k) = a^(p^k) + 1** in characteristic p. -/
theorem fk (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hch : Frobenius.nsm K (j + 1 + 1) K.one = K.zero) (a : R) :
    ∀ k, Frobenius.pw K (K.add a K.one) ((j + 1 + 1) ^ k) = K.add (Frobenius.pw K a ((j + 1 + 1) ^ k)) K.one
  | 0 => by
    show Frobenius.pw K (K.add a K.one) 1 = K.add (Frobenius.pw K a 1) K.one
    rw [pw1, pw1]
  | k + 1 => by
    show Frobenius.pw K (K.add a K.one) ((j + 1 + 1) ^ k * (j + 1 + 1))
      = K.add (Frobenius.pw K a ((j + 1 + 1) ^ k * (j + 1 + 1))) K.one
    rw [← CycAut.pw_pw K (K.add a K.one), fk j hpr hch a k, Frobenius.frob_add K j hpr hch, pw_one_gen,
      CycAut.pw_pw K a]
theorem cancelR (u w : R) (n : Nat)
    (h : K.mul (K.add (K.add u K.one) (K.neg K.one)) w = K.add (K.add (Frobenius.pw K u n) K.one) (K.neg K.one)) :
    K.mul u w = Frobenius.pw K u n :=
  (show K.mul u w = K.mul (K.add (K.add u K.one) (K.neg K.one)) w by lib_ring).trans (h.trans (by lib_ring))
end

theorem mk_one (j : Nat) : QuotRing.mk polyR (FpPoly.dP j) polyR.one = (QuotRing.qring polyR (FpPoly.dP j)).one := rfl

theorem mk_neg (j : Nat) (x : T) : QuotRing.mk polyR (FpPoly.dP j) (polyR.neg x) = (QuotRing.qring polyR (FpPoly.dP j)).neg (QuotRing.mk polyR (FpPoly.dP j) x) :=
  have h : (QuotRing.qring polyR (FpPoly.dP j)).add (QuotRing.mk polyR (FpPoly.dP j) (polyR.neg x)) (QuotRing.mk polyR (FpPoly.dP j) x) = (QuotRing.qring polyR (FpPoly.dP j)).zero :=
    (QuotRing.mk_add polyR (FpPoly.dP j) (polyR.neg x) x).symm.trans
      (congrArg (QuotRing.mk polyR (FpPoly.dP j)) (show polyR.add (polyR.neg x) x = polyR.zero by lib_ring))
  calc QuotRing.mk polyR (FpPoly.dP j) (polyR.neg x)
      = (QuotRing.qring polyR (FpPoly.dP j)).add ((QuotRing.qring polyR (FpPoly.dP j)).add (QuotRing.mk polyR (FpPoly.dP j) (polyR.neg x)) (QuotRing.mk polyR (FpPoly.dP j) x))
          ((QuotRing.qring polyR (FpPoly.dP j)).neg (QuotRing.mk polyR (FpPoly.dP j) x)) := by lib_ring
    _ = (QuotRing.qring polyR (FpPoly.dP j)).add (QuotRing.qring polyR (FpPoly.dP j)).zero ((QuotRing.qring polyR (FpPoly.dP j)).neg (QuotRing.mk polyR (FpPoly.dP j) x)) := by rw [h]
    _ = (QuotRing.qring polyR (FpPoly.dP j)).neg (QuotRing.mk polyR (FpPoly.dP j) x) := by lib_ring

/-- **y^N · A = y^(Np) + Q p** in ℤ[y], N = p^k, A = Φ_(p^(k+1))(y + 1). -/
theorem cong_main (j k : Nat) (hp : PrimeN (j + 1 + 1)) :
    Exists fun Q : T => polyR.mul (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (Sh (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))) = polyR.add (Frobenius.pw polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)) (polyR.mul Q (cst (Int.ofNat (j + 1 + 1)))) := by
  have hpr := SplitI.hpr_of _ hp
  have hch := FpPoly.char_p j
  have g := congrArg Sh (CycAut.geo polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))
  rw [Sh_mul, Sh_add, Sh_add, Sh_neg, Sh_one, Sh_pw (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)] at g
  have hSX : QuotRing.mk polyR (FpPoly.dP j) (Sh (Frobenius.pw polyR Y ((j + 1 + 1) ^ k))) = (QuotRing.qring polyR (FpPoly.dP j)).add (QuotRing.mk polyR (FpPoly.dP j) (Frobenius.pw polyR Y ((j + 1 + 1) ^ k))) (QuotRing.qring polyR (FpPoly.dP j)).one := by
    rw [Sh_pw, Sh_Y, QuotRing.mk_pw, QuotRing.mk_add, mk_one, fk (QuotRing.qring polyR (FpPoly.dP j)) j hpr hch, ← QuotRing.mk_pw]
  have m1 := congrArg (QuotRing.mk polyR (FpPoly.dP j)) g
  rw [QuotRing.mk_mul, QuotRing.mk_add, QuotRing.mk_add, mk_neg, QuotRing.mk_pw polyR (FpPoly.dP j) (Sh (Frobenius.pw polyR Y ((j + 1 + 1) ^ k))) (j + 1 + 1), hSX,
    mk_one, Frobenius.frob_add (QuotRing.qring polyR (FpPoly.dP j)) j hpr hch, pw_one_gen (QuotRing.qring polyR (FpPoly.dP j))] at m1
  apply FpPoly.cong_of_mk j
  rw [QuotRing.mk_mul, QuotRing.mk_pw polyR (FpPoly.dP j) (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)]
  exact cancelR _ _ _ _ m1

/-- **p | A_i for i < (p − 1)N**. -/
theorem low (j k : Nat) (hp : PrimeN (j + 1 + 1)) (i : Nat) (hi : i < ((j + 1 + 1) ^ k) * (j + 1)) :
    Exists fun u : Int => cf (Sh (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))).1 i = Int.ofNat (j + 1 + 1) * u :=
  match cong_main j k hp with
  | ⟨Q, hQ⟩ => ⟨cf Q.1 (i + ((j + 1 + 1) ^ k)), by
      have e : cf (polyR.mul (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (Sh (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)))).1 (i + ((j + 1 + 1) ^ k))
          = cf (polyR.add (Frobenius.pw polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)) (polyR.mul Q (cst (Int.ofNat (j + 1 + 1))))).1 (i + ((j + 1 + 1) ^ k)) := by rw [hQ]
      rw [shiftN, FpPoly.cfAddT, FpPoly.cf_mulc, CycAut.pw_pw polyR Y ((j + 1 + 1) ^ k) (j + 1 + 1), cfPw,
        cf_mono_ne (((j + 1 + 1) ^ k) * (j + 1 + 1)) (i + ((j + 1 + 1) ^ k)) (ne_lt (Nat.add_lt_add_right hi ((j + 1 + 1) ^ k)))] at e
      exact e.trans (by lib_int)⟩

/-- **A_0 = p**. -/
theorem cA (j k : Nat) : cf (Sh (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))).1 0 = Int.ofNat (j + 1 + 1) := by
  show c0 (Sh (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1))) = _
  rw [Sh_gs]
  exact c0_gs1 _ (by
    show c0 (Sh (Frobenius.pw polyR Y ((j + 1 + 1) ^ k))) = 1
    rw [Sh_pw, Sh_Y]
    exact c0_pw1 _ rfl _) _

theorem one_le_pow (P : Nat) (hP : 1 ≤ P) : ∀ k, 1 ≤ P ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (one_le_pow P hP k) hP

theorem hN (j k : Nat) : 1 ≤ ((j + 1 + 1) ^ k) := one_le_pow _ (Nat.succ_le_succ (Nat.zero_le _)) k

theorem phiPk_van (j k : Nat) : VanAbove (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 (((j + 1 + 1) ^ k) * (j + 1)) := fun i =>
  van_gs ((j + 1 + 1) ^ k) (hN j k) (j + 1) _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ i))

theorem phiPk_top (j k : Nat) : cf (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 (((j + 1 + 1) ^ k) * (j + 1)) = 1 := top_gs ((j + 1 + 1) ^ k) (hN j k) (j + 1)

theorem phiPk_monic (j k : Nat) : Monic (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 := monic_of_top _ _ (phiPk_van j k) (phiPk_top j k)

theorem phiPk_deg (j k : Nat) : degZ (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 = ((j + 1 + 1) ^ k) * (j + 1) :=
  deg_of_top _ _ (phiPk_van j k) (by rw [phiPk_top]; exact CycloIrr.one_ne_zero')

/-- **Φ_(p^(k+1)) is irreducible over ℚ**. -/
theorem phiPk_irr (j k : Nat) (hp : PrimeN (j + 1 + 1)) : IrrQ (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 := by
  have st := sh_top (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 (((j + 1 + 1) ^ k) * (j + 1)) (phiPk_van j k)
  rw [phiPk_top] at st
  have hmon : Monic (sh1 (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1) := monic_of_top _ _ st.1 st.2
  have hdeg : degZ (sh1 (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1) = ((j + 1 + 1) ^ k) * (j + 1) :=
    deg_of_top _ _ st.1 (by rw [st.2]; exact CycloIrr.one_ne_zero')
  have hpr := SplitI.hpr_of _ hp
  apply irr_of_sh
  apply EisenCrit.eisenstein j hpr _ hmon (((j + 1 + 1) ^ k) * (j + 1)) hdeg
  · intro i hi
    match low j k hp i hi with
    | ⟨u, hu⟩ => exact ⟨u, (cf_nz _ i).symm.trans hu⟩
  · intro ⟨u, hu⟩
    have hu2 : Int.ofNat (j + 1 + 1) = Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) * u :=
      (cA j k).symm.trans ((cf_nz _ 0).trans hu)
    have e : Int.ofNat (j + 1 + 1) * (1 - Int.ofNat (j + 1 + 1) * u) = 0 := by
      rw [(by lib_int : Int.ofNat (j + 1 + 1) * (1 - Int.ofNat (j + 1 + 1) * u)
        = Int.ofNat (j + 1 + 1) - Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) * u)]
      rw [← hu2]
      lib_int
    match AutI.mul_zero_or _ _ e with
    | Or.inl e0 => exact Nat.noConfusion (Int.ofNat.inj e0)
    | Or.inr e1 =>
      exact SplitI.int_ndvd_one (j + 1 + 1) hp.1 u (by
        rw [(by lib_int : (1 : Int) - 0 = (1 - Int.ofNat (j + 1 + 1) * u) + Int.ofNat (j + 1 + 1) * u), e1]
        lib_int)

/-- **ℚ(ζ_(p^(k+1)))**, p = j + 2 prime. -/
def nfCycPk (j k : Nat) (hp : PrimeN (j + 1 + 1)) : NF where
  f := (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1
  monic := phiPk_monic j k
  pos := by
    rw [phiPk_deg]
    exact Nat.mul_le_mul (hN j k) (Nat.succ_le_succ (Nat.zero_le j))
  irr := phiPk_irr j k hp

end CycPk

#print axioms CycPk.nzv
#print axioms CycPk.Sh
#print axioms CycPk.Sh_add
#print axioms CycPk.Sh_mul
#print axioms CycPk.Sh_zero
#print axioms CycPk.Sh_one
#print axioms CycPk.Sh_Y
#print axioms CycPk.Sh_neg
#print axioms CycPk.Sh_pw
#print axioms CycPk.Sh_gs
#print axioms CycPk.c0
#print axioms CycPk.c0_add
#print axioms CycPk.c0_mul
#print axioms CycPk.c0_pw1
#print axioms CycPk.c0_gs1
#print axioms CycPk.cf_mono_self
#print axioms CycPk.cf_mono_ne
#print axioms CycPk.cfPw
#print axioms CycPk.lt_step
#print axioms CycPk.ne_lt
#print axioms CycPk.cf_zeroT
#print axioms CycPk.van_gs
#print axioms CycPk.top_gs
#print axioms CycPk.cfY
#print axioms CycPk.shiftN
#print axioms CycPk.pw1
#print axioms CycPk.pw_one_gen
#print axioms CycPk.fk
#print axioms CycPk.cancelR
#print axioms CycPk.mk_one
#print axioms CycPk.mk_neg
#print axioms CycPk.cong_main
#print axioms CycPk.low
#print axioms CycPk.cA
#print axioms CycPk.one_le_pow
#print axioms CycPk.hN
#print axioms CycPk.phiPk_van
#print axioms CycPk.phiPk_top
#print axioms CycPk.phiPk_monic
#print axioms CycPk.phiPk_deg
#print axioms CycPk.phiPk_irr
#print axioms CycPk.nfCycPk

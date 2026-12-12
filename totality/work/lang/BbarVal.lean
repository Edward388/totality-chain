/-
  lang/BbarVal — T49 (O3') (v3): **φ_(z^e)(σ_(−1)B) = P^F·U**, U a unit, F the sum of the exponents of the factors
  conjugate to α by e. B = Π_q (σ_(q₁) α)^(a_q) (σ_(−q₁) α)^(b_q) (StickBB.ents), N(α) ≡ p·1 (mod N), α ∈ P_1, z^ℓ = 1 in ℤ/p^n,
  Σ_b z^b = Σ_b (z^e)^b = 0:
    hz_e        (z^e)^ℓ = 1
    y_bridge    φ_(z^e)(σ_e α) = φ_z(α)                       (CycGalEv.phz_gsig, pw_mul_val)
    J_Bp        σ_(−1)B = Π_q (σ_(−q₁) α)^(a_q) (σ_(q₁) α)^(b_q)
    ev_prd      φ_(z^e)(σ_(−1)B) = Π of the entries ees (factor, exponent, flag "index = e")
    idx_mem     every index of ees lies in the conjugation list of the norm
    ok_ees      flagged entries are p·unit (ConjUnit.conj_P + y_bridge), the others units (ConjUnit.conj_unit at z^e)
    bbar_val    φ_(z^e)(σ_(−1)B) = P^(fexp ees)·U, U a unit  (ProdVal.pv)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ConjUnit
import lang.ProdVal
import lang.PhzPw
import lang.BBNorm
import lang.CycGalEv

namespace BbarVal

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

variable (J M k' n : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
  (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero) (hlt : J + 1 + 1 < M + 1)
  (m : Nat) (z : Zp M) (hz : pw (ring M) z (m + 1) = (ring M).one) (α : V Int (m + 1))
  (e0 c0 : Zp m) (hce : (ring m).mul c0 e0 = (ring m).one)

include hz in
theorem hz_e : pw (ring M) (pw (ring M) z e0.val) (m + 1) = (ring M).one := by
  rw [SymProdZ.pw_pw]
  exact SymProdW.pw_mulE (ring M) z (m + 1) hz e0.val

include hz hce in
/-- **φ_(z^e)(σ_e α) = φ_z(σ_1 α)**. -/
theorem y_bridge : ConjUnit.Y M m (pw (ring M) z e0.val) α e0 = ConjUnit.Y M m z α (ring m).one := by
  show CycEis.phz (ring M) m (pw (ring M) z e0.val) (CycGal.gsig LibInt.intR m e0 α)
    = CycEis.phz (ring M) m z (CycGal.gsig LibInt.intR m (ring m).one α)
  rw [CycGalEv.phz_gsig (ring M) m _ (hz_e M m z hz e0) c0 e0 hce α, ← CycGalEv.pw_mul_val (ring M) m z hz c0 e0, hce,
    CycGalEv.phz_gsig (ring M) m z hz (ring m).one (ring m).one (by lib_ring) α]

/-- the entries of σ_(−1)B. -/
def jents : List (Zp m × Nat × Nat) → List (V Int (m + 1) × V Int (m + 1) × Nat × Nat)
  | [] => []
  | q :: qs => (CycGal.gsig LibInt.intR m ((ring m).mul (StickBB.e m) q.1) α, CycGal.gsig LibInt.intR m q.1 α, q.2.1, q.2.2)
      :: jents qs

theorem J_mul (a b : V Int (m + 1)) :
    StickBB.J m ((gring LibInt.intR m).mul a b) = (gring LibInt.intR m).mul (StickBB.J m a) (StickBB.J m b) :=
  CycGal.gsig_mul LibInt.intR m (StickBB.e m) (StickBB.e m) (StickBB.e_sq m) a b

theorem J_one : StickBB.J m (gring LibInt.intR m).one = (gring LibInt.intR m).one :=
  CycGal.gsig_one LibInt.intR m (StickBB.e m) (StickBB.e m) (StickBB.e_sq m)

/-- **σ_(−1)B = Π (σ_(−q₁) α)^(a_q) (σ_(q₁) α)^(b_q)**. -/
theorem J_Bp : ∀ qs : List (Zp m × Nat × Nat),
    StickBB.J m (AbsPair.Bp (gring LibInt.intR m) (StickBB.ents m α qs)) = AbsPair.Bp (gring LibInt.intR m) (jents m α qs)
  | [] => J_one m
  | q :: qs => by
    show StickBB.J m ((gring LibInt.intR m).mul ((gring LibInt.intR m).mul
        (pw (gring LibInt.intR m) (CycGal.gsig LibInt.intR m q.1 α) q.2.1)
        (pw (gring LibInt.intR m) (CycGal.gsig LibInt.intR m ((ring m).mul (StickBB.e m) q.1) α) q.2.2))
        (AbsPair.Bp (gring LibInt.intR m) (StickBB.ents m α qs)))
      = (gring LibInt.intR m).mul ((gring LibInt.intR m).mul
        (pw (gring LibInt.intR m) (CycGal.gsig LibInt.intR m ((ring m).mul (StickBB.e m) q.1) α) q.2.1)
        (pw (gring LibInt.intR m) (CycGal.gsig LibInt.intR m q.1 α) q.2.2))
        (AbsPair.Bp (gring LibInt.intR m) (jents m α qs))
    rw [J_mul, J_mul, AbsPair.J_pw (gring LibInt.intR m) (StickBB.J m) (J_mul m) (J_one m),
      AbsPair.J_pw (gring LibInt.intR m) (StickBB.J m) (J_mul m) (J_one m), J_Bp qs]
    have h1 : StickBB.J m (CycGal.gsig LibInt.intR m q.1 α) = CycGal.gsig LibInt.intR m ((ring m).mul (StickBB.e m) q.1) α :=
      StickBB.gsig_comp m q.1 (StickBB.e m) α
    have h2 : StickBB.J m (CycGal.gsig LibInt.intR m ((ring m).mul (StickBB.e m) q.1) α) = CycGal.gsig LibInt.intR m q.1 α := by
      show CycGal.gsig LibInt.intR m (StickBB.e m) (CycGal.gsig LibInt.intR m ((ring m).mul (StickBB.e m) q.1) α) = _
      rw [StickBB.gsig_comp, show (ring m).mul (StickBB.e m) ((ring m).mul (StickBB.e m) q.1) = q.1 by
        show (ring m).mul ((ring m).neg (ring m).one) ((ring m).mul ((ring m).neg (ring m).one) q.1) = q.1
        lib_ring]
    rw [h1, h2]

/-- the factor list of φ_(z')(σ_(−1)B) for ProdVal: (value, exponent, flag "index = e0"). -/
def ees (z' : Zp M) : List (Zp m × Nat × Nat) → List (Zp M × Nat × Bool)
  | [] => []
  | q :: qs => (ConjUnit.Y M m z' α ((ring m).mul (StickBB.e m) q.1), q.2.1, decide ((ring m).mul (StickBB.e m) q.1 = e0))
      :: (ConjUnit.Y M m z' α q.1, q.2.2, decide (q.1 = e0)) :: ees z' qs

theorem ev_prd (z' : Zp M) : ∀ qs : List (Zp m × Nat × Nat),
    PhzPw.evBp (ring M) m z' (jents m α qs) = ProdVal.prd (ring M) (ees M m α e0 z' qs)
  | [] => rfl
  | q :: qs => by
    show (ring M).mul ((ring M).mul
        (pw (ring M) (CycEis.phz (ring M) m z' (CycGal.gsig LibInt.intR m ((ring m).mul (StickBB.e m) q.1) α)) q.2.1)
        (pw (ring M) (CycEis.phz (ring M) m z' (CycGal.gsig LibInt.intR m q.1 α)) q.2.2))
        (PhzPw.evBp (ring M) m z' (jents m α qs))
      = (ring M).mul (pw (ring M) (CycEis.phz (ring M) m z' (CycGal.gsig LibInt.intR m ((ring m).mul (StickBB.e m) q.1) α)) q.2.1)
        ((ring M).mul (pw (ring M) (CycEis.phz (ring M) m z' (CycGal.gsig LibInt.intR m q.1 α)) q.2.2)
          (ProdVal.prd (ring M) (ees M m α e0 z' qs)))
    rw [ev_prd z' qs]
    exact (ring M).mul_assoc _ _ _

/-- the conjugation list of the norm attached to qs. -/
def nlist (iv : Zp m → Zp m) (qs : List (Zp m × Nat × Nat)) : List (Zp m × Zp m) := PairNorm.flat m (BBNorm.conv m iv qs)

theorem idx_mem (iv : Zp m → Zp m) : ∀ qs : List (Zp m × Nat × Nat), ∀ q, q ∈ qs →
    q.1 ∈ ConjUnit.Fs m (nlist m iv qs) ∧ (ring m).mul (StickBB.e m) q.1 ∈ ConjUnit.Fs m (nlist m iv qs)
  | [], _, h => nomatch h
  | r :: qs, q, h => by
    cases h with
    | head => exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    | tail _ h' =>
      obtain ⟨h1, h2⟩ := idx_mem iv qs q h'
      exact ⟨List.Mem.tail _ (List.Mem.tail _ h1), List.Mem.tail _ (List.Mem.tail _ h2)⟩

include hpr hk hPn hlt hz hce in
/-- **flags of the factors**: index e0 ⇒ p·unit, other indices ⇒ unit. -/
theorem ok_ees (iv : Zp m → Zp m) (q0 : Zp m × Nat × Nat) (qs : List (Zp m × Nat × Nat)) (h1 : q0.1 = (ring m).one)
    (hN : ModN.ModN m (NormEval.nrm m α (nlist m iv (q0 :: qs))) (nsm (gring LibInt.intR m) (J + 1 + 1) (gring LibInt.intR m).one))
    (hs : sumK (ring M) (fun b : Zp m => pw (ring M) z b.val) (L m) = (ring M).zero)
    (hse : sumK (ring M) (fun b : Zp m => pw (ring M) (pw (ring M) z e0.val) b.val) (L m) = (ring M).zero)
    (h0 : RedP2.red J M (ConjUnit.Y M m z α (ring m).one) = (ring (J + 1)).zero)
    (he : e0 ∈ ConjUnit.Fs m (nlist m iv (q0 :: qs))) :
    ∀ qt : List (Zp m × Nat × Nat), (∀ q, q ∈ qt → q ∈ q0 :: qs) →
      ProdVal.Ok (ring M) (ExactP2.P J M) (ees M m α e0 (pw (ring M) z e0.val) qt) := by
  have hz' := hz_e M m z hz e0
  have h0' : RedP2.red J M (ConjUnit.Y M m (pw (ring M) z e0.val) α e0) = (ring (J + 1)).zero := by
    rw [y_bridge M m z hz α e0 c0 hce]; exact h0
  obtain ⟨U, w, hU, hw⟩ := ConjUnit.conj_P J M k' n hpr hk hPn hlt m z hz α
    (iv q0.1, q0.1) ((iv ((ring m).mul (StickBB.e m) q0.1), (ring m).mul (StickBB.e m) q0.1) :: PairNorm.flat m (BBNorm.conv m iv qs))
    h1 hN hs h0
  have entry : ∀ f, f ∈ ConjUnit.Fs m (nlist m iv (q0 :: qs)) →
      ((decide (f = e0) = true → ∃ U w, ConjUnit.Y M m (pw (ring M) z e0.val) α f = (ring M).mul (ExactP2.P J M) U ∧
          (ring M).mul U w = (ring M).one) ∧
        (decide (f = e0) = false → ∃ w, (ring M).mul (ConjUnit.Y M m (pw (ring M) z e0.val) α f) w = (ring M).one)) :=
    fun f hf => ⟨fun hd => by
        have hfe : f = e0 := of_decide_eq_true hd
        rw [hfe, y_bridge M m z hz α e0 c0 hce]
        exact ⟨U, w, hU, hw⟩,
      fun hd => ConjUnit.conj_unit J M k' n hpr hk hPn hlt m _ hz' α _ hN hse e0 h0' he f hf
        (fun h => (of_decide_eq_false hd) h.symm)⟩
  intro qt
  induction qt with
  | nil => intro _; exact True.intro
  | cons q qt ih =>
    intro hsub
    obtain ⟨m1, m2⟩ := idx_mem m iv (q0 :: qs) q (hsub q (List.Mem.head _))
    exact And.intro (entry _ m2).1 (And.intro (entry _ m2).2 (And.intro (entry _ m1).1 (And.intro (entry _ m1).2
      (ih (fun r hr => hsub r (List.Mem.tail _ hr))))))

include hpr hk hPn hlt hz hce in
/-- **v_(P_e)(σ_(−1)B) = fexp**: φ_(z^e)(σ_(−1)B) = P^F·U, U a unit. -/
theorem bbar_val (iv : Zp m → Zp m) (q0 : Zp m × Nat × Nat) (qs : List (Zp m × Nat × Nat)) (h1 : q0.1 = (ring m).one)
    (hN : ModN.ModN m (NormEval.nrm m α (nlist m iv (q0 :: qs))) (nsm (gring LibInt.intR m) (J + 1 + 1) (gring LibInt.intR m).one))
    (hs : sumK (ring M) (fun b : Zp m => pw (ring M) z b.val) (L m) = (ring M).zero)
    (hse : sumK (ring M) (fun b : Zp m => pw (ring M) (pw (ring M) z e0.val) b.val) (L m) = (ring M).zero)
    (h0 : RedP2.red J M (ConjUnit.Y M m z α (ring m).one) = (ring (J + 1)).zero)
    (he : e0 ∈ ConjUnit.Fs m (nlist m iv (q0 :: qs))) :
    ∃ U w, CycEis.phz (ring M) m (pw (ring M) z e0.val)
        (StickBB.J m (AbsPair.Bp (gring LibInt.intR m) (StickBB.ents m α (q0 :: qs))))
      = (ring M).mul (pw (ring M) (ExactP2.P J M) (ProdVal.fexp (ees M m α e0 (pw (ring M) z e0.val) (q0 :: qs)))) U ∧
      (ring M).mul U w = (ring M).one := by
  rw [J_Bp, PhzPw.phz_Bp (ring M) m _ (hz_e M m z hz e0), ev_prd]
  exact ProdVal.pv (ring M) (ExactP2.P J M) _
    (ok_ees J M k' n hpr hk hPn hlt m z hz α e0 c0 hce iv q0 qs h1 hN hs hse h0 he (q0 :: qs) (fun _ h => h))

end BbarVal

#print axioms BbarVal.hz_e
#print axioms BbarVal.y_bridge
#print axioms BbarVal.J_mul
#print axioms BbarVal.J_one
#print axioms BbarVal.J_Bp
#print axioms BbarVal.ev_prd
#print axioms BbarVal.idx_mem
#print axioms BbarVal.ok_ees
#print axioms BbarVal.bbar_val

/-
  lang/CycPkAut — σ_a : ζ ↦ ζ^a is an automorphism of ℚ(ζ_(p^(k+1))) whenever ab = 1 + pt (P1j tool J3).
  With X = y^N, N = p^k, Φ_(p^(k+1)) = Φ_p(X), and Φ_p(X^a) = Φ_p(X) · Q (the identity of CycAut.phi_dvd with y replaced
  by X; it needs only that X − 1 cancels in ℤ[y], which holds for X = y^N, N ≥ 1). Since (y^a)^N = X^a,
  Φ_(p^(k+1))(y^a) = Φ_(p^(k+1)) · Q, so y^a is a root (PolyEv, DvdZero).
    cfY0, low_shift, cancelN     y^N Z = Z ⇒ Z = 0; (y^N − 1) cancels in ℤ[y]
    QdX, phi_dvdX                Φ_n(X^a) = Φ_n(X) · Q when ab = 1 + nk and X − 1 cancels
    ev_phi, sigPk                Φ_(p^(k+1))(y^a) = Φ_p(X^a); σ_a ∈ Aut ℚ(ζ_(p^(k+1)))
  Lean 4 core plus lang/CycPk, lang/PolyEv, lang/DvdZero; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycPk
import lang.PolyEv
import lang.DvdZero

namespace CycPkAut

open NumField ZPDeg ZPMod ZPRing PDiv CycAut GalFin

theorem cfY0 (g : T) : cf (polyR.mul Y g).1 0 = 0 := by
  have e : polyR.mul Y g = nz (0 :: g.1) := (congrArg (polyR.mul Y) (CycPk.nzv g)).symm.trans (nz_cons0 g.1).symm
  (rw [e, cf_nz]) <;> rfl

theorem low_shift (g : T) : ∀ N k, k < N → cf (polyR.mul (Frobenius.pw polyR Y N) g).1 k = 0
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | N + 1, k, h => by
    show cf (polyR.mul (polyR.mul (Frobenius.pw polyR Y N) Y) g).1 k = 0
    rw [(by lib_ring : polyR.mul (polyR.mul (Frobenius.pw polyR Y N) Y) g = polyR.mul Y (polyR.mul (Frobenius.pw polyR Y N) g))]
    cases k with
    | zero => exact cfY0 _
    | succ k => exact (CycPk.cfY _ k).trans (low_shift g N k (Nat.lt_of_succ_lt_succ h))

/-- **(y^N − 1) Z = 0 ⇒ Z = 0**, N ≥ 1. -/
theorem cancelN (N : Nat) (hN : 1 ≤ N) (Z : T)
    (h : polyR.mul (polyR.add (Frobenius.pw polyR Y N) (polyR.neg polyR.one)) Z = polyR.zero) : Z = polyR.zero := by
  have hZ : polyR.mul (Frobenius.pw polyR Y N) Z = Z :=
    calc polyR.mul (Frobenius.pw polyR Y N) Z
        = polyR.add (polyR.mul (polyR.add (Frobenius.pw polyR Y N) (polyR.neg polyR.one)) Z) Z := by lib_ring
      _ = polyR.add polyR.zero Z := by rw [h]
      _ = Z := by lib_ring
  have per : ∀ i, cf Z.1 (i + N) = cf Z.1 i := fun i => by
    have e : cf (polyR.mul (Frobenius.pw polyR Y N) Z).1 (i + N) = cf Z.1 (i + N) := by rw [hZ]
    exact e.symm.trans (CycPk.shiftN Z i N)
  have lowZ : ∀ k, k < N → cf Z.1 k = 0 := fun k hk => by
    have e : cf (polyR.mul (Frobenius.pw polyR Y N) Z).1 k = cf Z.1 k := by rw [hZ]
    exact e.symm.trans (low_shift Z N k hk)
  have all : ∀ B k, k < B → cf Z.1 k = 0 := by
    intro B
    induction B with
    | zero => intro k h; exact absurd h (Nat.not_lt_zero k)
    | succ B ih =>
      intro k h
      match Nat.lt_or_ge k N with
      | Or.inl hk => exact lowZ k hk
      | Or.inr hk =>
        match Nat.le.dest hk with
        | ⟨i, hi⟩ =>
          have h1 : i + 1 ≤ N + i := by
            rw [(by lib_nat : N + i = i + N)]
            exact Nat.add_le_add_left hN i
          have h2 : N + i < B + 1 := by rw [hi]; exact h
          rw [← hi, (by lib_nat : N + i = i + N)]
          exact (per i).trans (ih i (Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt h1 h2)))
  exact eqT Z polyR.zero fun k => (all (k + 1) k (Nat.lt_succ_self k)).trans (cf_nil k).symm

/-- the cofactor with Φ_n(X^a) = Φ_n(X) Q. -/
def QdX (X : T) (n a b k : Nat) : T :=
  polyR.add (polyR.mul (gs polyR (Frobenius.pw polyR X a) b) (gs polyR (Frobenius.pw polyR X n) a))
    (polyR.neg (polyR.mul X (polyR.mul (gs polyR (Frobenius.pw polyR X n) k) (gs polyR (Frobenius.pw polyR X a) n))))

/-- **Φ_n(X^a) = Φ_n(X) · Q** when ab = 1 + nk and X − 1 cancels. -/
theorem phi_dvdX (X : T) (hc : ∀ Z : T, polyR.mul (polyR.add X (polyR.neg polyR.one)) Z = polyR.zero → Z = polyR.zero)
    (n a b k : Nat) (hab : a * b = 1 + n * k) :
    gs polyR (Frobenius.pw polyR X a) n = polyR.mul (gs polyR X n) (QdX X n a b k) := by
  have e1 : Frobenius.pw polyR (Frobenius.pw polyR X a) n = Frobenius.pw polyR (Frobenius.pw polyR X n) a := by
    rw [CycAut.pw_pw polyR, CycAut.pw_pw polyR, (by lib_nat : a * n = n * a)]
  have h1 : polyR.mul (polyR.add (Frobenius.pw polyR X a) (polyR.neg polyR.one)) (gs polyR (Frobenius.pw polyR X a) n)
      = polyR.mul (polyR.add (Frobenius.pw polyR X n) (polyR.neg polyR.one)) (gs polyR (Frobenius.pw polyR X n) a) :=
    (geo polyR _ n).trans ((congrArg (fun t => polyR.add t (polyR.neg polyR.one)) e1).trans (geo polyR _ a).symm)
  have e2 : Frobenius.pw polyR (Frobenius.pw polyR X a) b
      = polyR.mul (Frobenius.pw polyR X 1) (Frobenius.pw polyR (Frobenius.pw polyR X n) k) := by
    rw [CycAut.pw_pw polyR, CycAut.pw_pw polyR, hab, CycAut.pw_add polyR]
  have h2 : polyR.mul (polyR.add (Frobenius.pw polyR X a) (polyR.neg polyR.one)) (gs polyR (Frobenius.pw polyR X a) b)
      = polyR.add (polyR.mul X (polyR.mul (polyR.add (Frobenius.pw polyR X n) (polyR.neg polyR.one))
          (gs polyR (Frobenius.pw polyR X n) k))) (polyR.add X (polyR.neg polyR.one)) := by
    rw [geo polyR _ b, geo polyR _ k, e2]
    show polyR.add (polyR.mul (polyR.mul polyR.one X) (Frobenius.pw polyR (Frobenius.pw polyR X n) k)) (polyR.neg polyR.one)
      = polyR.add (polyR.mul X (polyR.add (Frobenius.pw polyR (Frobenius.pw polyR X n) k) (polyR.neg polyR.one)))
          (polyR.add X (polyR.neg polyR.one))
    lib_ring
  have hk := key polyR X (Frobenius.pw polyR X a) (Frobenius.pw polyR X n) (gs polyR X n)
    (gs polyR (Frobenius.pw polyR X a) n) (gs polyR (Frobenius.pw polyR X a) b) (gs polyR (Frobenius.pw polyR X n) a)
    (gs polyR (Frobenius.pw polyR X n) k) h1 h2 (geo polyR X n)
  exact eq_of_sub polyR _ _ (hc _ (mul_sub_zero polyR _ _ _ hk))

/-- **Φ_(p^(k+1))(y^a) = Φ_p(X^a)**, X = y^N. -/
theorem ev_phi (N a P : Nat) :
    PolyEv.evT (nz (mono a)) (gs polyR (Frobenius.pw polyR Y N) P).1
      = gs polyR (Frobenius.pw polyR (Frobenius.pw polyR Y N) a) P := by
  show PolyEv.E (nz (mono a)) (gs polyR (Frobenius.pw polyR Y N) P) = _
  rw [PolyEv.E_gs, PolyEv.E_pw, PolyEv.E_Y, nz_mono, CycAut.pw_pw polyR Y a N, CycAut.pw_pw polyR Y N a, Nat.mul_comm a N]

/-- **σ_a : ζ ↦ ζ^a ∈ Aut ℚ(ζ_(p^(k+1)))**, ab = 1 + pt. -/
def sigPk (j k : Nat) (hp : PrimeN (j + 1 + 1)) (a b t : Nat) (hab : a * b = 1 + (j + 1 + 1) * t) :
    Aut (CycPk.nfCycPk j k hp) where
  s := mono a
  d := 1
  pos := Nat.le_refl 1
  root := by
    have E : nz (hcomp (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 (mono a) (Int.ofNat 1)) = polyR.mul (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)) (QdX (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1) a b t) :=
      (PolyEv.hcomp_E _ _).trans ((ev_phi ((j + 1 + 1) ^ k) a (j + 1 + 1)).trans
        (phi_dvdX _ (cancelN ((j + 1 + 1) ^ k) (CycPk.hN j k)) (j + 1 + 1) a b t hab))
    exact DvdZero.dvd_zero (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 _ (CycPk.phiPk_monic j k) (QdX (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1) a b t).1
      (fun i => (cf_nz _ i).symm.trans ((congrArg (fun t : T => cf t.1 i) E).trans ((cfM _ _ i).trans
        (mul_comm_cf _ _ i))))

end CycPkAut

#print axioms CycPkAut.cfY0
#print axioms CycPkAut.low_shift
#print axioms CycPkAut.cancelN
#print axioms CycPkAut.QdX
#print axioms CycPkAut.phi_dvdX
#print axioms CycPkAut.ev_phi
#print axioms CycPkAut.sigPk

/-
  lib/SymPhi.lean — T46 shared library (G1730–G1733): residues modulo a rational prime q = K1 + 1 in ℤ[ζ_ℓ]
  (ℓ = n + 2, q ∤ ℓ):  α ≡ β (mod q) :⇔ α = β + q·W.

    CongQ, cong_refl, cong_mul, cong_pow
    mod_inv_phi   q ∤ N(α) ⇒ ∃ β, αβ ≡ 1 (mod q)
    fermat_phi    q ∤ N(α), q^f = 1 + ℓE ⇒ α^(ℓE) ≡ 1 (mod q)
    sym_root      (α^E)^ℓ ≡ 1 (mod q)
    sym_mul       (αβ)^E = α^E β^E
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobFix
import lib.NormAdj
import lib.PrimaryExist

namespace LibSymPhi
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibZp LibHeckeHom

variable (n : Nat) (Q : TP Int n)

/-- α ≡ β (mod Q) -/
def CongQ (α β : TP Int n) : Prop := ∃ W : TP Int n, α = (phiR n).add β ((phiR n).mul Q W)

theorem cong_refl (α : TP Int n) : CongQ n Q α α := ⟨(phiR n).zero, by lib_ring⟩

theorem cong_mul (α β γ δ : TP Int n) (h1 : CongQ n Q α β) (h2 : CongQ n Q γ δ) :
    CongQ n Q ((phiR n).mul α γ) ((phiR n).mul β δ) := by
  obtain ⟨W, hW⟩ := h1
  obtain ⟨V, hV⟩ := h2
  refine ⟨(phiR n).add ((phiR n).add ((phiR n).mul β V) ((phiR n).mul W δ)) ((phiR n).mul ((phiR n).mul Q W) V), ?_⟩
  rw [hW, hV]; lib_ring

theorem cong_pow (α β : TP Int n) (h : CongQ n Q α β) : ∀ e, CongQ n Q (pw (phiR n) α e) (pw (phiR n) β e)
  | 0 => cong_refl n Q _
  | e + 1 => cong_mul n Q _ _ _ _ (cong_pow α β h e) h

theorem sym_mul (α β : TP Int n) (E : Nat) : pw (phiR n) ((phiR n).mul α β) E = (phiR n).mul (pw (phiR n) α E) (pw (phiR n) β E) :=
  LibEuler.mul_pw_r (phiR n) α β E

/-- **q ∤ N(α) ⇒ α is invertible mod q.** -/
theorem mod_inv_phi (hn : 1 ≤ n) (K1 : Nat) (h1 : 1 ≤ K1) (hp : Prime1 K1) (α : TP Int n)
    (hN : ∀ c : Int, LibNormPhi.nP n α ≠ LibInt.intR.mul c (Int.ofNat (K1 + 1))) :
    ∃ β : TP Int n, CongQ n (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) ((phiR n).mul α β) (phiR n).one := by
  let F := znR K1
  have hz := castZ_hom F
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  have h10 := LibFrobPhi.one_ne_zero K1 h1
  have hx : castZ F (LibNormPhi.nP n α) ≠ F.zero := fun h => by
    obtain ⟨c, hc⟩ := LibIntDvdCast.castZ_zero_dvd F K1 hp (LibFrobPhi.castN_q_zero K1) h10 _ h
    exact hN c hc
  obtain ⟨y, hy⟩ := zp_inv K1 hp _ hx
  obtain ⟨c, hc⟩ := LibIntDvdCast.castZ_zero_dvd F K1 hp (LibFrobPhi.castN_q_zero K1) h10
    (LibInt.intR.add (LibInt.intR.mul (LibNormPhi.nP n α) (Int.ofNat y.val)) (LibInt.intR.neg LibInt.intR.one)) (by
      rw [hz.2.2.1, LibFrobCyc.hom_neg LibInt.intR F _ hz, hz.2.2.2, hz.2.1,
        show castZ F (Int.ofNat y.val) = castN F y.val from rfl, LibPrimaryExist.castN_val_eq, hy]; lib_ring)
  refine ⟨(phiR n).mul (LibNormAdj.adjB LibInt.intR n (phig n) (phig_supp n) α) (mono LibInt.intR n 0 (Int.ofNat y.val)),
    mono LibInt.intR n 0 c, ?_⟩
  have ha : (phiR n).mul α (LibNormAdj.adjB LibInt.intR n (phig n) (phig_supp n) α) = mono LibInt.intR n 0 (LibNormPhi.nP n α) :=
    LibNormAdj.adj_mul LibInt.intR n (phig n) (phig_supp n) hn α
  have e : LibInt.intR.mul (LibNormPhi.nP n α) (Int.ofNat y.val)
      = LibInt.intR.add LibInt.intR.one (LibInt.intR.mul c (Int.ofNat (K1 + 1))) := by
    rw [← hc]; generalize LibInt.intR.mul (LibNormPhi.nP n α) (Int.ofNat y.val) = u; lib_ring
  have mM : ∀ a b : Int, mono LibInt.intR n 0 (LibInt.intR.mul a b) = (phiR n).mul (mono LibInt.intR n 0 a) (mono LibInt.intR n 0 b) :=
    fun a b => hm.2.2.2 a b
  have mA : ∀ a b : Int, mono LibInt.intR n 0 (LibInt.intR.add a b) = (phiR n).add (mono LibInt.intR n 0 a) (mono LibInt.intR n 0 b) :=
    fun a b => hm.2.2.1 a b
  rw [← (phiR n).mul_assoc, ha, ← mM, e, mA, mM, show mono LibInt.intR n 0 LibInt.intR.one = (phiR n).one from hm.2.1]
  generalize mono LibInt.intR n 0 c = C; generalize mono LibInt.intR n 0 (Int.ofNat (K1 + 1)) = Qq; lib_ring

/-- **q ∤ N(α), q^f = 1 + ℓE ⇒ α^(ℓE) ≡ 1 (mod q).** -/
theorem fermat_phi (hn : 1 ≤ n) (K1 : Nat) (h1 : 1 ≤ K1) (hp : Prime1 K1) (b q' : Nat) (hab : (K1 + 1) * b = 1 + q' * (n + 2))
    (f E : Nat) (hs : (K1 + 1) ^ f = 1 + (n + 2) * E) (α : TP Int n)
    (hN : ∀ c : Int, LibNormPhi.nP n α ≠ LibInt.intR.mul c (Int.ofNat (K1 + 1))) :
    CongQ n (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) (pw (phiR n) α ((n + 2) * E)) (phiR n).one := by
  obtain ⟨β, V, hV⟩ := mod_inv_phi n hn K1 h1 hp α hN
  obtain ⟨W, hW⟩ := LibFrobFix.frob_fix n hn K1 h1 hp b q' hab f E (hs.trans (by rw [Nat.mul_comm])) α
  rw [hs, LibEuler.pw_add_r] at hW
  generalize mono LibInt.intR n 0 (Int.ofNat (K1 + 1)) = Qq at hV hW ⊢
  generalize pw (phiR n) α ((n + 2) * E) = X at hW ⊢
  refine ⟨(phiR n).add ((phiR n).add V ((phiR n).mul W β)) ((phiR n).neg ((phiR n).mul X V)), ?_⟩
  have e1 : (phiR n).mul ((phiR n).mul α X) β = (phiR n).mul ((phiR n).add α ((phiR n).mul Qq W)) β := by
    rw [← hW]; show (phiR n).mul ((phiR n).mul α X) β = (phiR n).mul ((phiR n).mul ((phiR n).mul (phiR n).one α) X) β; lib_ring
  have e2 : X = (phiR n).add ((phiR n).mul ((phiR n).mul α X) β) ((phiR n).neg ((phiR n).mul X ((phiR n).mul Qq V))) := by
    have : (phiR n).mul ((phiR n).mul α X) β = (phiR n).mul X ((phiR n).mul α β) := by lib_ring
    rw [this, hV]; lib_ring
  have e3 : (phiR n).mul ((phiR n).add α ((phiR n).mul Qq W)) β
      = (phiR n).add ((phiR n).add (phiR n).one ((phiR n).mul Qq V)) ((phiR n).mul ((phiR n).mul Qq W) β) := by
    rw [show (phiR n).mul ((phiR n).add α ((phiR n).mul Qq W)) β = (phiR n).add ((phiR n).mul α β) ((phiR n).mul ((phiR n).mul Qq W) β) by lib_ring, hV]
  conv => lhs; rw [e2, e1, e3]
  lib_ring

/-- **(α^E)^ℓ ≡ 1 (mod q).** -/
theorem sym_root (hn : 1 ≤ n) (K1 : Nat) (h1 : 1 ≤ K1) (hp : Prime1 K1) (b q' : Nat) (hab : (K1 + 1) * b = 1 + q' * (n + 2))
    (f E : Nat) (hs : (K1 + 1) ^ f = 1 + (n + 2) * E) (α : TP Int n)
    (hN : ∀ c : Int, LibNormPhi.nP n α ≠ LibInt.intR.mul c (Int.ofNat (K1 + 1))) :
    CongQ n (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) (pw (phiR n) (pw (phiR n) α E) (n + 2)) (phiR n).one := by
  rw [← LibEuler.pw_mul_r, Nat.mul_comm]
  exact fermat_phi n hn K1 h1 hp b q' hab f E hs α hN

end LibSymPhi

#print axioms LibSymPhi.cong_refl
#print axioms LibSymPhi.cong_mul
#print axioms LibSymPhi.cong_pow
#print axioms LibSymPhi.sym_mul
#print axioms LibSymPhi.mod_inv_phi
#print axioms LibSymPhi.fermat_phi
#print axioms LibSymPhi.sym_root

/-
  lib/FrobFix.lean — T46 shared library (G1723, G1724): iterated Frobenius in ℤ[ζ_ℓ] at a rational prime q = K1 + 1.

    sigIt         σ_q iterated f times
    sigIt_hom, sigIt_c, sigIt_t   (σ_q^f is a ring map fixing ℤ, sending ζ to ζ^(q^f))
    frob_iter     α^(q^f) = σ_q^f(α) + q·W
    tpow_fix      q^f = 1 + sℓ ⇒ ζ^(q^f) = ζ
    frob_fix      q^f ≡ 1 (mod ℓ) ⇒ α^(q^f) = α + q·W
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobPhi
import lib.NormModEll

namespace LibFrobFix
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibZp LibHeckeHom

variable (n : Nat) (hn : 1 ≤ n) (q : Nat)

/-- σ_q iterated f times -/
def sigIt : Nat → TP Int n → TP Int n
  | 0 => fun X => X
  | f + 1 => fun X => sig n q (sigIt f X)

theorem sigIt_hom (b q' : Nat) (hab : q * b = 1 + q' * (n + 2)) (hn : 1 ≤ n) : ∀ f, IsHom (phiR n) (phiR n) (sigIt n q f)
  | 0 => ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | f + 1 => by
    have hh := sig_hom n hn q b q' hab
    have hi := sigIt_hom b q' hab hn f
    refine ⟨?_, ?_, fun x y => ?_, fun x y => ?_⟩
    · show sig n q (sigIt n q f _) = _; rw [hi.1, hh.1]
    · show sig n q (sigIt n q f _) = _; rw [hi.2.1, hh.2.1]
    · show sig n q (sigIt n q f _) = (phiR n).add (sig n q (sigIt n q f x)) (sig n q (sigIt n q f y)); rw [hi.2.2.1, hh.2.2.1]
    · show sig n q (sigIt n q f _) = (phiR n).mul (sig n q (sigIt n q f x)) (sig n q (sigIt n q f y)); rw [hi.2.2.2, hh.2.2.2]

theorem sigIt_c (c : Int) : ∀ f, sigIt n q f (mono LibInt.intR n 0 c) = mono LibInt.intR n 0 c
  | 0 => rfl
  | f + 1 => by show sig n q (sigIt n q f _) = _; rw [sigIt_c c f, LibNormGal.sig_c' n]

include hn in
theorem sigIt_t (b q' : Nat) (hab : q * b = 1 + q' * (n + 2)) : ∀ f, sigIt n q f (tt LibInt.intR n) = pw (phiR n) (tt LibInt.intR n) (q ^ f)
  | 0 => (show tt LibInt.intR n = (phiR n).mul (phiR n).one (tt LibInt.intR n) by lib_ring)
  | f + 1 => by
    have hh := sig_hom n hn q b q' hab
    show sig n q (sigIt n q f _) = pw (phiR n) (tt LibInt.intR n) (q ^ f * q)
    rw [sigIt_t b q' hab f, LibFrobCyc.hom_pw (phiR n) (phiR n) _ hh, sig_t n hn, ← LibEuler.pw_mul_r, Nat.mul_comm]

include hn in
/-- **α^(q^f) = σ_q^f(α) + q·W.** -/
theorem frob_iter (K1 : Nat) (h1 : 1 ≤ K1) (hp : Prime1 K1) (b q' : Nat) (hab : (K1 + 1) * b = 1 + q' * (n + 2))
    (α : TP Int n) : ∀ f, ∃ W : TP Int n, pw (phiR n) α ((K1 + 1) ^ f)
      = (phiR n).add (sigIt n (K1 + 1) f α) ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) W)
  | 0 => ⟨(phiR n).zero, by
      show (phiR n).mul (phiR n).one α = (phiR n).add α ((phiR n).mul _ (phiR n).zero); lib_ring⟩
  | f + 1 => by
    obtain ⟨W, hW⟩ := frob_iter K1 h1 hp b q' hab α f
    have hq : castN (phiR n) (K1 + 1) = mono LibInt.intR n 0 (Int.ofNat (K1 + 1)) := LibValOneMinus.castN_phi n (K1 + 1)
    obtain ⟨V, hV⟩ := LibFrobEll.frob_add_dvd (phiR n) K1 hp (sigIt n (K1 + 1) f α)
      ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) W)
    obtain ⟨W2, hW2⟩ := LibFrobPhi.frob_phi n hn K1 h1 hp b q' hab (sigIt n (K1 + 1) f α)
    refine ⟨(phiR n).add ((phiR n).add W2 V)
      ((phiR n).mul (pw (phiR n) (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) K1) (pw (phiR n) W (K1 + 1))), ?_⟩
    show pw (phiR n) α ((K1 + 1) ^ f * (K1 + 1)) = (phiR n).add (sig n (K1 + 1) (sigIt n (K1 + 1) f α)) _
    rw [LibEuler.pw_mul_r, hW, hV, LibEuler.mul_pw_r, hW2, hq,
      show pw (phiR n) (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) (K1 + 1)
        = (phiR n).mul (pw (phiR n) (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) K1) (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) from rfl]
    generalize mono LibInt.intR n 0 (Int.ofNat (K1 + 1)) = Q; generalize sig n (K1 + 1) (sigIt n (K1 + 1) f α) = S
    generalize pw (phiR n) Q K1 = Qk; generalize pw (phiR n) W (K1 + 1) = Wq; lib_ring

include hn in
theorem tpow_fix (s : Nat) (e : q = 1 + s * (n + 2)) : pw (phiR n) (tt LibInt.intR n) q = tt LibInt.intR n := by
  rw [e, LibChebPow.pw_add (phiR n), Nat.mul_comm, LibEuler.pw_mul_r, LibPhiProj.t_pow_phi n hn, LibFermat.pw_one]
  show (phiR n).mul ((phiR n).mul (phiR n).one (tt LibInt.intR n)) (phiR n).one = _; lib_ring

include hn in
/-- **q^f ≡ 1 (mod ℓ) ⇒ α^(q^f) = α + q·W.** -/
theorem frob_fix (K1 : Nat) (h1 : 1 ≤ K1) (hp : Prime1 K1) (b q' : Nat) (hab : (K1 + 1) * b = 1 + q' * (n + 2))
    (f s : Nat) (hs : (K1 + 1) ^ f = 1 + s * (n + 2)) (α : TP Int n) :
    ∃ W : TP Int n, pw (phiR n) α ((K1 + 1) ^ f) = (phiR n).add α ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) W) := by
  obtain ⟨W, hW⟩ := frob_iter n hn K1 h1 hp b q' hab α f
  have hid : sigIt n (K1 + 1) f α = α :=
    LibNormModEll.hom_ext n hn (phiR n) (sigIt n (K1 + 1) f) (fun X => X) (sigIt_hom n (K1 + 1) b q' hab hn f)
      ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (fun c => sigIt_c n (K1 + 1) c f)
      ((sigIt_t n hn (K1 + 1) b q' hab f).trans (tpow_fix n hn _ s hs)) α
  rw [hid] at hW; exact ⟨W, hW⟩

end LibFrobFix

#print axioms LibFrobFix.sigIt_hom
#print axioms LibFrobFix.sigIt_c
#print axioms LibFrobFix.sigIt_t
#print axioms LibFrobFix.frob_iter
#print axioms LibFrobFix.tpow_fix
#print axioms LibFrobFix.frob_fix

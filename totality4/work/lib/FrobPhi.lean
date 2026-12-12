/-
  lib/FrobPhi.lean — T46 shared library (G1720–G1722): the Frobenius congruence in ℤ[ζ_ℓ] at a rational prime q
  (q = K1 + 1 prime, ℓ = n + 2, q invertible mod ℓ):  α^q = σ_q(α) + q·W.

    sum_frob     (Σ f)^q = Σ f^q + q·W        (any commutative ring)
    castN_q_zero q = 0 in 𝔽_q
    int_fermat   a^q = a + q·c in ℤ
    frob_phi     α^q = σ_q(α) + q·W in ℤ[ζ_ℓ]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobEll
import lib.IntDvdCast
import lib.FrobCyc
import lib.NormGal
import lib.ValOneMinus

namespace LibFrobPhi
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibZp LibHeckeHom

section Gen
variable {R : Type} (K : CRing R) (K1 : Nat) (hp : Prime1 K1)

include hp in
/-- **(Σ f)^q = Σ f^q + q·W.** -/
theorem sum_frob {A : Type} (f : A → R) : ∀ l : List A, ∃ W : R,
    pw K (sum (toSemi K) f l) (K1 + 1) = K.add (sum (toSemi K) (fun x => pw K (f x) (K1 + 1)) l) (K.mul (castN K (K1 + 1)) W)
  | [] => ⟨K.zero, by
      show pw K K.zero (K1 + 1) = K.add K.zero (K.mul (castN K (K1 + 1)) K.zero)
      rw [LibFrobCastZ.pw_zero_succ K K1]; generalize castN K (K1 + 1) = c; lib_ring⟩
  | x :: l => by
    obtain ⟨W, hW⟩ := sum_frob f l
    obtain ⟨V, hV⟩ := LibFrobEll.frob_add_dvd K K1 hp (f x) (sum (toSemi K) f l)
    refine ⟨K.add V W, ?_⟩
    show pw K (K.add (f x) (sum (toSemi K) f l)) (K1 + 1) = K.add (K.add (pw K (f x) (K1 + 1)) (sum (toSemi K) (fun x => pw K (f x) (K1 + 1)) l)) _
    rw [hV, hW]; generalize castN K (K1 + 1) = c; generalize pw K (f x) (K1 + 1) = a
    generalize sum (toSemi K) (fun x => pw K (f x) (K1 + 1)) l = s; lib_ring

end Gen

theorem castN_q_zero (K1 : Nat) : castN (znR K1) (K1 + 1) = (znR K1).zero :=
  LibZp.eq_zero_of_val K1 ((LibFermat.castN_val K1 (K1 + 1)).trans (md_zero_of_dvd (pos K1) (LibGcd.dvd_refl' _)))

theorem one_ne_zero (K1 : Nat) (h1 : 1 ≤ K1) : (znR K1).one ≠ (znR K1).zero := fun h => by
  have e := congrArg Subtype.val h
  have e1 : ((znR K1).one).val = 1 := md_of_lt (pos K1) (Nat.succ_lt_succ h1)
  rw [e1] at e; exact Nat.noConfusion e

/-- **a^q ≡ a (mod q) in ℤ.** -/
theorem int_fermat (K1 : Nat) (h1 : 1 ≤ K1) (hp : Prime1 K1) (a : Int) :
    ∃ c : Int, pw LibInt.intR a (K1 + 1) = LibInt.intR.add a (LibInt.intR.mul c (Int.ofNat (K1 + 1))) := by
  let F := znR K1
  have hz := castZ_hom F
  obtain ⟨c, hc⟩ := LibIntDvdCast.castZ_zero_dvd F K1 hp (castN_q_zero K1) (one_ne_zero K1 h1)
    (LibInt.intR.add (pw LibInt.intR a (K1 + 1)) (LibInt.intR.neg a)) (by
      rw [hz.2.2.1, LibFrobCyc.hom_neg LibInt.intR F _ hz, LibFrobCyc.hom_pw LibInt.intR F _ hz, LibFermat.fermat K1 hp]
      generalize castZ F a = u; lib_ring)
  refine ⟨c, ?_⟩
  rw [← hc]; generalize pw LibInt.intR a (K1 + 1) = u; lib_ring

/-- **Frobenius congruence: α^q = σ_q(α) + q·W in ℤ[ζ_ℓ].** -/
theorem frob_phi (n : Nat) (hn : 1 ≤ n) (K1 : Nat) (h1 : 1 ≤ K1) (hp : Prime1 K1) (b q' : Nat)
    (hab : (K1 + 1) * b = 1 + q' * (n + 2)) (α : TP Int n) :
    ∃ W : TP Int n, pw (phiR n) α (K1 + 1) = (phiR n).add (sig n (K1 + 1) α) ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))) W) := by
  have hh := sig_hom n hn (K1 + 1) b q' hab
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  let f : Nat → TP Int n := fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n α k)) (pw (phiR n) (tt LibInt.intR n) k)
  have hd : α = sum (toSemi (phiR n)) f (rng (n + 1)) := LibQNorm.decomp_sum LibInt.intR n (phig n) (phig_supp n) hn α
  let h : Nat → TP Int n := fun k => (phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n α k))
    (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) (K1 + 1)) k)
  have hsig : sig n (K1 + 1) α = sum (toSemi (phiR n)) h (rng (n + 1)) := by
    refine (congrArg (sig n (K1 + 1)) hd).trans ?_
    rw [LibNormHom.hom_sum (phiR n) (phiR n) _ hh]
    exact sum_ext (toSemi (phiR n)) _ _ (fun k => by
      show sig n (K1 + 1) ((phiR n).mul _ _) = _
      rw [hh.2.2.2, LibNormGal.sig_c' n, LibFrobCyc.hom_pw (phiR n) (phiR n) _ hh, sig_t n hn]) _
  have hq : castN (phiR n) (K1 + 1) = mono LibInt.intR n 0 (Int.ofNat (K1 + 1)) := LibValOneMinus.castN_phi n (K1 + 1)
  obtain ⟨W1, hW1⟩ := sum_frob (phiR n) K1 hp f (rng (n + 1))
  obtain ⟨G, hG⟩ := LibFrobEll.sum_dvd (phiR n) (castN (phiR n) (K1 + 1))
    (fun k => (phiR n).add (pw (phiR n) (f k) (K1 + 1)) ((phiR n).neg (h k))) (rng (n + 1)) (fun k _ => by
      obtain ⟨c, hc⟩ := int_fermat K1 h1 hp (coeff LibInt.intR n α k)
      refine ⟨(phiR n).mul (mono LibInt.intR n 0 c) (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) (K1 + 1)) k), ?_⟩
      show (phiR n).add (pw (phiR n) ((phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n α k)) (pw (phiR n) (tt LibInt.intR n) k)) (K1 + 1))
        ((phiR n).neg ((phiR n).mul (mono LibInt.intR n 0 (coeff LibInt.intR n α k)) (pw (phiR n) (pw (phiR n) (tt LibInt.intR n) (K1 + 1)) k))) = _
      rw [LibEuler.mul_pw_r, ← LibFrobCyc.hom_pw LibInt.intR (phiR n) _ hm, hc, ← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r,
        show mono LibInt.intR n 0 (LibInt.intR.add (coeff LibInt.intR n α k) (LibInt.intR.mul c (Int.ofNat (K1 + 1))))
          = (phiR n).add (mono LibInt.intR n 0 (coeff LibInt.intR n α k)) ((phiR n).mul (mono LibInt.intR n 0 c) (mono LibInt.intR n 0 (Int.ofNat (K1 + 1))))
          from (hm.2.2.1 _ _).trans (congrArg _ (hm.2.2.2 _ _)), hq]
      generalize mono LibInt.intR n 0 (coeff LibInt.intR n α k) = A; generalize mono LibInt.intR n 0 c = C
      generalize mono LibInt.intR n 0 (Int.ofNat (K1 + 1)) = Q; generalize pw (phiR n) (pw (phiR n) (tt LibInt.intR n) (K1 + 1)) k = T
      lib_ring)
  refine ⟨(phiR n).add G W1, ?_⟩
  have split : sum (toSemi (phiR n)) (fun k => pw (phiR n) (f k) (K1 + 1)) (rng (n + 1))
      = (phiR n).add (sum (toSemi (phiR n)) h (rng (n + 1)))
          (sum (toSemi (phiR n)) (fun k => (phiR n).add (pw (phiR n) (f k) (K1 + 1)) ((phiR n).neg (h k))) (rng (n + 1))) :=
    (sum_ext (toSemi (phiR n)) _ _ (fun k => show pw (phiR n) (f k) (K1 + 1) = (phiR n).add (h k) ((phiR n).add (pw (phiR n) (f k) (K1 + 1)) ((phiR n).neg (h k))) by
      generalize pw (phiR n) (f k) (K1 + 1) = u; generalize h k = v; lib_ring) _).trans
      (sum_add (toSemi (phiR n)) h _ (rng (n + 1)))
  have hα : pw (phiR n) α (K1 + 1) = pw (phiR n) (sum (toSemi (phiR n)) f (rng (n + 1))) (K1 + 1) := congrArg (fun X => pw (phiR n) X (K1 + 1)) hd
  rw [hα, hW1, split, hG, hsig, hq]
  generalize sum (toSemi (phiR n)) h (rng (n + 1)) = S; generalize mono LibInt.intR n 0 (Int.ofNat (K1 + 1)) = Q; lib_ring

end LibFrobPhi

#print axioms LibFrobPhi.sum_frob
#print axioms LibFrobPhi.castN_q_zero
#print axioms LibFrobPhi.one_ne_zero
#print axioms LibFrobPhi.int_fermat
#print axioms LibFrobPhi.frob_phi

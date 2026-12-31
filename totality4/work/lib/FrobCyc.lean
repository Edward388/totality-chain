/-
  lib/FrobCyc.lean — T46 shared library (G1605): Frobenius congruence on ℤ[x]/(x^ℓ − 1).

    hom_neg / hom_pw / hom_castZ / hom_comp     basic facts on LibHeckeHom.IsHom
    hom_ext        two ring maps out of R[x]/(G) agreeing on constants and on t are equal (Horner decomposition)
    t_pow_r        t^(N+1) = 1 in cycR N
    sig q          σ_q : cycR → cycR, t ↦ t^q (a ring homomorphism)
    frob_red       K of characteristic q (prime), ζ^(N+1) = 1:  red(σ_q α) = (red α)^q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CycloRed
import lib.FrobCastZ
import lib.QMono

namespace LibFrobCyc
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibQuotEval LibQMono LibCycloRed
  LibHeckeHom

section Hom
variable {R S T : Type} (K : CRing R) (L : CRing S) (M : CRing T)

theorem hom_neg (φ : R → S) (h : IsHom K L φ) (x : R) : φ (K.neg x) = L.neg (φ x) := by
  have e : L.add (φ x) (φ (K.neg x)) = L.zero := by rw [← h.2.2.1, K.add_neg, h.1]
  rw [show φ (K.neg x) = L.add (L.add (φ x) (φ (K.neg x))) (L.neg (φ x)) by
    generalize φ x = a; generalize φ (K.neg x) = b; lib_ring, e]
  generalize φ x = a; lib_ring

theorem hom_pw (φ : R → S) (h : IsHom K L φ) (x : R) : ∀ n, φ (pw K x n) = pw L (φ x) n
  | 0 => h.2.1
  | n + 1 => by
    show φ (K.mul (pw K x n) x) = L.mul (pw L (φ x) n) (φ x)
    rw [h.2.2.2, hom_pw φ h x n]

theorem hom_castZ (φ : R → S) (h : IsHom K L φ) : ∀ a : Int, φ (castZ K a) = castZ L a
  | .ofNat n => hom_castN K L φ h n
  | .negSucc n => by
    show φ (K.neg (castN K (n + 1))) = L.neg (castN L (n + 1))
    rw [hom_neg K L φ h, hom_castN K L φ h]

theorem hom_comp (φ : R → S) (ψ : S → T) (h1 : IsHom K L φ) (h2 : IsHom L M ψ) : IsHom K M (fun x => ψ (φ x)) :=
  ⟨by show ψ (φ K.zero) = M.zero; rw [h1.1, h2.1],
   by show ψ (φ K.one) = M.one; rw [h1.2.1, h2.2.1],
   fun x y => by show ψ (φ (K.add x y)) = M.add (ψ (φ x)) (ψ (φ y)); rw [h1.2.2.1, h2.2.2.1],
   fun x y => by show ψ (φ (K.mul x y)) = M.mul (ψ (φ x)) (ψ (φ y)); rw [h1.2.2.2, h2.2.2.2]⟩

end Hom

section Ext
variable {R S : Type} (K : CRing R) (L : CRing S) (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))

theorem ev_clL_hom (f : Nat → R) (ψ1 ψ2 : TP R N → S) (h1 : IsHom (qR K N g hg) L ψ1) (h2 : IsHom (qR K N g hg) L ψ2)
    (hc : ∀ a, ψ1 (mono K N 0 a) = ψ2 (mono K N 0 a)) (x : TP R N) (hx : ψ1 x = ψ2 x) :
    ∀ i n, ψ1 (LibPoly.ev (qR K N g hg) (clL K N f i n) x) = ψ2 (LibPoly.ev (qR K N g hg) (clL K N f i n) x)
  | _, 0 => h1.1.trans h2.1.symm
  | i, n + 1 => by
    show ψ1 ((qR K N g hg).add (mono K N 0 (f i)) ((qR K N g hg).mul x (LibPoly.ev (qR K N g hg) (clL K N f (i + 1) n) x)))
      = ψ2 ((qR K N g hg).add (mono K N 0 (f i)) ((qR K N g hg).mul x (LibPoly.ev (qR K N g hg) (clL K N f (i + 1) n) x)))
    rw [h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2, hc, hx, ev_clL_hom f ψ1 ψ2 h1 h2 hc x hx (i + 1) n]

/-- **Ring maps out of R[x]/(G) are determined by constants and t.** -/
theorem hom_ext (hN : 1 ≤ N) (ψ1 ψ2 : TP R N → S) (h1 : IsHom (qR K N g hg) L ψ1) (h2 : IsHom (qR K N g hg) L ψ2)
    (hc : ∀ a, ψ1 (mono K N 0 a) = ψ2 (mono K N 0 a)) (ht : ψ1 (tt K N) = ψ2 (tt K N)) (A : TP R N) : ψ1 A = ψ2 A := by
  rw [← decompQ K N g hg hN A]
  exact ev_clL_hom K L N g hg (coeff K N A) ψ1 ψ2 h1 h2 hc (tt K N) ht 0 (N + 1)

end Ext

/-- **t^ℓ = 1** in ℤ[x]/(x^ℓ − 1). -/
theorem t_pow_r (N : Nat) (hN : 1 ≤ N) : pw (cycR N) (tt LibInt.intR N) (N + 1) = (cycR N).one := by
  show (qR LibInt.intR N cycg (cycg_supp N)).mul (pw (qR LibInt.intR N cycg (cycg_supp N)) (tt LibInt.intR N) N) (mono LibInt.intR N 1 1) = (qR LibInt.intR N cycg (cycg_supp N)).one
  rw [tpowQ LibInt.intR N cycg (cycg_supp N) hN N (Nat.le_refl N)]
  have s1 : Supp LibInt.intR (dl LibInt.intR (1 : Int)) (N + 1) := fun i hi =>
    match i, hi with
    | 0, hi => absurd hi (Nat.not_succ_le_zero N)
    | _ + 1, _ => rfl
  refine (mul_char LibInt.intR N cycg (cycg_supp N) _ _ s1
    ⟨dl LibInt.intR (1 : Int), 1, fun i hi => match i, hi with
      | 0, hi => absurd hi (Nat.not_succ_le_zero 0)
      | _ + 1, _ => rfl, fun i => ?_⟩).trans rfl
  show cv LibInt.intR (coeff LibInt.intR N (mono LibInt.intR N N 1)) (coeff LibInt.intR N (mono LibInt.intR N 1 1)) i
    = LibInt.intR.add (dl LibInt.intR 1 i) (LibInt.intR.add (cv LibInt.intR cycg (dl LibInt.intR 1) i) (shN LibInt.intR (N + 1) (dl LibInt.intR 1) i))
  rw [cv_ext LibInt.intR i _ (shN LibInt.intR N (dl LibInt.intR 1)) _ (shN LibInt.intR 1 (dl LibInt.intR 1))
      (coeff_mono LibInt.intR 1 (Nat.le_refl N)) (coeff_mono LibInt.intR 1 hN), cvM, cv_dl_r]
  cases i with
  | zero => rfl
  | succ j =>
    show shN LibInt.intR N (dl LibInt.intR (LibInt.intR.mul 1 1)) j
      = LibInt.intR.add LibInt.intR.zero (LibInt.intR.add (LibInt.intR.mul LibInt.intR.zero 1) (shN LibInt.intR N (dl LibInt.intR 1) j))
    rw [show LibInt.intR.mul (1 : Int) 1 = 1 from rfl]
    generalize shN LibInt.intR N (dl LibInt.intR 1) j = Y
    show Y = LibInt.intR.add LibInt.intR.zero (LibInt.intR.add (LibInt.intR.mul LibInt.intR.zero LibInt.intR.one) Y)
    lib_ring

/-- σ_q : t ↦ t^q -/
def sig (N q : Nat) (A : TP Int N) : TP Int N := red (cycR N) N (pw (cycR N) (tt LibInt.intR N) q) A

theorem sig_hom (N q : Nat) (hN : 1 ≤ N) : IsHom (cycR N) (cycR N) (sig N q) :=
  red_hom (cycR N) N _ (by
    rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, t_pow_r N hN]; exact LibFermat.pw_one (cycR N) q)

theorem red_mono0 {R : Type} (K : CRing R) (N : Nat) (ζ : R) (a : Int) : red K N ζ (mono LibInt.intR N 0 a) = castZ K a := by
  show evS K (castZ K) ζ (coeff LibInt.intR N (mono LibInt.intR N 0 a)) (N + 1) = castZ K a
  rw [evS_ext K (castZ K) ζ _ _ (coeff_mono LibInt.intR a (Nat.zero_le N))]
  exact evS_dl LibInt.intR K (castZ K) (castZ_hom K) ζ a N

theorem frob_hom {R : Type} (K : CRing R) (p1 : Nat) (hp : LibZp.Prime1 p1) (hc : castN K (p1 + 1) = K.zero) :
    IsHom K K (fun x => pw K x (p1 + 1)) :=
  ⟨LibFrobCastZ.pw_zero_succ K p1, LibFermat.pw_one K _, fun x y => LibFrob.frob_add K p1 hp hc x y,
   fun x y => LibEuler.mul_pw_r K x y (p1 + 1)⟩

/-- **Frobenius congruence.** In characteristic q, red(σ_q α) = (red α)^q. -/
theorem frob_red {R : Type} (K : CRing R) (p1 : Nat) (hp : LibZp.Prime1 p1) (hc : castN K (p1 + 1) = K.zero)
    (N : Nat) (hN : 1 ≤ N) (ζ : R) (hζ : pw K ζ (N + 1) = K.one) (α : TP Int N) :
    red K N ζ (sig N (p1 + 1) α) = pw K (red K N ζ α) (p1 + 1) :=
  hom_ext LibInt.intR K N cycg (cycg_supp N) hN (fun A => red K N ζ (sig N (p1 + 1) A)) (fun A => pw K (red K N ζ A) (p1 + 1))
    (hom_comp (cycR N) (cycR N) K _ _ (sig_hom N (p1 + 1) hN) (red_hom K N ζ hζ))
    (hom_comp (cycR N) K K _ _ (red_hom K N ζ hζ) (frob_hom K p1 hp hc))
    (fun a => by
      show red K N ζ (sig N (p1 + 1) (mono LibInt.intR N 0 a)) = pw K (red K N ζ (mono LibInt.intR N 0 a)) (p1 + 1)
      rw [show sig N (p1 + 1) (mono LibInt.intR N 0 a) = castZ (cycR N) a from red_mono0 (cycR N) N _ a,
        hom_castZ (cycR N) K _ (red_hom K N ζ hζ), red_mono0, LibFrobCastZ.castZ_frob K p1 hp hc])
    (by
      show red K N ζ (sig N (p1 + 1) (tt LibInt.intR N)) = pw K (red K N ζ (tt LibInt.intR N)) (p1 + 1)
      rw [show sig N (p1 + 1) (tt LibInt.intR N) = pw (cycR N) (tt LibInt.intR N) (p1 + 1) from red_t (cycR N) N hN _,
        hom_pw (cycR N) K _ (red_hom K N ζ hζ)])
    α

end LibFrobCyc

#print axioms LibFrobCyc.hom_ext
#print axioms LibFrobCyc.t_pow_r
#print axioms LibFrobCyc.sig_hom
#print axioms LibFrobCyc.frob_red

#print axioms LibFrobCyc.hom_neg
#print axioms LibFrobCyc.hom_pw
#print axioms LibFrobCyc.hom_castZ
#print axioms LibFrobCyc.hom_comp
#print axioms LibFrobCyc.ev_clL_hom
#print axioms LibFrobCyc.red_mono0
#print axioms LibFrobCyc.frob_hom

/-
  lib/PhiProj.lean — T46 shared library (G1610): t is a root of G in R[x]/(G), and the projection
  ℤ[x]/(x^ℓ − 1) → ℤ[ζ_ℓ] = ℤ[x]/(Φ_ℓ), t ↦ t, compatible with reductions.

    trunc f k       coefficients f 0, …, f (k−1)
    evS_mono        Σ_{i<k} f(i)·t^i = build (trunc f k)   (k ≤ N + 1)
    root_t          in qR: G(t) = Σ g(i) t^i + t^(N+1) = 0
    t_pow_phi       t^ℓ = 1 in ℤ[ζ_ℓ]
    proj, proj_hom  the ring map ℤ[x]/(x^ℓ − 1) → ℤ[ζ_ℓ]
    red_proj        redP ∘ proj = red
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PhiRed
import lib.FrobCyc

namespace LibPhiProj
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibQMono LibQuotEval LibCycloRed
  LibPhiRed LibFrobCyc LibHeckeHom

section Root
variable {R : Type} (K : CRing R) (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))

def trunc (f : Nat → R) : Nat → Nat → R
  | 0 => fun _ => K.zero
  | k + 1 => fun i => K.add (trunc f k i) (shN K k (dl K (f k)) i)

theorem trunc_lt (f : Nat → R) : ∀ k i, i < k → trunc K f k i = f i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, h => by
    show K.add (trunc K f k i) (shN K k (dl K (f k)) i) = f i
    cases Nat.lt_or_ge i k with
    | inl hl => rw [trunc_lt f k i hl, shN_lo K k _ i hl]; generalize f i = a; lib_ring
    | inr hge =>
      have he : i = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      rw [he, trunc_ge f k k (Nat.le_refl k)]
      have t := shN_hi K k (dl K (f k)) 0
      rw [Nat.zero_add] at t
      rw [t]; show K.add K.zero (f k) = f k; generalize f k = a; lib_ring
where
  trunc_ge (f : Nat → R) : ∀ k i, k ≤ i → trunc K f k i = K.zero
    | 0, _, _ => rfl
    | k + 1, i, h => by
      show K.add (trunc K f k i) (shN K k (dl K (f k)) i) = K.zero
      rw [trunc_ge f k i (Nat.le_of_succ_le h)]
      obtain ⟨d, hd⟩ := le_split k i (Nat.le_of_succ_le h)
      rw [hd, shN_hi]
      cases d with
      | zero => rw [Nat.zero_add] at hd; rw [hd] at h; exact absurd h (Nat.not_succ_le_self k)
      | succ d => show K.add K.zero K.zero = K.zero; lib_ring

/-- constants embedded -/
def c0 (a : R) : TP R N := mono K N 0 a

theorem evS_mono (hN : 1 ≤ N) (f : Nat → R) : ∀ k, k ≤ N + 1 →
    evS (qR K N g hg) (c0 K N) (tt K N) f k = build N (trunc K f k)
  | 0, _ => rfl
  | k + 1, hk => by
    have hkN : k ≤ N := Nat.le_of_succ_le_succ hk
    show (qR K N g hg).add (evS (qR K N g hg) (c0 K N) (tt K N) f k) ((qR K N g hg).mul (mono K N 0 (f k)) (pw (qR K N g hg) (tt K N) k))
      = build N (trunc K f (k + 1))
    rw [evS_mono hN f k (Nat.le_of_succ_le hk), tpowQ K N g hg hN k hkN,
      mono_mulQ K N g hg (j := 0) (k := k) _ _ (by rw [Nat.zero_add]; exact hkN)]
    refine build_ext N _ _ (fun i hi => ?_)
    show K.add (coeff K N (build N (trunc K f k)) i) (coeff K N (mono K N (0 + k) (K.mul (f k) K.one)) i) = _
    rw [coeff_build K N _ i hi, Nat.zero_add, coeff_mono K _ hkN i,
      show K.mul (f k) K.one = f k by generalize f k = a; lib_ring]
    rfl

/-- **t is a root of G.** -/
theorem root_t (hN : 1 ≤ N) :
    (qR K N g hg).add (evS (qR K N g hg) (c0 K N) (tt K N) g (N + 1)) (pw (qR K N g hg) (tt K N) (N + 1)) = (qR K N g hg).zero := by
  rw [evS_mono K N g hg hN g (N + 1) (Nat.le_refl _)]
  have hs : Supp K (fun i => K.neg (g i)) (N + 1) := fun i hi => by show K.neg (g i) = K.zero; rw [hg i hi]; lib_ring
  have hpow : pw (qR K N g hg) (tt K N) (N + 1) = build N (fun i => K.neg (g i)) := by
    show (qR K N g hg).mul (pw (qR K N g hg) (tt K N) N) (mono K N 1 K.one) = _
    rw [tpowQ K N g hg hN N (Nat.le_refl N)]
    refine mul_char K N g hg _ _ hs ⟨dl K K.one, 1, fun i hi => match i, hi with
      | 0, hi => absurd hi (Nat.not_succ_le_zero 0)
      | _ + 1, _ => rfl, fun i => ?_⟩
    show cv K (coeff K N (mono K N N K.one)) (coeff K N (mono K N 1 K.one)) i
      = K.add (K.neg (g i)) (K.add (cv K g (dl K K.one) i) (shN K (N + 1) (dl K K.one) i))
    rw [cv_ext K i _ (shN K N (dl K K.one)) _ (shN K 1 (dl K K.one)) (coeff_mono K K.one (Nat.le_refl N)) (coeff_mono K K.one hN),
      cvM, cv_dl_r, show K.mul K.one K.one = K.one by lib_ring]
    generalize shN K (N + 1) (dl K K.one) i = X; generalize g i = a; lib_ring
  rw [hpow]
  refine build_ext N _ _ (fun i hi => ?_)
  show K.add (coeff K N (build N (trunc K g (N + 1))) i) (coeff K N (build N (fun i => K.neg (g i))) i) = K.zero
  rw [coeff_build K N _ i hi, coeff_build K N _ i hi, trunc_lt K g (N + 1) i (Nat.lt_succ_of_le hi)]
  generalize g i = a; lib_ring

end Root

theorem evS_congr {R S : Type} (L : CRing S) (φ1 φ2 : R → S) (z : S) (f1 f2 : Nat → R) :
    ∀ k, (∀ i, i < k → φ1 (f1 i) = φ2 (f2 i)) → evS L φ1 z f1 k = evS L φ2 z f2 k
  | 0, _ => rfl
  | k + 1, h => by
    show L.add (evS L φ1 z f1 k) (L.mul (φ1 (f1 k)) (pw L z k)) = L.add (evS L φ2 z f2 k) (L.mul (φ2 (f2 k)) (pw L z k))
    rw [evS_congr L φ1 φ2 z f1 f2 k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- **t^ℓ = 1 in ℤ[ζ_ℓ]** (ℓ = n + 2, n ≥ 1). -/
theorem t_pow_phi (n : Nat) (hn : 1 ≤ n) : pw (phiR n) (tt LibInt.intR n) (n + 2) = (phiR n).one := by
  let E := phiR n
  let t := tt LibInt.intR n
  have hr := root_t LibInt.intR n (phig n) (phig_supp n) hn
  have e1 : evS E (c0 LibInt.intR n) t (phig n) (n + 1) = evS E (castZ E) t (fun _ => (1 : Int)) (n + 1) :=
    evS_congr E _ _ t _ _ (n + 1) (fun i hi => by
      rw [phig_one n i (Nat.le_of_lt_succ hi)]
      show mono LibInt.intR n 0 1 = E.add E.one E.zero
      rw [show E.add E.one E.zero = E.one by lib_ring]; rfl)
  have g := geo E t (n + 2)
  have e2 : evS E (castZ E) t (fun _ => (1 : Int)) (n + 2)
      = E.add (evS E (castZ E) t (fun _ => (1 : Int)) (n + 1)) (pw E t (n + 1)) := by
    show E.add _ (E.mul (E.add E.one E.zero) (pw E t (n + 1))) = _
    generalize evS E (castZ E) t (fun _ => (1 : Int)) (n + 1) = s; generalize pw E t (n + 1) = w; lib_ring
  rw [e2, ← e1] at g
  have hr' : E.add (evS E (c0 LibInt.intR n) t (phig n) (n + 1)) (pw E t (n + 1)) = E.zero := hr
  rw [hr'] at g
  rw [show pw E t (n + 2) = E.add (sub E (pw E t (n + 2)) E.one) E.one by lib_ring, ← g]
  generalize t = a; lib_ring

/-- the projection ℤ[x]/(x^ℓ − 1) → ℤ[ζ_ℓ] -/
def proj (n : Nat) (A : TP Int (n + 1)) : TP Int n := red (phiR n) (n + 1) (tt LibInt.intR n) A

theorem proj_hom (n : Nat) (hn : 1 ≤ n) : IsHom (cycR (n + 1)) (phiR n) (proj n) :=
  red_hom (phiR n) (n + 1) _ (t_pow_phi n hn)

/-- **Reductions factor through ℤ[ζ_ℓ].** -/
theorem red_proj {R : Type} (K : CRing R) (hK : NoZD K) (n : Nat) (hn : 1 ≤ n) (ζ : R) (hζ : pw K ζ (n + 2) = K.one)
    (h1 : ζ ≠ K.one) (A : TP Int (n + 1)) : redP K n ζ (proj n A) = red K (n + 1) ζ A :=
  hom_ext LibInt.intR K (n + 1) cycg (cycg_supp (n + 1)) (Nat.succ_le_succ (Nat.zero_le n))
    (fun A => redP K n ζ (proj n A)) (red K (n + 1) ζ)
    (hom_comp (cycR (n + 1)) (phiR n) K _ _ (proj_hom n hn) (redP_hom K hK n ζ hζ h1)) (red_hom K (n + 1) ζ hζ)
    (fun c => by
      show redP K n ζ (proj n (mono LibInt.intR (n + 1) 0 c)) = red K (n + 1) ζ (mono LibInt.intR (n + 1) 0 c)
      rw [show proj n (mono LibInt.intR (n + 1) 0 c) = castZ (phiR n) c from red_mono0 (phiR n) (n + 1) _ c,
        hom_castZ (phiR n) K _ (redP_hom K hK n ζ hζ h1), red_mono0])
    (by
      show redP K n ζ (proj n (tt LibInt.intR (n + 1))) = red K (n + 1) ζ (tt LibInt.intR (n + 1))
      rw [show proj n (tt LibInt.intR (n + 1)) = tt LibInt.intR n from red_t (phiR n) (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) _,
        red_t K (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) ζ]
      exact red_t K n hn ζ)
    A

end LibPhiProj

#print axioms LibPhiProj.evS_mono
#print axioms LibPhiProj.root_t
#print axioms LibPhiProj.t_pow_phi
#print axioms LibPhiProj.proj_hom
#print axioms LibPhiProj.red_proj

#print axioms LibPhiProj.trunc_lt
#print axioms LibPhiProj.evS_congr

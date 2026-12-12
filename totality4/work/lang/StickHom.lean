/-
  lang/StickHom — T53, cycle 828 (step 5): **reduction of a Jacobi sum through a ring map** ι : R → F
  (R ∋ ζ, e.g. ℤ[ζ_ℓ]; F = 𝔽_p; ι(ζ) = w^t is the prime P_t):
    map_sumK     ι(Σ f) = Σ ι∘f
    map_pw       ι(aⁿ) = ι(a)ⁿ
    pw_swap      (w^t)^j = (w^j)^t
    red_root     ι(ζ) = w^t ⇒ ι(ζ^j) = (w^j)^t          (the character value ζ^(ind) goes to (x^n)^t = x^(tn))
    red_jac      ι∘φ = (·)^m on F ⇒ ι(Σ_x φ(x)φ(1 − x)) = Σ_x x^m (1 − x)^m      (then Stick1/StickL decide P_t | J)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.StickL
import lib.RingTac

namespace StickHom

open YMChain Frobenius

variable {R F : Type} (T : DetChain.CRing R) (K : DetChain.CRing F) (ι : R → F)

theorem map_sumK {A : Type} (hadd : ∀ a b, ι (T.add a b) = K.add (ι a) (ι b)) (hzero : ι T.zero = K.zero) (f : A → R) :
    ∀ l : List A, ι (sumK T f l) = sumK K (fun a => ι (f a)) l
  | [] => hzero
  | a :: l => by
    show ι (T.add (f a) (sumK T f l)) = K.add (ι (f a)) (sumK K (fun a => ι (f a)) l)
    rw [hadd, map_sumK hadd hzero f l]

theorem map_pw (hmul : ∀ a b, ι (T.mul a b) = K.mul (ι a) (ι b)) (hone : ι T.one = K.one) (a : R) :
    ∀ n : Nat, ι (pw T a n) = pw K (ι a) n
  | 0 => hone
  | n + 1 => by
    show ι (T.mul (pw T a n) a) = K.mul (pw K (ι a) n) (ι a)
    rw [hmul, map_pw hmul hone a n]

theorem pw_swap (w : F) (t : Nat) : ∀ j : Nat, pw K (pw K w t) j = pw K (pw K w j) t
  | 0 => by
    show K.one = pw K K.one t
    exact (StickConv.pw_one1 K t).symm
  | j + 1 => by
    show K.mul (pw K (pw K w t) j) (pw K w t) = pw K (K.mul (pw K w j) w) t
    rw [pw_mul K, pw_swap w t j]

/-- **the root goes to the t-th power**: ι(ζ) = w^t ⇒ ι(ζ^j) = (w^j)^t. -/
theorem red_root (hmul : ∀ a b, ι (T.mul a b) = K.mul (ι a) (ι b)) (hone : ι T.one = K.one) (ζ : R) (w : F) (t : Nat)
    (hζ : ι ζ = pw K w t) (j : Nat) : ι (pw T ζ j) = pw K (pw K w j) t := by
  rw [map_pw T K ι hmul hone ζ j, hζ, pw_swap K w t j]

/-- **the Jacobi sum reduces to the 𝔽_p sum**: if ι(φ(x)) = x^m for every x, then
    ι(Σ_x φ(x) φ(1 − x)) = Σ_x x^m (1 − x)^m. -/
theorem red_jac (hadd : ∀ a b, ι (T.add a b) = K.add (ι a) (ι b)) (hmul : ∀ a b, ι (T.mul a b) = K.mul (ι a) (ι b))
    (hzero : ι T.zero = K.zero) (φ : F → R) (m : Nat) (hφ : ∀ x, ι (φ x) = pw K x m) (L : List F) :
    ι (sumK T (fun x => T.mul (φ x) (φ (K.add (K.neg x) K.one))) L) =
      sumK K (fun x => K.mul (pw K x m) (pw K (K.add (K.neg x) K.one) m)) L := by
  rw [map_sumK T K ι hadd hzero]
  exact sumK_ext K _ _ (fun x => by rw [hmul, hφ, hφ]) L

theorem pw_pw' (a : F) (e : Nat) : ∀ n : Nat, pw K (pw K a e) n = pw K a (e * n)
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K (pw K a e) n) (pw K a e) = pw K a (e * n + e)
    rw [pw_pw' a e n, HasseCM.pw_add' K a (e * n) e]

/-- **the character reduces to a power**: φ(x) = ζ^(j(x)) with x^n = w^(j(x)) (x ≠ 0), φ(0) = 0, ι(ζ) = w^t
    ⇒ ι(φ(x)) = x^(nt) for every x. -/
theorem char_red [DecidableEq F] (hmul : ∀ a b, ι (T.mul a b) = K.mul (ι a) (ι b)) (hone : ι T.one = K.one)
    (hzero : ι T.zero = K.zero) (ζ : R) (w : F) (t n : Nat) (hζ : ι ζ = pw K w t)
    (φ : F → R) (j : F → Nat) (hφ : ∀ x, x ≠ K.zero → φ x = pw T ζ (j x))
    (hj : ∀ x, x ≠ K.zero → pw K x n = pw K w (j x)) (h0 : φ K.zero = T.zero) (k : Nat) (hnt : n * t = k + 1) :
    ∀ x, ι (φ x) = pw K x (n * t) := fun x => by
  by_cases hx : x = K.zero
  · rw [hx, h0, hzero, hnt, HasseCM.pw_zero_succ]
  · rw [hφ x hx, red_root T K ι hmul hone ζ w t hζ (j x), ← hj x hx, pw_pw' K x n t]

/-- **Stickelberger (divisibility side)**: p − 1 = ℓn, 2t + 1 ≤ ℓ, ι : R → 𝔽_p a ring map with ι∘φ = (·)^(nt)
    (e.g. char_red) ⇒ ι(Σ_x φ(x)φ(1 − x)) = 0, i.e. P_t | J(φ, φ). -/
theorem jac_div {R : Type} (T : DetChain.CRing R) (J : Nat) (ι : R → ZMod.Zp (J + 1))
    (hadd : ∀ a b, ι (T.add a b) = (ZMod.ring (J + 1)).add (ι a) (ι b)) (hmul : ∀ a b, ι (T.mul a b) = (ZMod.ring (J + 1)).mul (ι a) (ι b))
    (hzero : ι T.zero = (ZMod.ring (J + 1)).zero)
    (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (l n t : Nat) (hp : J + 1 = l * n)
    (ht : 2 * t + 1 ≤ l) (h1 : 1 ≤ t) (hn : 1 ≤ n)
    (φ : ZMod.Zp (J + 1) → R) (hφ : ∀ x, ι (φ x) = pw (ZMod.ring (J + 1)) x (t * n)) :
    ι (sumK T (fun x => T.mul (φ x) (φ ((ZMod.ring (J + 1)).add ((ZMod.ring (J + 1)).neg x) (ZMod.ring (J + 1)).one)))
      (CMInert.allZ (J + 1) (J + 1 + 1))) = (ZMod.ring (J + 1)).zero := by
  rw [red_jac T (ZMod.ring (J + 1)) ι hadd hmul hzero φ (t * n) hφ]
  exact StickL.stick_lt J hpr l n t hp ht h1 hn

/-- **Stickelberger (non-divisibility side)**: ℓ = 2s + r, t = s + r (2t > ℓ) ⇒ ι(Σ_x φ(x)φ(1 − x)) ≠ 0, i.e. P_t ∤ J(φ, φ). -/
theorem jac_ndiv {R : Type} (T : DetChain.CRing R) (J : Nat) (ι : R → ZMod.Zp (J + 1))
    (hadd : ∀ a b, ι (T.add a b) = (ZMod.ring (J + 1)).add (ι a) (ι b)) (hmul : ∀ a b, ι (T.mul a b) = (ZMod.ring (J + 1)).mul (ι a) (ι b))
    (hzero : ι T.zero = (ZMod.ring (J + 1)).zero)
    (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (s r n : Nat) (hp : J + 1 = (2 * s + r) * n)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hn : 1 ≤ n)
    (φ : ZMod.Zp (J + 1) → R) (hφ : ∀ x, ι (φ x) = pw (ZMod.ring (J + 1)) x ((s + r) * n))
    (h0 : ι (sumK T (fun x => T.mul (φ x) (φ ((ZMod.ring (J + 1)).add ((ZMod.ring (J + 1)).neg x) (ZMod.ring (J + 1)).one)))
      (CMInert.allZ (J + 1) (J + 1 + 1))) = (ZMod.ring (J + 1)).zero) : False := by
  rw [red_jac T (ZMod.ring (J + 1)) ι hadd hmul hzero φ ((s + r) * n) hφ] at h0
  exact StickL.stick_gt J hpr s r n hp hs hr hn h0

end StickHom

#print axioms StickHom.map_sumK
#print axioms StickHom.map_pw
#print axioms StickHom.pw_swap
#print axioms StickHom.red_root
#print axioms StickHom.red_jac
#print axioms StickHom.pw_pw'
#print axioms StickHom.char_red
#print axioms StickHom.jac_div
#print axioms StickHom.jac_ndiv

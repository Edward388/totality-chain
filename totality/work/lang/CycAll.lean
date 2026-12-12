/-
  lang/CycAll — Gal(ℚ(ζ_p)/ℚ) = {σ_a : 1 ≤ a < p} as a GalExt (tool F6 of NFDom; P1b').
  In the domain R = ℤ[y]/(Φ_p) (NFQuot) with w = y: w^p = 1, w^k ≠ 1 for 1 ≤ k < p (k b = 1 + p t and Φ_p(1) = p).
  For an automorphism σ: s/d with Φ_p(s/d) = 0, X = s, D = d satisfy (X − D) Σ X^k D^(p−1−k) = X^p − D^p = 0, so
  X = D w^a (CycRoots.roots_all); a = 0 is impossible (D^(p−1) Φ_p(1) ≠ 0), so σ = σ_a. The σ_a are distinct
  since the powers w^a are.
    phi, hm, RR, E, cl             Φ_p, the ring ℤ[y]/(Φ_p), the class map
    cst_ne, one_ne, mkF            constants c ≠ 0 are nonzero; 1 ≠ 0; Φ_p ↦ 0
    madd, mmul, mneg, mpw, mgs, mhgs   the class map is a ring map
    gs_one, cst1pow, hcomp_gen     Σ_(k<n) 1 = n; (1·d^n) = d^n; Φ_n(s/d) d^(n−1) = Σ s^k d^(n−1−k)
    hw, ho, nozdC                  w^p = 1; w^k ≠ 1 for 1 ≤ k < p; no zero divisors
    rootR, all_aut                 every σ is some σ_a
    gl, G, len_G, get_G, mem_G     the list σ_1, …, σ_(p−1)
    embQC, fix_all, card_G, nodup_G, galCyc   the GalExt ℚ(ζ_p)/ℚ
  Lean 4 core plus lang/NFQuot, lang/CycRoots, lang/CycSig; proofs by hand (lib_ring), no axioms.
-/
import lang.NFQuot
import lang.CycRoots
import lang.CycSig

namespace CycAll

open NumField ZPDeg ZPDeg2 ZPRed GalFin ZPRing PDiv CycAut QuotRing NFQuot

section gen
variable {R : Type} (K : DetChain.CRing R)

theorem pwD_ne (hK : DetChain.NoZD K) (h10 : K.one ≠ K.zero) (D : R) (hD : D ≠ K.zero) :
    ∀ n, Frobenius.pw K D n ≠ K.zero
  | 0 => h10
  | n + 1 => fun h => match hK _ _ h with
    | Or.inl h1 => pwD_ne hK h10 D hD n h1
    | Or.inr h2 => hD h2

theorem hgs_mul (D u : R) : ∀ n,
    CycRoots.hgs K (K.mul D u) D (n + 1) = K.mul (Frobenius.pw K D n) (gs K u (n + 1))
  | 0 => show K.add K.one (K.mul (K.mul D u) K.zero) = K.mul K.one (K.add K.zero K.one) by lib_ring
  | n + 1 => by
    show K.add (Frobenius.pw K D (n + 1)) (K.mul (K.mul D u) (CycRoots.hgs K (K.mul D u) D (n + 1)))
      = K.mul (Frobenius.pw K D (n + 1)) (gs K u (n + 1 + 1))
    rw [hgs_mul D u n, gs_front K u (n + 1)]
    show K.add (K.mul (Frobenius.pw K D n) D) (K.mul (K.mul D u) (K.mul (Frobenius.pw K D n) (gs K u (n + 1))))
      = K.mul (K.mul (Frobenius.pw K D n) D) (K.add K.one (K.mul u (gs K u (n + 1))))
    lib_ring

end gen

/-- Φ_p, p = j + 2. -/
abbrev phi (j : Nat) : ZP := CycloIrr.rep (j + 1 + 1)

theorem hm (j : Nat) : Monic (phi j) := CycloIrr.phi_monic (j + 1)

/-- the carrier of ℤ[y]/(Φ_p). -/
abbrev E (j : Nat) : Type := Qt polyR (qd (phi j) (hm j))

/-- ℤ[y]/(Φ_p). -/
abbrev RR (j : Nat) : DetChain.CRing (E j) := NFQuot.R (phi j) (hm j)

/-- the class of x. -/
abbrev cl (j : Nat) (x : T) : E j := mk polyR (qd (phi j) (hm j)) x

theorem deg (j : Nat) : degZ (phi j) = j + 1 := CycloIrr.phi_deg (j + 1)

theorem small_val (j : Nat) (x : T) (hx : ∀ i, cf x.1 (i + (j + 1)) = 0) : (cl j x).1 = x :=
  pr_small (phi j) (hm j) x (fun i => by rw [deg]; exact hx i)

theorem cst_small (j : Nat) (c : Int) (i : Nat) : cf (cst c).1 (i + (j + 1)) = 0 :=
  (cf_nz [c] (i + (j + 1))).trans (cf_nil (i + j))

theorem zero_val (j : Nat) : (RR j).zero.1 = polyR.zero := small_val j polyR.zero (fun _ => cf0 _)

theorem cst_ne (j : Nat) (c : Int) (hc : c ≠ 0) : cl j (cst c) ≠ (RR j).zero := fun h =>
  have e : cst c = polyR.zero :=
    (small_val j _ (cst_small j c)).symm.trans ((congrArg Subtype.val h).trans (zero_val j))
  hc ((cf_nz [c] 0).symm.trans ((congrArg (fun t : T => cf t.1 0) e).trans (cf0 0)))

theorem one_ne (j : Nat) : (RR j).one ≠ (RR j).zero := cst_ne j 1 (fun h => zero_ne_one' h.symm)

theorem mkF (j : Nat) : cl j (nz (phi j)) = (RR j).zero :=
  mk_eq polyR (qd (phi j) (hm j)) _ _ polyR.one
    (show nz (phi j) = polyR.add polyR.zero (polyR.mul polyR.one (nz (phi j))) by lib_ring)

theorem madd (j : Nat) (x y : T) : cl j (polyR.add x y) = (RR j).add (cl j x) (cl j y) := mk_add polyR _ x y

theorem mmul (j : Nat) (x y : T) : cl j (polyR.mul x y) = (RR j).mul (cl j x) (cl j y) := mk_mul polyR _ x y

theorem mpw (j : Nat) (x : T) (n : Nat) : cl j (Frobenius.pw polyR x n) = Frobenius.pw (RR j) (cl j x) n :=
  mk_pw polyR _ x n

theorem mneg (j : Nat) (x : T) : cl j (polyR.neg x) = (RR j).neg (cl j x) :=
  have h : (RR j).add (cl j x) (cl j (polyR.neg x)) = (RR j).zero :=
    (madd j x _).symm.trans (mk_eq polyR _ _ _ polyR.zero
      (show polyR.add x (polyR.neg x) = polyR.add polyR.zero (polyR.mul polyR.zero (nz (phi j))) by lib_ring))
  calc cl j (polyR.neg x) = (RR j).add ((RR j).add (cl j x) (cl j (polyR.neg x))) ((RR j).neg (cl j x)) := by lib_ring
    _ = (RR j).add (RR j).zero ((RR j).neg (cl j x)) := by rw [h]
    _ = (RR j).neg (cl j x) := by lib_ring

theorem mgs (j : Nat) (x : T) : ∀ n, cl j (gs polyR x n) = gs (RR j) (cl j x) n
  | 0 => rfl
  | n + 1 => by
    show cl j (polyR.add (gs polyR x n) (Frobenius.pw polyR x n))
      = (RR j).add (gs (RR j) (cl j x) n) (Frobenius.pw (RR j) (cl j x) n)
    rw [madd, mgs j x n, mpw]

theorem mhgs (j : Nat) (x y : T) : ∀ n, cl j (CycRoots.hgs polyR x y n) = CycRoots.hgs (RR j) (cl j x) (cl j y) n
  | 0 => rfl
  | n + 1 => by
    show cl j (polyR.add (Frobenius.pw polyR y n) (polyR.mul x (CycRoots.hgs polyR x y n)))
      = (RR j).add (Frobenius.pw (RR j) (cl j y) n) ((RR j).mul (cl j x) (CycRoots.hgs (RR j) (cl j x) (cl j y) n))
    rw [madd, mmul, mpw, mhgs j x y n]

/-- 1 + 1 + … + 1 = n. -/
theorem gs_one : ∀ n, gs polyR polyR.one n = cst (Int.ofNat n)
  | 0 => eqT _ _ fun i => (cf0 i).trans (by
      show (0 : Int) = cf (nz [Int.ofNat 0]).1 i
      rw [cf_nz]
      cases i <;> rfl)
  | n + 1 => by
    show polyR.add (gs polyR polyR.one n) (Frobenius.pw polyR polyR.one n) = cst (Int.ofNat (n + 1))
    rw [gs_one n, CycRoots.pw_one]
    exact eqT _ _ fun i => (cfA (cst (Int.ofNat n)) (cst 1) i).trans (by
      show cf (nz [Int.ofNat n]).1 i + cf (nz [1]).1 i = cf (nz [Int.ofNat (n + 1)]).1 i
      rw [cf_nz, cf_nz, cf_nz]
      cases i <;> rfl)

/-- (1 · d^n) = d^n for a natural d (core's Int power unfolds on Int.ofNat). -/
theorem cst1pow (dn : Nat) : ∀ n, cst (1 * Int.ofNat dn ^ n) = Frobenius.pw polyR (cst (Int.ofNat dn)) n
  | 0 => eqT _ _ fun i => by
      show cf (nz [1 * Int.ofNat (dn ^ 0)]).1 i = cf (nz [1]).1 i
      rw [cf_nz, cf_nz]
      cases i <;> rfl
  | n + 1 =>
    have e : 1 * Int.ofNat dn ^ (n + 1) = 1 * Int.ofNat dn ^ n * Int.ofNat dn :=
      (show 1 * (Int.ofNat dn ^ n * Int.ofNat dn) = 1 * Int.ofNat dn ^ n * Int.ofNat dn by lib_int)
    calc cst (1 * Int.ofNat dn ^ (n + 1)) = cst (1 * Int.ofNat dn ^ n * Int.ofNat dn) := congrArg cst e
      _ = polyR.mul (cst (1 * Int.ofNat dn ^ n)) (cst (Int.ofNat dn)) := cst_mul _ _
      _ = Frobenius.pw polyR (cst (Int.ofNat dn)) (n + 1) := by (rw [cst1pow dn n]) <;> rfl

/-- the numerator of Φ_n(s/d): Σ_(k<n) s^k d^(n−1−k), times s^i. -/
theorem hcomp_gen (s : ZP) (dn : Nat) : ∀ n i, nz (hcompAux s (Int.ofNat dn) (CycloIrr.rep n) i)
    = polyR.mul (Frobenius.pw polyR (nz s) i) (CycRoots.hgs polyR (nz s) (cst (Int.ofNat dn)) n)
  | 0, i => by
    show polyR.zero = polyR.mul (Frobenius.pw polyR (nz s) i) polyR.zero
    lib_ring
  | n + 1, i => by
    show nz (addZ (scZ (1 * Int.ofNat dn ^ (CycloIrr.rep n).length) (powZ s i))
        (hcompAux s (Int.ofNat dn) (CycloIrr.rep n) (i + 1)))
      = polyR.mul (Frobenius.pw polyR (nz s) i) (CycRoots.hgs polyR (nz s) (cst (Int.ofNat dn)) (n + 1))
    rw [nz_add, nz_sc, nz_pow, hcomp_gen s dn n (i + 1), CycloIrr.len_rep, cst1pow]
    show polyR.add (polyR.mul (Frobenius.pw polyR (cst (Int.ofNat dn)) n) (Frobenius.pw polyR (nz s) i))
        (polyR.mul (polyR.mul (Frobenius.pw polyR (nz s) i) (nz s)) (CycRoots.hgs polyR (nz s) (cst (Int.ofNat dn)) n))
      = polyR.mul (Frobenius.pw polyR (nz s) i)
          (polyR.add (Frobenius.pw polyR (cst (Int.ofNat dn)) n)
            (polyR.mul (nz s) (CycRoots.hgs polyR (nz s) (cst (Int.ofNat dn)) n)))
    lib_ring

theorem gsF (j : Nat) : gs (RR j) (cl j Y) (j + 1 + 1) = (RR j).zero :=
  (mgs j Y (j + 1 + 1)).symm.trans (by rw [← nz_rep]; exact mkF j)

/-- w^p = 1. -/
theorem hw (j : Nat) : Frobenius.pw (RR j) (cl j Y) (j + 1 + 1) = (RR j).one :=
  CycRoots.eq_of_sub (RR j) _ _ ((geo (RR j) (cl j Y) (j + 1 + 1)).symm.trans (by rw [gsF j]; lib_ring))

/-- Φ_p(1) = p ≠ 0. -/
theorem one_gs (j : Nat) : gs (RR j) (RR j).one (j + 1 + 1) ≠ (RR j).zero := fun h =>
  cst_ne j (Int.ofNat (j + 1 + 1)) (fun e => Nat.noConfusion (Int.ofNat.inj e))
    (by rw [← gs_one (j + 1 + 1), mgs]; exact h)

/-- w^k ≠ 1 for 1 ≤ k < p. -/
theorem ho (j : Nat) (hp : PrimeN (j + 1 + 1)) :
    ∀ k, 1 ≤ k → k ≤ j + 1 → Frobenius.pw (RR j) (cl j Y) k ≠ (RR j).one := fun k hk1 hk h =>
  match CycSig.inv_mod j hp k hk1 (Nat.lt_succ_of_le hk) with
  | ⟨b, t, hab⟩ =>
    have e1 : Frobenius.pw (RR j) (cl j Y) (k * b) = (RR j).one := by
      rw [← CycRoots.pw_pw, h, CycRoots.pw_one]
    have e2 : Frobenius.pw (RR j) (cl j Y) (k * b) = cl j Y := by
      rw [hab, CycRoots.pw_add, ← CycRoots.pw_pw, hw j, CycRoots.pw_one]
      show (RR j).mul ((RR j).mul (RR j).one (cl j Y)) (RR j).one = cl j Y
      lib_ring
    have hw1 : cl j Y = (RR j).one := e2.symm.trans e1
    one_gs j (by
      have g := gsF j
      rw [hw1] at g
      exact g)

theorem nozdC (j : Nat) (hp : PrimeN (j + 1 + 1)) : DetChain.NoZD (RR j) :=
  nozd (phi j) (hm j) (CycloIrr.phi_irr j hp) j (CycloIrr.van_rep (j + 1)) (CycloIrr.top_rep (j + 1))

theorem d_ne (j : Nat) : ∀ d : Nat, 1 ≤ d → cl j (cst (Int.ofNat d)) ≠ (RR j).zero
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => cst_ne j _ (fun e => Nat.noConfusion (Int.ofNat.inj e))

/-- σ(β) = s/d with Φ_p(s/d) = 0 gives Σ_(k<p) X^k D^(p−1−k) = 0 in ℤ[y]/(Φ_p). -/
theorem rootR (j : Nat) (hp : PrimeN (j + 1 + 1)) (σ : Aut (CycloIrr.nfCyc j hp)) :
    CycRoots.hgs (RR j) (cl j (nz σ.s)) (cl j (cst (Int.ofNat σ.d))) (j + 1 + 1) = (RR j).zero := by
  have h1 : cl j (nz (hcomp (phi j) σ.s (Int.ofNat σ.d))) = (RR j).zero :=
    mk_of_zin (phi j) (hm j) _ (zin_peq (phi j) (hm j) _ _ (fun i => (cf_nz _ i).symm) σ.root)
  have h2 : nz (hcomp (phi j) σ.s (Int.ofNat σ.d))
      = polyR.mul polyR.one (CycRoots.hgs polyR (nz σ.s) (cst (Int.ofNat σ.d)) (j + 1 + 1)) :=
    hcomp_gen σ.s σ.d (j + 1 + 1) 0
  rw [h2, mmul, mhgs] at h1
  calc CycRoots.hgs (RR j) (cl j (nz σ.s)) (cl j (cst (Int.ofNat σ.d))) (j + 1 + 1)
      = (RR j).mul (RR j).one (CycRoots.hgs (RR j) (cl j (nz σ.s)) (cl j (cst (Int.ofNat σ.d))) (j + 1 + 1)) := by
        lib_ring
    _ = (RR j).zero := h1

/-- the list σ_a, σ_(a+1), …, σ_(a+m−1). -/
def gl (j : Nat) (hp : PrimeN (j + 1 + 1)) : (m a : Nat) → 1 ≤ a → a + m ≤ j + 1 + 1 → List (Aut (CycloIrr.nfCyc j hp))
  | 0, _, _, _ => []
  | m + 1, a, h1, h2 => CycSig.sig j hp a h1 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right a m)) h2) ::
      gl j hp m (a + 1) (Nat.succ_le_succ (Nat.zero_le a))
        (Nat.le_trans (Nat.le_of_eq (by lib_nat : a + 1 + m = a + (m + 1))) h2)

theorem len_gl (j : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ m a h1 h2, (gl j hp m a h1 h2).length = m
  | 0, _, _, _ => rfl
  | m + 1, a, _, h2 => congrArg Nat.succ (len_gl j hp m (a + 1) (Nat.succ_le_succ (Nat.zero_le a))
      (Nat.le_trans (Nat.le_of_eq (by lib_nat : a + 1 + m = a + (m + 1))) h2))

theorem get_gl (j : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ m a h1 h2 i (hi : i < (gl j hp m a h1 h2).length),
    ((gl j hp m a h1 h2).get ⟨i, hi⟩).s = CycAut.mono (a + i) ∧ ((gl j hp m a h1 h2).get ⟨i, hi⟩).d = 1
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ + 1, _, _, _, 0, _ => ⟨rfl, rfl⟩
  | m + 1, a, _, h2, i + 1, hi =>
    match get_gl j hp m (a + 1) (Nat.succ_le_succ (Nat.zero_le a))
        (Nat.le_trans (Nat.le_of_eq (by lib_nat : a + 1 + m = a + (m + 1))) h2) i (Nat.le_of_succ_le_succ hi) with
    | ⟨hs, hd⟩ => ⟨hs.trans (congrArg CycAut.mono (by lib_nat : a + 1 + i = a + (i + 1))), hd⟩

theorem mem_gl (j : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ m a h1 h2 b, a ≤ b → b < a + m →
    Exists fun τ : Aut (CycloIrr.nfCyc j hp) => τ ∈ gl j hp m a h1 h2 ∧ τ.s = CycAut.mono b ∧ τ.d = 1
  | 0, a, _, _, _, hab, hb => absurd (Nat.lt_of_le_of_lt hab hb) (Nat.lt_irrefl a)
  | m + 1, a, h1, h2, b, hab, hb => match Nat.lt_or_ge a b with
    | Or.inl hlt =>
      match mem_gl j hp m (a + 1) (Nat.succ_le_succ (Nat.zero_le a))
          (Nat.le_trans (Nat.le_of_eq (by lib_nat : a + 1 + m = a + (m + 1))) h2) b hlt
          (Nat.lt_of_lt_of_le hb (Nat.le_of_eq (by lib_nat : a + (m + 1) = a + 1 + m))) with
      | ⟨τ, hm, hs, hd⟩ => ⟨τ, List.Mem.tail _ hm, hs, hd⟩
    | Or.inr hge => ⟨_, List.Mem.head _, congrArg CycAut.mono (Nat.le_antisymm hab hge), rfl⟩

/-- σ_1, …, σ_(p−1). -/
def G (j : Nat) (hp : PrimeN (j + 1 + 1)) : List (Aut (CycloIrr.nfCyc j hp)) :=
  gl j hp (j + 1) 1 (Nat.le_refl 1) (Nat.le_of_eq (by lib_nat : 1 + (j + 1) = j + 1 + 1))

theorem len_G (j : Nat) (hp : PrimeN (j + 1 + 1)) : (G j hp).length = j + 1 := len_gl j hp _ _ _ _

theorem get_G (j : Nat) (hp : PrimeN (j + 1 + 1)) (i : Nat) (hi : i < (G j hp).length) :
    ((G j hp).get ⟨i, hi⟩).s = CycAut.mono (1 + i) ∧ ((G j hp).get ⟨i, hi⟩).d = 1 :=
  get_gl j hp _ _ _ _ i hi

theorem mem_G (j : Nat) (hp : PrimeN (j + 1 + 1)) (b : Nat) (hb1 : 1 ≤ b) (hb : b < j + 1 + 1) :
    Exists fun τ : Aut (CycloIrr.nfCyc j hp) => τ ∈ G j hp ∧ τ.s = CycAut.mono b ∧ τ.d = 1 :=
  mem_gl j hp _ _ _ _ b hb1 (Nat.lt_of_lt_of_le hb (Nat.le_of_eq (by lib_nat : j + 1 + 1 = 1 + (j + 1))))

theorem same_of (j : Nat) (hp : PrimeN (j + 1 + 1)) (σ τ : Aut (CycloIrr.nfCyc j hp)) (b : Nat)
    (hs : τ.s = CycAut.mono b) (hd : τ.d = 1)
    (h : ZeroIn (phi j) (addZ (scZ 1 σ.s) (negZ (scZ (Int.ofNat σ.d) (CycAut.mono b))))) : SameAut σ τ := by
  show ZeroIn (phi j) (addZ (scZ (Int.ofNat τ.d) σ.s) (negZ (scZ (Int.ofNat σ.d) τ.s)))
  rw [hs, hd]
  exact h

theorem zin_of_eq (j : Nat) (p q : T) (e : cl j p = cl j q) : ZeroIn (phi j) (polyR.add p (polyR.neg q)).1 :=
  zin_of_mk (phi j) (hm j) _ (by
    show cl j (polyR.add p (polyR.neg q)) = (RR j).zero
    rw [madd, mneg, e]
    lib_ring)

/-- **every automorphism of ℚ(ζ_p) is some σ_a**. -/
theorem all_aut (j : Nat) (hp : PrimeN (j + 1 + 1)) (σ : Aut (CycloIrr.nfCyc j hp)) :
    Exists fun τ => τ ∈ G j hp ∧ SameAut σ τ := by
  letI : DecidableEq (E j) := decEqQ (phi j) (hm j)
  have hX : Frobenius.pw (RR j) (cl j (nz σ.s)) (j + 1 + 1) = Frobenius.pw (RR j) (cl j (cst (Int.ofNat σ.d))) (j + 1 + 1) :=
    CycRoots.eq_of_sub (RR j) _ _ ((CycRoots.hgeo (RR j) _ _ (j + 1 + 1)).symm.trans (by rw [rootR j hp σ]; lib_ring))
  match CycRoots.roots_all (RR j) (nozdC j hp) (one_ne j) (cl j Y) (j + 1) (hw j) (ho j hp)
      (cl j (cst (Int.ofNat σ.d))) (d_ne j σ.d σ.pos) (cl j (nz σ.s)) hX with
  | ⟨0, _, e⟩ =>
    have r := rootR j hp σ
    rw [e, hgs_mul] at r
    exact match nozdC j hp _ _ r with
      | Or.inl h => absurd h (pwD_ne (RR j) (nozdC j hp) (one_ne j) _ (d_ne j σ.d σ.pos) (j + 1))
      | Or.inr h => absurd h (one_gs j)
  | ⟨b + 1, hb, e⟩ =>
    have e2 : cl j (nz σ.s) = cl j (nz (scZ (Int.ofNat σ.d) (CycAut.mono (b + 1)))) :=
      e.trans (by rw [nz_sc, nz_mono, mmul, mpw])
    have hz : ZeroIn (phi j) (addZ (scZ 1 σ.s) (negZ (scZ (Int.ofNat σ.d) (CycAut.mono (b + 1))))) :=
      zin_peq (phi j) (hm j) _ _ (fun i =>
        (cfA (nz σ.s) (polyR.neg (nz (scZ (Int.ofNat σ.d) (CycAut.mono (b + 1))))) i).trans
          ((congrArg (fun z => cf (nz σ.s).1 i + z) (cfN (nz (scZ (Int.ofNat σ.d) (CycAut.mono (b + 1)))) i)).trans
            (by rw [cf_nz, cf_nz, cf_addZ, cf_negZ, cf_scZ, cf_scZ]; lib_int)))
        (zin_of_eq j _ _ e2)
    match mem_G j hp (b + 1) (Nat.succ_le_succ (Nat.zero_le b)) hb with
    | ⟨τ, hmem, hs, hd⟩ => exact ⟨τ, hmem, same_of j hp σ τ (b + 1) hs hd hz⟩

/-- σ_a = σ_a' ⇒ w^a = w^a'. -/
theorem eq_of_same (j : Nat) (hp : PrimeN (j + 1 + 1)) (τ τ' : Aut (CycloIrr.nfCyc j hp)) (a a' : Nat)
    (hs : τ.s = CycAut.mono a) (hd : τ.d = 1) (hs' : τ'.s = CycAut.mono a') (hd' : τ'.d = 1) (h : SameAut τ τ') :
    Frobenius.pw (RR j) (cl j Y) a = Frobenius.pw (RR j) (cl j Y) a' := by
  have h2 : ZeroIn (phi j) (addZ (scZ (Int.ofNat τ'.d) τ.s) (negZ (scZ (Int.ofNat τ.d) τ'.s))) := h
  rw [hs, hd, hs', hd'] at h2
  have hz : ZeroIn (phi j) (polyR.add (nz (CycAut.mono a)) (polyR.neg (nz (CycAut.mono a')))).1 :=
    zin_peq (phi j) (hm j) _ _ (fun i =>
      ((by rw [cf_addZ, cf_negZ, cf_scZ, cf_scZ, cf_nz, cf_nz]; lib_int :
          cf (addZ (scZ 1 (CycAut.mono a)) (negZ (scZ 1 (CycAut.mono a')))) i
            = cf (nz (CycAut.mono a)).1 i + -cf (nz (CycAut.mono a')).1 i)).trans
        ((cfA (nz (CycAut.mono a)) (polyR.neg (nz (CycAut.mono a'))) i).trans
          (congrArg (fun z => cf (nz (CycAut.mono a)).1 i + z) (cfN (nz (CycAut.mono a')) i))).symm) h2
  have h0 : cl j (polyR.add (nz (CycAut.mono a)) (polyR.neg (nz (CycAut.mono a')))) = (RR j).zero :=
    mk_of_zin (phi j) (hm j) _ hz
  rw [madd, mneg, nz_mono, nz_mono, mpw, mpw] at h0
  exact CycRoots.eq_of_sub (RR j) _ _ h0

/-- ℚ → ℚ(ζ_p). -/
def embQC (j : Nat) (hp : PrimeN (j + 1 + 1)) : Emb NFQ.nfQ (CycloIrr.nfCyc j hp) :=
  ⟨[], 1, Nat.le_refl 1, zin_peq (phi j) (hm j) [] _ (fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl) (fun _ => rfl)⟩

theorem fix_all (j : Nat) (hp : PrimeN (j + 1 + 1)) (σ : Aut (CycloIrr.nfCyc j hp)) : FixE (embQC j hp) σ :=
  fun _ => rfl

theorem card_G (j : Nat) (hp : PrimeN (j + 1 + 1)) :
    (G j hp).length * degZ NFQ.nfQ.f = degZ (CycloIrr.nfCyc j hp).f := by
  rw [len_G]
  show (j + 1) * degZ NFQ.nfQ.f = degZ (CycloIrr.rep (j + 1 + 1))
  (rw [NFQ.nfQ_deg, CycloIrr.phi_deg]) <;> lib_nat

theorem nodup_G (j : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ i k : Nat, ∀ hi : i < (G j hp).length,
    ∀ hk : k < (G j hp).length, SameAut ((G j hp).get ⟨i, hi⟩) ((G j hp).get ⟨k, hk⟩) → i = k := fun i k hi hk h => by
  have gi := get_G j hp i hi
  have gk := get_G j hp k hk
  have e := eq_of_same j hp _ _ (1 + i) (1 + k) gi.1 gi.2 gk.1 gk.2 h
  have e' : Frobenius.pw (RR j) (cl j Y) (i + 1) = Frobenius.pw (RR j) (cl j Y) (k + 1) := by
    rw [(by lib_nat : i + 1 = 1 + i), (by lib_nat : k + 1 = 1 + k)]
    exact e
  have hi' : i + 1 ≤ j + 1 := Nat.lt_of_lt_of_le hi (Nat.le_of_eq (len_G j hp))
  have hk' : k + 1 ≤ j + 1 := Nat.lt_of_lt_of_le hk (Nat.le_of_eq (len_G j hp))
  match Nat.lt_or_ge i k with
  | Or.inl hik =>
    exact absurd (congrArg ((RR j).mul (RR j).one) e'.symm)
      (CycRoots.dist_ne (RR j) (nozdC j hp) (one_ne j) (cl j Y) (j + 1) (hw j) (ho j hp) (RR j).one (one_ne j)
        (i + 1) (k + 1) (Nat.succ_lt_succ hik) hk')
  | Or.inr hge =>
    match Nat.lt_or_ge k i with
    | Or.inl hki =>
      exact absurd (congrArg ((RR j).mul (RR j).one) e')
        (CycRoots.dist_ne (RR j) (nozdC j hp) (one_ne j) (cl j Y) (j + 1) (hw j) (ho j hp) (RR j).one (one_ne j)
          (k + 1) (i + 1) (Nat.succ_lt_succ hki) hi')
    | Or.inr hge' => exact Nat.le_antisymm hge' hge

/-- **Gal(ℚ(ζ_p)/ℚ) = {σ_a : 1 ≤ a < p}**. -/
def galCyc (j : Nat) (hp : PrimeN (j + 1 + 1)) : GalExt NFQ.nfQ (CycloIrr.nfCyc j hp) (embQC j hp) where
  G := G j hp
  fix := fun σ _ => fix_all j hp σ
  all := fun σ _ => all_aut j hp σ
  card := card_G j hp
  nodup := nodup_G j hp

end CycAll

#print axioms CycAll.pwD_ne
#print axioms CycAll.hgs_mul
#print axioms CycAll.hm
#print axioms CycAll.deg
#print axioms CycAll.small_val
#print axioms CycAll.cst_small
#print axioms CycAll.zero_val
#print axioms CycAll.cst_ne
#print axioms CycAll.one_ne
#print axioms CycAll.mkF
#print axioms CycAll.madd
#print axioms CycAll.mmul
#print axioms CycAll.mpw
#print axioms CycAll.mneg
#print axioms CycAll.mgs
#print axioms CycAll.mhgs
#print axioms CycAll.gs_one
#print axioms CycAll.cst1pow
#print axioms CycAll.hcomp_gen
#print axioms CycAll.gsF
#print axioms CycAll.hw
#print axioms CycAll.one_gs
#print axioms CycAll.ho
#print axioms CycAll.nozdC
#print axioms CycAll.d_ne
#print axioms CycAll.rootR
#print axioms CycAll.gl
#print axioms CycAll.len_gl
#print axioms CycAll.get_gl
#print axioms CycAll.mem_gl
#print axioms CycAll.G
#print axioms CycAll.len_G
#print axioms CycAll.get_G
#print axioms CycAll.mem_G
#print axioms CycAll.same_of
#print axioms CycAll.zin_of_eq
#print axioms CycAll.all_aut
#print axioms CycAll.eq_of_same
#print axioms CycAll.embQC
#print axioms CycAll.fix_all
#print axioms CycAll.card_G
#print axioms CycAll.nodup_G
#print axioms CycAll.galCyc

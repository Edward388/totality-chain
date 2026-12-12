/-
  lang/CycPkGal — Gal(ℚ(ζ_(p^(k+1)))/ℚ) = {σ_a : 0 < a < p^(k+1), p ∤ a} as a GalExt (P1j tool J5b).
  In the domain R = ℤ[y]/(Φ) (Φ = Φ_(p^(k+1)) irreducible) ζ = y has exact order p^(k+1) (CycPkOrd). For an
  automorphism σ = s/d, hcomp Φ s d = Σ_(i<p) (s^N)^i (d^N)^(p−1−i) (HomEv), so X = s, D = d satisfy X^(Np) = D^(Np) and
  X = D ζ^a (CycRoots.roots_all). p | a is impossible (then X^N = D^N and Φ(s/d) d^(deg) = p D^(N(p−1)) ≠ 0), so σ = σ_a
  with p ∤ a. The σ_a are distinct because the powers ζ^a (a < Np) are, and there are (p − 1) N of them.
    nozdP, oneP, dP_ne, mhgsN, rootP, hXP        the domain; the equation of an automorphism
    pw_mult, rem_ne, invP, sigP                  inverses mod p; σ_a for every a with p ∤ a
    glP, len_split, len_all, len_block, len_blocks, mem_glP, range_glP   the list of the σ_a and its length
    zmono, eq_of_same, NS, ns_get, ns_glP        σ_a ≠ σ_b for a ≠ b
    same_of, all_aut, GP, card_G, nodup_G, fix_all, galPk   the GalExt
  Lean 4 core plus lang/CycPkOrd, lang/HomEv; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycPkOrd
import lang.HomEv

namespace CycPkGal

open NumField ZPDeg ZPRed ZPRing PDiv CycAut GalFin FTAChain

theorem nozdP (j k : Nat) (hp : PrimeN (j + 1 + 1)) : DetChain.NoZD (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) :=
  match CycPkOrd.degS j k with
  | ⟨n, hn⟩ =>
    have e : ((j + 1 + 1) ^ k) * (j + 1) = n + 1 := (CycPk.phiPk_deg j k).symm.trans hn
    NFQuot.nozd (CycPkFrob.F j k) (CycPkFrob.hmF j k) (CycPk.phiPk_irr j k hp) n (e ▸ CycPk.phiPk_van j k) (e ▸ CycPk.phiPk_top j k)

theorem oneP (j k : Nat) : ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one ≠ ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).zero :=
  match CycPkOrd.degS j k with
  | ⟨n, hn⟩ => NFCl.one_ne (CycPkFrob.F j k) (CycPkFrob.hmF j k) n hn

theorem dP_ne (j k : Nat) : ∀ d : Nat, 1 ≤ d → NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (cst (Int.ofNat d)) ≠ ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).zero
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | _ + 1, _ => match CycPkOrd.degS j k with
    | ⟨n, hn⟩ => NFCl.cst_ne (CycPkFrob.F j k) (CycPkFrob.hmF j k) n hn _ (fun e => Nat.noConfusion (Int.ofNat.inj e))

theorem mhgsN (j k : Nat) (x y : T) : ∀ n, NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (CycRoots.hgs polyR x y n) = CycRoots.hgs (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) x) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) y) n
  | 0 => rfl
  | n + 1 => by
    show NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (polyR.add (Frobenius.pw polyR y n) (polyR.mul x (CycRoots.hgs polyR x y n)))
      = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).add (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) y) n) (((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).mul (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) x) (CycRoots.hgs (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) x) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) y) n))
    rw [NFCl.madd, NFCl.mmul, NFCl.mpw, mhgsN j k x y n]

/-- the equation of an automorphism σ = s/d: Σ_(i<p) (X^N)^i (D^N)^(p−1−i) = 0. -/
theorem rootP (j k : Nat) (hp : PrimeN (j + 1 + 1)) (σ : Aut (CycPk.nfCycPk j k hp)) :
    CycRoots.hgs (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (nz σ.s)) ((j + 1 + 1) ^ k)) (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (cst (Int.ofNat σ.d))) ((j + 1 + 1) ^ k)) (j + 1 + 1)
      = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).zero := by
  have h1 : NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (nz (hcomp (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1 σ.s (Int.ofNat σ.d))) = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).zero :=
    NFQuot.mk_of_zin (CycPkFrob.F j k) (CycPkFrob.hmF j k) _ (NFQuot.zin_peq (CycPkFrob.F j k) (CycPkFrob.hmF j k) _ _ (fun i => (cf_nz _ i).symm) σ.root)
  rw [HomEv.hcomp_phi j k σ.s σ.d, mhgsN, NFCl.mpw, NFCl.mpw] at h1
  exact h1

/-- **X^(Np) = D^(Np)**. -/
theorem hXP (j k : Nat) (hp : PrimeN (j + 1 + 1)) (σ : Aut (CycPk.nfCycPk j k hp)) :
    Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (nz σ.s)) (((j + 1 + 1) ^ k) * (j + 1 + 1)) = Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (cst (Int.ofNat σ.d))) (((j + 1 + 1) ^ k) * (j + 1 + 1)) := by
  have g := CycRoots.hgeo (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (nz σ.s)) ((j + 1 + 1) ^ k)) (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (cst (Int.ofNat σ.d))) ((j + 1 + 1) ^ k)) (j + 1 + 1)
  rw [rootP j k hp σ] at g
  have g2 := CycRoots.eq_of_sub (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) _ _ (g.symm.trans (by lib_ring))
  rw [CycRoots.pw_pw, CycRoots.pw_pw] at g2
  exact g2

section
variable {R : Type} (K : DetChain.CRing R)

theorem pw_mult (w : R) (N P q : Nat) (hw : Frobenius.pw K w (N * P) = K.one) :
    Frobenius.pw K w ((q * P + 0) * N) = K.one := by
  rw [(by lib_nat : (q * P + 0) * N = N * P * q), ← CycRoots.pw_pw, hw, CycRoots.pw_one]
end

theorem rem_ne (j x : Nat) (h1 : 1 ≤ x) (h2 : x < j + 1 + 1) : rem (j + 1 + 1) x ≠ 0 := fun h =>
  match rem_spec (j + 1) x with
  | ⟨q, r, _, hx, _, hr⟩ => by
    have r0 : r = 0 := hr.symm.trans h
    rw [r0] at hx
    cases q with
    | zero =>
      have e : x = 0 := hx.trans (by lib_nat)
      rw [e] at h1
      exact Nat.not_succ_le_zero 0 h1
    | succ q =>
      have e : x = (j + 1 + 1) + q * (j + 1 + 1) := hx.trans (by lib_nat)
      exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le h2 (by rw [e]; exact Nat.le_add_right _ _))

/-- **an inverse of a mod p** when p ∤ a. -/
theorem invP (j : Nat) (hp : PrimeN (j + 1 + 1)) (a : Nat) (ha : rem (j + 1 + 1) a ≠ 0) :
    Exists fun b : Nat => Exists fun t : Nat => a * b = 1 + (j + 1 + 1) * t :=
  match rem_spec (j + 1) a with
  | ⟨q, r, kk, hx, hr, hrem⟩ =>
    match r, hx, hr, hrem with
    | 0, _, _, hrem => absurd hrem ha
    | r + 1, hx, hr, _ =>
      have hlt : r + 1 < (j + 1 + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self (r + 1)) (Nat.le.intro ((by lib_nat :
        r + 1 + 1 + kk = r + 1 + (kk + 1)).trans hr))
      match CycSig.inv_mod j hp (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) hlt with
      | ⟨b, t, hb⟩ => ⟨b, t + q * b, by
          rw [hx, (by lib_nat : (q * (j + 1 + 1) + (r + 1)) * b = (r + 1) * b + (j + 1 + 1) * (q * b)), hb]
          lib_nat⟩

/-- σ_a for p ∤ a. -/
def sigP (j k : Nat) (hp : PrimeN (j + 1 + 1)) (a : Nat) (ha : rem (j + 1 + 1) a ≠ 0) : Aut (CycPk.nfCycPk j k hp) where
  s := mono a
  d := 1
  pos := Nat.le_refl 1
  root := match invP j hp a ha with
    | ⟨b, t, hab⟩ => (CycPkAut.sigPk j k hp a b t hab).root

/-- σ_a for a ≤ e < a + m with p ∤ e. -/
def glP (j k : Nat) (hp : PrimeN (j + 1 + 1)) : Nat → Nat → List (Aut (CycPk.nfCycPk j k hp))
  | 0, _ => []
  | m + 1, a => if h : rem (j + 1 + 1) a = 0 then glP j k hp m (a + 1) else sigP j k hp a h :: glP j k hp m (a + 1)

theorem dif_pos' {c : Prop} [inst : Decidable c] {α : Type} {t : c → α} {e : ¬c → α} (hc : c) :
    dite c t e = t hc := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hc h

theorem dif_neg' {c : Prop} [inst : Decidable c] {α : Type} {t : c → α} {e : ¬c → α} (hc : ¬c) :
    dite c t e = e hc := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

theorem glP_skip (j k : Nat) (hp : PrimeN (j + 1 + 1)) (m a : Nat) (h : rem (j + 1 + 1) a = 0) :
    glP j k hp (m + 1) a = glP j k hp m (a + 1) := by
  show (if h : rem (j + 1 + 1) a = 0 then glP j k hp m (a + 1) else sigP j k hp a h :: glP j k hp m (a + 1)) = _
  exact dif_pos' h

theorem glP_keep (j k : Nat) (hp : PrimeN (j + 1 + 1)) (m a : Nat) (h : ¬ rem (j + 1 + 1) a = 0) :
    glP j k hp (m + 1) a = sigP j k hp a h :: glP j k hp m (a + 1) := by
  show (if h : rem (j + 1 + 1) a = 0 then glP j k hp m (a + 1) else sigP j k hp a h :: glP j k hp m (a + 1)) = _
  exact dif_neg' h

theorem len_split (j k : Nat) (hp : PrimeN (j + 1 + 1)) (m2 : Nat) : ∀ m1 a,
    (glP j k hp (m2 + m1) a).length = (glP j k hp m1 a).length + (glP j k hp m2 (a + m1)).length
  | 0, a => (by lib_nat : (glP j k hp m2 a).length = 0 + (glP j k hp m2 a).length)
  | m1 + 1, a => by
    show (glP j k hp ((m2 + m1) + 1) a).length = (glP j k hp (m1 + 1) a).length + (glP j k hp m2 (a + (m1 + 1))).length
    rw [(by lib_nat : a + (m1 + 1) = a + 1 + m1)]
    match Nat.decEq (rem (j + 1 + 1) a) 0 with
    | isTrue h =>
      rw [glP_skip j k hp _ a h, glP_skip j k hp _ a h]
      exact len_split j k hp m2 m1 (a + 1)
    | isFalse h =>
      rw [glP_keep j k hp _ a h, glP_keep j k hp _ a h]
      show (glP j k hp (m2 + m1) (a + 1)).length + 1 = ((glP j k hp m1 (a + 1)).length + 1) + _
      rw [len_split j k hp m2 m1 (a + 1)]
      lib_nat

theorem len_all (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ m a, (∀ i, i < m → rem (j + 1 + 1) (a + i) ≠ 0) → (glP j k hp m a).length = m
  | 0, _, _ => rfl
  | m + 1, a, h => by
    rw [glP_keep j k hp m a (h 0 (Nat.zero_lt_succ m))]
    exact congrArg Nat.succ (len_all j k hp m (a + 1) (fun i hi => by
      rw [(by lib_nat : a + 1 + i = a + (i + 1))]
      exact h (i + 1) (Nat.succ_lt_succ hi)))

theorem rem_blk (j b x : Nat) : rem (j + 1 + 1) ((j + 1 + 1) * b + x) = rem (j + 1 + 1) x := by
  rw [nmul_comm]
  exact rem_add_mul (j + 1) x b

theorem len_block (j k : Nat) (hp : PrimeN (j + 1 + 1)) (b : Nat) : (glP j k hp (j + 1 + 1) ((j + 1 + 1) * b)).length = j + 1 := by
  rw [glP_skip j k hp (j + 1) _ ((by rw [(by lib_nat : (j + 1 + 1) * b = (j + 1 + 1) * b + 0)]; exact rem_blk j b 0) : rem (j + 1 + 1) ((j + 1 + 1) * b) = 0)]
  exact len_all j k hp (j + 1) _ (fun i hi => by
    rw [(by lib_nat : (j + 1 + 1) * b + 1 + i = (j + 1 + 1) * b + (i + 1)), rem_blk]
    exact rem_ne j (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) (Nat.succ_lt_succ hi))

theorem len_blocks (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ c b, (glP j k hp ((j + 1 + 1) * c) ((j + 1 + 1) * b)).length = (j + 1) * c
  | 0, _ => rfl
  | c + 1, b => by
    show (glP j k hp ((j + 1 + 1) * c + (j + 1 + 1)) ((j + 1 + 1) * b)).length = (j + 1) * (c + 1)
    rw [len_split, len_block, (by lib_nat : (j + 1 + 1) * b + (j + 1 + 1) = (j + 1 + 1) * (b + 1)), len_blocks j k hp c (b + 1)]
    lib_nat

theorem mem_glP (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ m a e, a ≤ e → e < a + m → rem (j + 1 + 1) e ≠ 0 →
    Exists fun τ : Aut (CycPk.nfCycPk j k hp) => τ ∈ glP j k hp m a ∧ τ.s = mono e ∧ τ.d = 1
  | 0, a, _, hae, he, _ => absurd (Nat.lt_of_le_of_lt hae he) (Nat.lt_irrefl a)
  | m + 1, a, e, hae, he, hr => match Nat.lt_or_ge a e with
    | Or.inl hlt =>
      match mem_glP j k hp m (a + 1) e hlt (Nat.lt_of_lt_of_le he (Nat.le_of_eq (by lib_nat))) hr with
      | ⟨τ, hm, hs, hd⟩ =>
        have hmem : τ ∈ glP j k hp (m + 1) a := by
          match Nat.decEq (rem (j + 1 + 1) a) 0 with
          | isTrue h => rw [glP_skip j k hp m a h]; exact hm
          | isFalse h => rw [glP_keep j k hp m a h]; exact List.Mem.tail _ hm
        ⟨τ, hmem, hs, hd⟩
    | Or.inr hge =>
      have hea : a = e := Nat.le_antisymm hae hge
      have hra : ¬ rem (j + 1 + 1) a = 0 := by rw [hea]; exact hr
      ⟨sigP j k hp a hra, by rw [glP_keep j k hp m a hra]; exact List.Mem.head _, by show mono a = mono e; rw [hea], rfl⟩

theorem range_glP (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ m a τ, τ ∈ glP j k hp m a →
    Exists fun e : Nat => a ≤ e ∧ e < a + m ∧ τ.s = mono e ∧ τ.d = 1
  | 0, _, _, hm => nomatch hm
  | m + 1, a, τ, hm => by
    match Nat.decEq (rem (j + 1 + 1) a) 0 with
    | isTrue h =>
      rw [glP_skip j k hp m a h] at hm
      match range_glP j k hp m (a + 1) τ hm with
      | ⟨e, h1, h2, hs, hd⟩ => exact ⟨e, Nat.le_of_succ_le h1, Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (by lib_nat)), hs, hd⟩
    | isFalse h =>
      rw [glP_keep j k hp m a h] at hm
      cases hm with
      | head => exact ⟨a, Nat.le_refl a, Nat.lt_succ_of_le (Nat.le_add_right a m), rfl, rfl⟩
      | tail _ hm' =>
        match range_glP j k hp m (a + 1) τ hm' with
        | ⟨e, h1, h2, hs, hd⟩ => exact ⟨e, Nat.le_of_succ_le h1, Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (by lib_nat)), hs, hd⟩

theorem npS (j k : Nat) : Exists fun n : Nat => ((j + 1 + 1) ^ k) * (j + 1 + 1) = n + 1 :=
  match Nat.le.dest (Nat.mul_le_mul (CycPk.hN j k) (Nat.succ_le_succ (Nat.zero_le (j + 1))) : 1 * 1 ≤ ((j + 1 + 1) ^ k) * (j + 1 + 1)) with
  | ⟨n, hn⟩ => ⟨n, hn.symm.trans (by lib_nat)⟩

/-- **ζ^e ≠ ζ^a for a < e < p^(k+1)**. -/
theorem ne_pow (j k : Nat) (hp : PrimeN (j + 1 + 1)) (a e : Nat) (hae : a < e) (he : e < ((j + 1 + 1) ^ k) * (j + 1 + 1)) :
    Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) e ≠ Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) a := fun h =>
  match npS j k with
  | ⟨n, hn⟩ =>
    have hw' : Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) (n + 1) = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one := by rw [← hn]; exact CycPkFrob.hw j k
    have ho' : ∀ m, 1 ≤ m → m ≤ n → Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) m ≠ ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one := fun m h1 h2 =>
      CycPkOrd.ho j k hp m h1 (by rw [hn]; exact Nat.lt_succ_of_le h2)
    CycRoots.dist_ne (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (nozdP j k hp) (oneP j k) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) n hw' ho' ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one (oneP j k) a e hae
      (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le he (Nat.le_of_eq hn))) (by rw [h])

theorem eq_of_sameP (j k : Nat) (hp : PrimeN (j + 1 + 1)) (τ τ' : Aut (CycPk.nfCycPk j k hp)) (a a' : Nat)
    (hs : τ.s = mono a) (hd : τ.d = 1) (hs' : τ'.s = mono a') (hd' : τ'.d = 1) (h : SameAut τ τ') :
    Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) a = Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) a' := by
  have h2 : ZeroIn (CycPkFrob.F j k) (addZ (scZ (Int.ofNat τ'.d) τ.s) (negZ (scZ (Int.ofNat τ.d) τ'.s))) := h
  rw [hs, hd, hs', hd'] at h2
  have hz : ZeroIn (CycPkFrob.F j k) (polyR.add (nz (mono a)) (polyR.neg (nz (mono a')))).1 :=
    NFQuot.zin_peq (CycPkFrob.F j k) (CycPkFrob.hmF j k) _ _ (fun i =>
      ((by rw [cf_addZ, cf_negZ, cf_scZ, cf_scZ, cf_nz, cf_nz]; lib_int :
          cf (addZ (scZ 1 (mono a)) (negZ (scZ 1 (mono a')))) i
            = cf (nz (mono a)).1 i + -cf (nz (mono a')).1 i)).trans
        ((cfA (nz (mono a)) (polyR.neg (nz (mono a'))) i).trans
          (congrArg (fun z => cf (nz (mono a)).1 i + z) (cfN (nz (mono a')) i))).symm) h2
  have h0 : NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (polyR.add (nz (mono a)) (polyR.neg (nz (mono a')))) = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).zero :=
    NFQuot.mk_of_zin (CycPkFrob.F j k) (CycPkFrob.hmF j k) _ hz
  rw [NFCl.madd, NFCl.mneg, nz_mono, nz_mono, NFCl.mpw, NFCl.mpw] at h0
  exact CycRoots.eq_of_sub (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) _ _ h0

/-- pairwise non-equal automorphisms. -/
def NS {L : NF} : List (Aut L) → Prop
  | [] => True
  | σ :: l => (∀ τ, τ ∈ l → SameAut σ τ → False) ∧ (∀ τ, τ ∈ l → SameAut τ σ → False) ∧ NS l

theorem get_memL {α : Type} : ∀ (l : List α) (i : Nat) (h : i < l.length), l.get ⟨i, h⟩ ∈ l
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: l, i + 1, h => List.Mem.tail _ (get_memL l i (Nat.lt_of_succ_lt_succ h))

theorem ns_get {L : NF} : ∀ (l : List (Aut L)), NS l → ∀ (i k : Nat) (hi : i < l.length) (hk : k < l.length),
    SameAut (l.get ⟨i, hi⟩) (l.get ⟨k, hk⟩) → i = k
  | [], _, i, _, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: l, hn, 0, k + 1, _, hk, h => (hn.1 _ (get_memL l k (Nat.lt_of_succ_lt_succ hk)) h).elim
  | _ :: l, hn, i + 1, 0, hi, _, h => (hn.2.1 _ (get_memL l i (Nat.lt_of_succ_lt_succ hi)) h).elim
  | _ :: l, hn, i + 1, k + 1, hi, hk, h =>
    congrArg Nat.succ (ns_get l hn.2.2 i k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hk) h)

theorem ns_glP (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ m a, a + m ≤ ((j + 1 + 1) ^ k) * (j + 1 + 1) → NS (glP j k hp m a)
  | 0, _, _ => trivial
  | m + 1, a, hb => by
    have hb' : a + 1 + m ≤ ((j + 1 + 1) ^ k) * (j + 1 + 1) := Nat.le_trans (Nat.le_of_eq (by lib_nat)) hb
    match Nat.decEq (rem (j + 1 + 1) a) 0 with
    | isTrue h =>
      rw [glP_skip j k hp m a h]
      exact ns_glP j k hp m (a + 1) hb'
    | isFalse h =>
      rw [glP_keep j k hp m a h]
      refine ⟨fun τ hτ hs => ?_, fun τ hτ hs => ?_, ns_glP j k hp m (a + 1) hb'⟩
      · match range_glP j k hp m (a + 1) τ hτ with
        | ⟨e, h1, h2, hse, hde⟩ =>
          exact ne_pow j k hp a e h1 (Nat.lt_of_lt_of_le h2 hb')
            (eq_of_sameP j k hp _ τ a e rfl rfl hse hde hs).symm
      · match range_glP j k hp m (a + 1) τ hτ with
        | ⟨e, h1, h2, hse, hde⟩ =>
          exact ne_pow j k hp a e h1 (Nat.lt_of_lt_of_le h2 hb')
            (eq_of_sameP j k hp τ _ e a hse hde rfl rfl hs)

theorem gs_one_ne (j k : Nat) : gs (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one (j + 1 + 1) ≠ ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).zero := fun h => CycPkOrd.p_ne j k (by
  rw [← CycAll.gs_one, CycPkOrd.mgsN]
  exact h)

theorem same_ofP (j k : Nat) (hp : PrimeN (j + 1 + 1)) (σ τ : Aut (CycPk.nfCycPk j k hp)) (b : Nat) (hs : τ.s = mono b) (hd : τ.d = 1)
    (h : ZeroIn (CycPkFrob.F j k) (addZ (scZ 1 σ.s) (negZ (scZ (Int.ofNat σ.d) (mono b))))) : SameAut σ τ := by
  show ZeroIn (CycPkFrob.F j k) (addZ (scZ (Int.ofNat τ.d) σ.s) (negZ (scZ (Int.ofNat σ.d) τ.s)))
  rw [hs, hd]
  exact h

/-- the list of the σ_a. -/
def GP (j k : Nat) (hp : PrimeN (j + 1 + 1)) : List (Aut (CycPk.nfCycPk j k hp)) := glP j k hp ((j + 1 + 1) * ((j + 1 + 1) ^ k)) 0

/-- **every automorphism of ℚ(ζ_(p^(k+1))) is some σ_a**. -/
theorem all_aut (j k : Nat) (hp : PrimeN (j + 1 + 1)) (σ : Aut (CycPk.nfCycPk j k hp)) : Exists fun τ => τ ∈ GP j k hp ∧ SameAut σ τ := by
  letI : DecidableEq (NFCl.E (CycPkFrob.F j k) (CycPkFrob.hmF j k)) := NFQuot.decEqQ (CycPkFrob.F j k) (CycPkFrob.hmF j k)
  obtain ⟨n, hn⟩ := npS j k
  have hX := hXP j k hp σ
  rw [hn] at hX
  have hw' : Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) (n + 1) = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one := by rw [← hn]; exact CycPkFrob.hw j k
  have ho' : ∀ m, 1 ≤ m → m ≤ n → Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) m ≠ ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one := fun m h1 h2 =>
    CycPkOrd.ho j k hp m h1 (by rw [hn]; exact Nat.lt_succ_of_le h2)
  match CycRoots.roots_all (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (nozdP j k hp) (oneP j k) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) n hw' ho'
      (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (cst (Int.ofNat σ.d))) (dP_ne j k σ.d σ.pos) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (nz σ.s)) hX with
  | ⟨a, ha, eX⟩ =>
    match Nat.decEq (rem (j + 1 + 1) a) 0 with
    | isTrue h0 =>
      match rem_spec (j + 1) a with
      | ⟨q, r, _, hx, _, hr⟩ =>
        have r0 : r = 0 := hr.symm.trans h0
        rw [r0] at hx
        have hXN : Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (nz σ.s)) ((j + 1 + 1) ^ k)
            = ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).mul (Frobenius.pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (cst (Int.ofNat σ.d))) ((j + 1 + 1) ^ k)) ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one := by
          rw [eX, CycRoots.pw_mul, CycRoots.pw_pw (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) a, hx, pw_mult (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) Y) ((j + 1 + 1) ^ k) (j + 1 + 1) q (CycPkFrob.hw j k)]
        have r := rootP j k hp σ
        rw [hXN, CycAll.hgs_mul (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) _ ((NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k))).one (j + 1)] at r
        exact match nozdP j k hp _ _ r with
          | Or.inl h => absurd h (CycAll.pwD_ne (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (nozdP j k hp) (oneP j k) _
              (CycAll.pwD_ne (NFCl.RR (CycPkFrob.F j k) (CycPkFrob.hmF j k)) (nozdP j k hp) (oneP j k) _ (dP_ne j k σ.d σ.pos) ((j + 1 + 1) ^ k)) (j + 1))
          | Or.inr h => absurd h (gs_one_ne j k)
    | isFalse h1 =>
      have e2 : NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (nz σ.s) = NFCl.cl (CycPkFrob.F j k) (CycPkFrob.hmF j k) (nz (scZ (Int.ofNat σ.d) (mono a))) :=
        eX.trans (by rw [nz_sc, nz_mono, NFCl.mmul, NFCl.mpw])
      have hz : ZeroIn (CycPkFrob.F j k) (addZ (scZ 1 σ.s) (negZ (scZ (Int.ofNat σ.d) (mono a)))) :=
        NFQuot.zin_peq (CycPkFrob.F j k) (CycPkFrob.hmF j k) _ _ (fun i =>
          (cfA (nz σ.s) (polyR.neg (nz (scZ (Int.ofNat σ.d) (mono a)))) i).trans
            ((congrArg (fun z => cf (nz σ.s).1 i + z) (cfN (nz (scZ (Int.ofNat σ.d) (mono a))) i)).trans
              (by rw [cf_nz, cf_nz, cf_addZ, cf_negZ, cf_scZ, cf_scZ]; lib_int)))
          (CycPkFrob.zin_of_eq j k _ _ e2)
      have ha' : a < 0 + (j + 1 + 1) * ((j + 1 + 1) ^ k) := Nat.lt_of_lt_of_le ha (Nat.le_of_eq (by rw [← hn]; generalize ((j + 1 + 1) ^ k) = N'; lib_nat))
      match mem_glP j k hp ((j + 1 + 1) * ((j + 1 + 1) ^ k)) 0 a (Nat.zero_le a) ha' h1 with
      | ⟨τ, hm, hs, hd⟩ => exact ⟨τ, hm, same_ofP j k hp σ τ a hs hd hz⟩

theorem card_G (j k : Nat) (hp : PrimeN (j + 1 + 1)) : (GP j k hp).length * degZ NFQ.nfQ.f = degZ (CycPk.nfCycPk j k hp).f := by
  show (glP j k hp ((j + 1 + 1) * ((j + 1 + 1) ^ k)) ((j + 1 + 1) * 0)).length * degZ NFQ.nfQ.f = degZ (gs polyR (Frobenius.pw polyR Y ((j + 1 + 1) ^ k)) (j + 1 + 1)).1
  rw [len_blocks, NFQ.nfQ_deg, CycPk.phiPk_deg]
  generalize ((j + 1 + 1) ^ k) = N'
  lib_nat

theorem nodup_G (j k : Nat) (hp : PrimeN (j + 1 + 1)) : ∀ i kk : Nat, ∀ hi : i < (GP j k hp).length,
    ∀ hk : kk < (GP j k hp).length, SameAut ((GP j k hp).get ⟨i, hi⟩) ((GP j k hp).get ⟨kk, hk⟩) → i = kk :=
  ns_get (GP j k hp) (ns_glP j k hp ((j + 1 + 1) * ((j + 1 + 1) ^ k)) 0 (Nat.le_of_eq (by generalize ((j + 1 + 1) ^ k) = N'; lib_nat)))

theorem fix_all (j k : Nat) (hp : PrimeN (j + 1 + 1)) (σ : Aut (CycPk.nfCycPk j k hp)) : FixE (CycPkFrob.embQPk j k hp) σ := fun _ => rfl

/-- **Gal(ℚ(ζ_(p^(k+1)))/ℚ) = {σ_a : p ∤ a}**. -/
def galPk (j k : Nat) (hp : PrimeN (j + 1 + 1)) : GalExt NFQ.nfQ (CycPk.nfCycPk j k hp) (CycPkFrob.embQPk j k hp) where
  G := GP j k hp
  fix := fun σ _ => fix_all j k hp σ
  all := fun σ _ => all_aut j k hp σ
  card := card_G j k hp
  nodup := nodup_G j k hp

end CycPkGal

#print axioms CycPkGal.nozdP
#print axioms CycPkGal.oneP
#print axioms CycPkGal.dP_ne
#print axioms CycPkGal.mhgsN
#print axioms CycPkGal.rootP
#print axioms CycPkGal.hXP
#print axioms CycPkGal.pw_mult
#print axioms CycPkGal.rem_ne
#print axioms CycPkGal.invP
#print axioms CycPkGal.sigP
#print axioms CycPkGal.glP
#print axioms CycPkGal.dif_pos'
#print axioms CycPkGal.dif_neg'
#print axioms CycPkGal.glP_skip
#print axioms CycPkGal.glP_keep
#print axioms CycPkGal.len_split
#print axioms CycPkGal.len_all
#print axioms CycPkGal.rem_blk
#print axioms CycPkGal.len_block
#print axioms CycPkGal.len_blocks
#print axioms CycPkGal.mem_glP
#print axioms CycPkGal.range_glP
#print axioms CycPkGal.npS
#print axioms CycPkGal.ne_pow
#print axioms CycPkGal.eq_of_sameP
#print axioms CycPkGal.NS
#print axioms CycPkGal.get_memL
#print axioms CycPkGal.ns_get
#print axioms CycPkGal.ns_glP
#print axioms CycPkGal.gs_one_ne
#print axioms CycPkGal.same_ofP
#print axioms CycPkGal.GP
#print axioms CycPkGal.all_aut
#print axioms CycPkGal.card_G
#print axioms CycPkGal.nodup_G
#print axioms CycPkGal.fix_all
#print axioms CycPkGal.galPk

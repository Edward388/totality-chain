/-
  bsd/SqRes.lean — T39 (goal G289e-5): tools for the second descent on the coverings of E_42486,
    PM A a            A = a or A = −a (a natural number),  pm_exists, pm_mul, pm_sq, pm_nat_sq, pm_dvd, pm_unique,
    sq_split          a·b = n·n ⇒ a = g·u², b = g·w² (g = gcd(a, b)),
    dvd_tab           a finite table over k ≤ N gives F k for every divisor k of N,
    quad_res          Q(α, β, γ)(p·q + x, p·r + z) ≡ (a x² + b x z + c z²) % p   when α ≡ a, β ≡ b, γ ≡ c (mod p),
    sq_of_pm          T = ±k·w², k and −k squares mod p ⇒ T ≡ S² (mod p),
    isSq_of           T ≡ S² and T ≡ r (mod p), r < p ⇒ r is a square mod p (table form, bsd/Res97b),
    res_eq            two residues below p of the same integer are equal.
  Lean 4 core plus lib/Gcd, lib/ModN, lib/Burnside, lib/Semi and the pieces bsd/Res97b, bsd/ResUnique, bsd/ModLink,
  bsd/QuadShift, bsd/CoprimeSq, bsd/SqDvd.
-/
import lib.Gcd
import lib.ModN
import lib.Burnside
import lib.Semi
import bsd.Res97b
import bsd.ResUnique
import bsd.ModLink
import bsd.QuadShift
import bsd.CoprimeSq
import bsd.SqDvd

namespace SqRes
open LibGcd LibInt LibBurnside Res97b

/-! ## Booleans -/

def imp (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => true

theorem imp_mp {a b : Bool} (h : imp a b = true) (ha : a = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion ha
  | true => exact h

theorem or_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem any_below_ex (f : Nat → Bool) : ∀ n, anyBelow f n = true → ∃ x, x < n ∧ f x = true
  | 0, h => Bool.noConfusion (h : false = true)
  | n + 1, h => by
    cases hf : f n with
    | true => exact ⟨n, Nat.lt_succ_self n, hf⟩
    | false =>
      have e : (f n || anyBelow f n) = true := h
      rw [hf] at e
      obtain ⟨x, hx, hfx⟩ := any_below_ex f n e
      exact ⟨x, Nat.lt_succ_of_lt hx, hfx⟩

theorem isSq_ex {p m : Nat} (h : isSq p m = true) : ∃ s, s * s % p = m := by
  obtain ⟨s, _, hs⟩ := any_below_ex (fun s => Nat.beq (s * s % p) m) p h
  exact ⟨s, LibMod.beq_true hs⟩

/-! ## Divisor tables -/

theorem zero_or_pos : ∀ g : Nat, g = 0 ∨ 0 < g
  | 0 => Or.inl rfl
  | g + 1 => Or.inr (Nat.succ_pos g)

theorem pos_of_dvd {k N : Nat} (hN : 0 < N) (h : k ∣ N) : 0 < k := by
  obtain ⟨c, hc⟩ := h
  cases zero_or_pos k with
  | inr hk => exact hk
  | inl hk =>
    have e : N = 0 := by rw [hc, hk]; lib_nat
    rw [e] at hN
    exact absurd hN (Nat.lt_irrefl 0)

theorem le_of_dvd' {k N : Nat} (hN : 0 < N) (h : k ∣ N) : k ≤ N := by
  obtain ⟨c, hc⟩ := h
  cases c with
  | zero =>
    rw [hc] at hN
    exact absurd (hN : 0 < 0) (Nat.lt_irrefl 0)
  | succ c =>
    rw [hc]
    exact (LibMod.le_add_l k (k * c) : k ≤ k * c + k)

/-- a table `∀ k ≤ N, N % k = 0 → F k` gives F k for every divisor k of N -/
theorem dvd_tab (N : Nat) (hN : 0 < N) (F : Nat → Bool)
    (ht : allBelow (fun k => imp (Nat.beq (N % k) 0) (F k)) (N + 1) = true) (k : Nat) (hk : k ∣ N) :
    F k = true := by
  have h1 : imp (Nat.beq (N % k) 0) (F k) = true :=
    all_below (fun k => imp (Nat.beq (N % k) 0) (F k)) (N + 1) k ht (Nat.lt_succ_of_le (le_of_dvd' hN hk))
  have h0 : N % k = 0 := ModLink.mod_of_dvd k (pos_of_dvd hN hk) N hk
  have hb : Nat.beq (N % k) 0 = true := by rw [h0]; exact LibMod.beq_self 0
  exact imp_mp h1 hb

/-! ## Integer divisibility -/

theorem idv_symm {p A B : Int} (h : IDv p (A - B)) : IDv p (B - A) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, by
    have e : B - A = -(A - B) := by lib_int
    rw [e, hc]; lib_int⟩

theorem idv_mul {p A : Int} (h : IDv p A) (c : Int) : IDv p (A * c) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d * c, by rw [hd]; lib_int⟩

theorem idv_sub_zero {p A : Int} (h : IDv p A) : IDv p (A - Int.ofNat 0) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by
    have e : A - Int.ofNat 0 = A := by show A - 0 = A; lib_int
    rw [e, hc]⟩

/-! ## Signs -/

abbrev PM (A : Int) (a : Nat) : Prop := A = Int.ofNat a ∨ A = -Int.ofNat a

theorem pm_exists : ∀ A : Int, ∃ a : Nat, PM A a
  | Int.ofNat n => ⟨n, Or.inl rfl⟩
  | Int.negSucc n => ⟨n + 1, Or.inr rfl⟩

theorem nat_add_zero {x z : Nat} (h : x + z = 0) : x = 0 ∧ z = 0 := by
  cases z with
  | succ k => exact Nat.noConfusion (h : Nat.succ (x + k) = 0)
  | zero =>
    cases x with
    | zero => exact ⟨rfl, rfl⟩
    | succ k => exact Nat.noConfusion (h : Nat.succ k = 0)

theorem neg_zero {x z : Nat} (h : Int.ofNat x = -Int.ofNat z) : x = 0 ∧ z = 0 := by
  have e : Int.ofNat (x + z) = Int.ofNat 0 := by
    show Int.ofNat x + Int.ofNat z = 0
    rw [h]; lib_int
  exact nat_add_zero (Int.ofNat.inj e)

theorem pm_mul {A B : Int} {a b : Nat} (ha : PM A a) (hb : PM B b) : PM (A * B) (a * b) := by
  cases ha with
  | inl ea =>
    cases hb with
    | inl eb => exact Or.inl (by rw [ea, eb] <;> exact rfl)
    | inr eb =>
      exact Or.inr (by
        rw [ea, eb]
        show Int.ofNat a * -Int.ofNat b = -(Int.ofNat a * Int.ofNat b)
        lib_int)
  | inr ea =>
    cases hb with
    | inl eb =>
      exact Or.inr (by
        rw [ea, eb]
        show -Int.ofNat a * Int.ofNat b = -(Int.ofNat a * Int.ofNat b)
        lib_int)
    | inr eb =>
      exact Or.inl (by
        rw [ea, eb]
        show -Int.ofNat a * -Int.ofNat b = Int.ofNat a * Int.ofNat b
        lib_int)

theorem pm_sq {y : Int} {n : Nat} (hy : PM y n) : y * y = Int.ofNat (n * n) := by
  cases hy with
  | inl e => rw [e] <;> exact rfl
  | inr e =>
    rw [e]
    show -Int.ofNat n * -Int.ofNat n = Int.ofNat n * Int.ofNat n
    lib_int

/-- **A = ±a, B = ±b, y = ±n, A·B = y² ⇒ a·b = n²** -/
theorem pm_nat_sq {A B y : Int} {a b n : Nat} (ha : PM A a) (hb : PM B b) (hy : PM y n) (h : A * B = y * y) :
    a * b = n * n := by
  have hab := pm_mul ha hb
  rw [h, pm_sq hy] at hab
  cases hab with
  | inl e => exact (Int.ofNat.inj e).symm
  | inr e =>
    obtain ⟨e1, e2⟩ := neg_zero e
    rw [e2, e1]

theorem pm_dvd {A : Int} {a p : Nat} (ha : PM A a) (h : p ∣ a) : IDv (Int.ofNat p) A := by
  obtain ⟨c, hc⟩ := h
  cases ha with
  | inl e => exact ⟨Int.ofNat c, by rw [e, hc] <;> exact rfl⟩
  | inr e =>
    exact ⟨-Int.ofNat c, by
      rw [e, hc]
      show -(Int.ofNat p * Int.ofNat c) = Int.ofNat p * -Int.ofNat c
      lib_int⟩

theorem pm_unique {B : Int} {b b' : Nat} (h1 : PM B b) (h2 : PM B b') : b = b' := by
  cases h1 with
  | inl e1 =>
    cases h2 with
    | inl e2 => exact Int.ofNat.inj (e1.symm.trans e2)
    | inr e2 =>
      obtain ⟨x, y⟩ := neg_zero (e1.symm.trans e2)
      rw [x, y]
  | inr e1 =>
    cases h2 with
    | inl e2 =>
      obtain ⟨x, y⟩ := neg_zero (e2.symm.trans e1)
      rw [x, y]
    | inr e2 =>
      have e : -Int.ofNat b = -Int.ofNat b' := e1.symm.trans e2
      have e' : Int.ofNat b = Int.ofNat b' := by
        calc Int.ofNat b = -(-Int.ofNat b) := by lib_int
          _ = -(-Int.ofNat b') := by rw [e]
          _ = Int.ofNat b' := by lib_int
      exact Int.ofNat.inj e'

/-! ## Square split -/

/-- **a·b = n² ⇒ a = g·u², b = g·w²** with g = gcd(a, b) -/
theorem sq_split (a b n : Nat) (h : a * b = n * n) : ∃ g u w : Nat, a = g * (u * u) ∧ b = g * (w * w) := by
  obtain ⟨g, ⟨a1, ha1⟩, ⟨b1, hb1⟩, hgmax, _⟩ := bezout a b
  cases zero_or_pos g with
  | inl hg0 =>
    refine ⟨0, 0, 0, ?_, ?_⟩
    · rw [ha1, hg0]; lib_nat
    · rw [hb1, hg0]; lib_nat
  | inr hg =>
    have hc : ∀ d, d ∣ a1 → d ∣ b1 → d = 1 := fun d ⟨k, hk⟩ ⟨m, hm⟩ => by
      have h1 : g * d ∣ a := ⟨k, by rw [ha1, hk]; lib_nat⟩
      have h2 : g * d ∣ b := ⟨m, by rw [hb1, hm]; lib_nat⟩
      obtain ⟨q, hq⟩ := hgmax (g * d) h1 h2
      have e : 1 * g = (d * q) * g := by rw [show (d * q) * g = g * d * q by lib_nat, ← hq]; lib_nat
      exact dvd_one' ⟨q, nat_cancel hg 1 (d * q) e⟩
    have hgg : g * g ∣ n * n := ⟨a1 * b1, by rw [← h, ha1, hb1]; lib_nat⟩
    obtain ⟨t, ht⟩ := SqDvd.dvd_of_sq_dvd g n hgg
    have hgg0 : 0 < g * g := Nat.mul_pos hg hg
    have e : (a1 * b1) * (g * g) = (t * t) * (g * g) := by
      have h' := h
      rw [ha1, hb1, ht] at h'
      rw [show a1 * b1 * (g * g) = g * a1 * (g * b1) by lib_nat, h']; lib_nat
    have hab := nat_cancel hgg0 _ _ e
    obtain ⟨u, hu⟩ := CoprimeSq.coprime_sq a1 b1 t hc hab
    obtain ⟨w, hw⟩ := CoprimeSq.coprime_sq b1 a1 t (fun d h1 h2 => hc d h2 h1)
      (by rw [show b1 * a1 = a1 * b1 by lib_nat]; exact hab)
    exact ⟨g, u, w, by rw [ha1, hu], by rw [hb1, hw]⟩

/-! ## Residues -/

theorem mod_rel (p : Nat) (hp : 0 < p) (n : Nat) : IDv (Int.ofNat p) (Int.ofNat n - Int.ofNat (n % p)) := by
  have e : Int.ofNat n = Int.ofNat p * Int.ofNat (LibMod.dv p n) + Int.ofNat (n % p) :=
    (congrArg Int.ofNat (ModLink.mod_spec p hp n)).trans rfl
  exact ⟨Int.ofNat (LibMod.dv p n), by rw [e]; lib_int⟩

theorem res_eq (p r r' : Nat) (hr : r < p) (hr' : r' < p) (T : Int)
    (h1 : IDv (Int.ofNat p) (T - Int.ofNat r)) (h2 : IDv (Int.ofNat p) (T - Int.ofNat r')) : r = r' :=
  ResUnique.res_unique p r r' hr hr' (ResUnique.idv_trans _ _ _ _ (idv_symm h1) h2)

theorem sq_rel (p : Nat) (hp : 0 < p) (S : Nat) :
    IDv (Int.ofNat p) (Int.ofNat (S * S) - Int.ofNat ((S % p) * (S % p) % p)) := by
  have e : Int.ofNat S = Int.ofNat p * Int.ofNat (LibMod.dv p S) + Int.ofNat (S % p) :=
    (congrArg Int.ofNat (ModLink.mod_spec p hp S)).trans rfl
  have h1 : IDv (Int.ofNat p) (Int.ofNat (S * S) - Int.ofNat ((S % p) * (S % p))) := by
    refine ⟨Int.ofNat p * Int.ofNat (LibMod.dv p S) * Int.ofNat (LibMod.dv p S)
      + 2 * Int.ofNat (LibMod.dv p S) * Int.ofNat (S % p), ?_⟩
    show Int.ofNat S * Int.ofNat S - Int.ofNat (S % p) * Int.ofNat (S % p) = _
    rw [e]; lib_int
  exact ResUnique.idv_trans _ _ _ _ h1 (mod_rel p hp _)

/-- **T ≡ S² and T ≡ r (mod p), r < p ⇒ isSq p r** -/
theorem isSq_of (p : Nat) (hp : 0 < p) (T : Int) (S r : Nat) (hr : r < p)
    (hS : IDv (Int.ofNat p) (T - Int.ofNat (S * S))) (hT : IDv (Int.ofNat p) (T - Int.ofNat r)) :
    isSq p r = true := by
  have h2 := ResUnique.idv_trans _ _ _ _ hS (sq_rel p hp S)
  have e := res_eq p r ((S % p) * (S % p) % p) hr (Nat.mod_lt _ hp) T hT h2
  have h3 : Nat.beq ((S % p) * (S % p) % p) r = true := by rw [e]; exact LibMod.beq_self _
  exact any_below (fun s => Nat.beq (s * s % p) r) p (S % p) (Nat.mod_lt S hp) h3

/-- **T = ±k·w², k and −k ≡ k·m squares mod p = m + 1 ⇒ T ≡ S² (mod p)** -/
theorem sq_of_pm (p m : Nat) (hm : m + 1 = p) (T : Int) (k w : Nat)
    (h1 : isSq p (k % p) = true) (h2 : isSq p (k * m % p) = true) (hT : PM T (k * (w * w))) :
    ∃ S : Nat, IDv (Int.ofNat p) (T - Int.ofNat (S * S)) := by
  have hp : 0 < p := by rw [← hm]; exact Nat.succ_pos m
  cases hT with
  | inl e =>
    obtain ⟨s, hs⟩ := isSq_ex h1
    have m2 := mod_rel p hp (s * s)
    rw [hs] at m2
    have hk : IDv (Int.ofNat p) (Int.ofNat k - Int.ofNat (s * s)) :=
      ResUnique.idv_trans _ _ _ _ (mod_rel p hp k) (idv_symm m2)
    refine ⟨s * w, ?_⟩
    have e2 : T - Int.ofNat (s * w * (s * w)) = (Int.ofNat k - Int.ofNat (s * s)) * Int.ofNat (w * w) := by
      rw [e]
      show Int.ofNat k * (Int.ofNat w * Int.ofNat w) - Int.ofNat s * Int.ofNat w * (Int.ofNat s * Int.ofNat w)
        = (Int.ofNat k - Int.ofNat s * Int.ofNat s) * (Int.ofNat w * Int.ofNat w)
      lib_int
    rw [e2]
    exact idv_mul hk _
  | inr e =>
    obtain ⟨s, hs⟩ := isSq_ex h2
    have m2 := mod_rel p hp (s * s)
    rw [hs] at m2
    have hk : IDv (Int.ofNat p) (Int.ofNat (k * m) - Int.ofNat (s * s)) :=
      ResUnique.idv_trans _ _ _ _ (mod_rel p hp (k * m)) (idv_symm m2)
    have hpp : IDv (Int.ofNat p) (Int.ofNat p) := ⟨1, by lib_int⟩
    have hk2 := idv_lin hk hpp 1 (-Int.ofNat k)
    refine ⟨s * w, ?_⟩
    have e2 : T - Int.ofNat (s * w * (s * w))
        = (1 * (Int.ofNat (k * m) - Int.ofNat (s * s)) + -Int.ofNat k * Int.ofNat p) * Int.ofNat (w * w) := by
      rw [e, ← hm]
      show -(Int.ofNat k * (Int.ofNat w * Int.ofNat w)) - Int.ofNat s * Int.ofNat w * (Int.ofNat s * Int.ofNat w)
        = (1 * (Int.ofNat k * Int.ofNat m - Int.ofNat s * Int.ofNat s) + -Int.ofNat k * (Int.ofNat m + 1))
          * (Int.ofNat w * Int.ofNat w)
      lib_int
    rw [e2]
    exact idv_mul hk2 _

/-- **Q(α, β, γ)(p·q + x, p·r + z) ≡ (a x² + b x z + c z²) % p** when α + p·kα = a etc. -/
theorem quad_res (p : Nat) (hp : 0 < p) (α β γ ka kb kc : Int) (a b c : Nat)
    (ea : α + Int.ofNat p * ka = Int.ofNat a) (eb : β + Int.ofNat p * kb = Int.ofNat b)
    (ec : γ + Int.ofNat p * kc = Int.ofNat c) (q r : Int) (x z : Nat) :
    IDv (Int.ofNat p) (QuadShift.Q α β γ (Int.ofNat p * q + Int.ofNat x) (Int.ofNat p * r + Int.ofNat z)
      - Int.ofNat ((a * x * x + b * x * z + c * z * z) % p)) := by
  have h1 := QuadShift.quad_cong (Int.ofNat p) α β γ ka kb kc q r (Int.ofNat x) (Int.ofNat z)
  rw [ea, eb, ec] at h1
  have e : QuadShift.Q (Int.ofNat a) (Int.ofNat b) (Int.ofNat c) (Int.ofNat x) (Int.ofNat z)
      = Int.ofNat (a * x * x + b * x * z + c * z * z) := rfl
  rw [e] at h1
  exact ResUnique.idv_trans _ _ _ _ h1 (mod_rel p hp _)

end SqRes

#print axioms SqRes.imp_mp
#print axioms SqRes.or_cases
#print axioms SqRes.any_below_ex
#print axioms SqRes.isSq_ex
#print axioms SqRes.zero_or_pos
#print axioms SqRes.pos_of_dvd
#print axioms SqRes.le_of_dvd'
#print axioms SqRes.dvd_tab
#print axioms SqRes.idv_symm
#print axioms SqRes.idv_mul
#print axioms SqRes.idv_sub_zero
#print axioms SqRes.pm_exists
#print axioms SqRes.nat_add_zero
#print axioms SqRes.neg_zero
#print axioms SqRes.pm_mul
#print axioms SqRes.pm_sq
#print axioms SqRes.pm_nat_sq
#print axioms SqRes.pm_dvd
#print axioms SqRes.pm_unique
#print axioms SqRes.sq_split
#print axioms SqRes.mod_rel
#print axioms SqRes.res_eq
#print axioms SqRes.sq_rel
#print axioms SqRes.isSq_of
#print axioms SqRes.sq_of_pm
#print axioms SqRes.quad_res

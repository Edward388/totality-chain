/-
  lang/CRTZp — T51 / G4 (b1) at all n, tool for C multiplicative: **the Chinese remainder bijection
  ℤ/(pq) ≅ ℤ/p × ℤ/q** for coprime p = m + 1, q = n + 1 (M + 1 = p q), over lang/ZMod's reduction md:
    md_md, md_md'   md_p (md_pq x) = md_p x
    diff_dv, inj    x, y < pq with x ≡ y (mod p) and (mod q) ⇒ x = y
    inv_nat         ∃ B, q B ≡ 1 (mod p)                     (LibGcd.coprime_bezout, sign cases)
    red1, red2      u q B + v p B′ ≡ u (mod p), ≡ v (mod q)
    phi, psi        x ↦ (x mod p, x mod q) and its inverse (u, v) ↦ (u q B + v p B′) mod pq.
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.ZMod
import lang.DivSplit

namespace CRTZp

open FTAChain LibGcd LibInt ZMod DivSplit

variable (m n M : Nat)

theorem md_md (hM : M + 1 = (m + 1) * (n + 1)) (x : Nat) : md m (md M x) = md m x := by
  obtain ⟨k, hk⟩ := md_spec M x
  have e : md M x + k * (M + 1) = md M x + (k * (n + 1)) * (m + 1) := by rw [hM]; lib_nat
  calc md m (md M x) = md m (md M x + (k * (n + 1)) * (m + 1)) := (md_add_mul m _ _).symm
    _ = md m x := by rw [← e, ← hk]

theorem md_md' (hM : M + 1 = (m + 1) * (n + 1)) (x : Nat) : md n (md M x) = md n x := by
  obtain ⟨k, hk⟩ := md_spec M x
  have e : md M x + k * (M + 1) = md M x + (k * (m + 1)) * (n + 1) := by rw [hM]; lib_nat
  calc md n (md M x) = md n (md M x + (k * (m + 1)) * (n + 1)) := (md_add_mul n _ _).symm
    _ = md n x := by rw [← e, ← hk]

theorem diff_dv (x d : Nat) (h : md m (x + d) = md m x) : Dv (m + 1) d := by
  obtain ⟨a, ha⟩ := md_spec m x
  obtain ⟨b, hb⟩ := md_spec m (x + d)
  rw [h] at hb
  have e : a * (m + 1) + d = b * (m + 1) := by
    apply nadd_right_cancel (md m x)
    calc a * (m + 1) + d + md m x = (md m x + a * (m + 1)) + d := by lib_nat
      _ = x + d := by rw [← ha]
      _ = md m x + b * (m + 1) := hb
      _ = b * (m + 1) + md m x := by lib_nat
  exact dv_sub m (a * (m + 1)) d ⟨a, rfl⟩ ⟨b, e⟩

theorem dvd_of_Dv {p d : Nat} (h : Dv p d) : p ∣ d := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [hk]; lib_nat⟩

theorem lt_cancel {d K : Nat} (hd : d < K) (k : Nat) (h : d = K * k) : d = 0 := by
  cases k with
  | zero => exact h
  | succ k =>
    exfalso
    have : K ≤ d := by
      rw [h]
      calc K ≤ K + K * k := le_add' K (K * k)
        _ = K * (k + 1) := by lib_nat
    exact Nat.lt_irrefl d (Nat.lt_of_lt_of_le hd this)

theorem inj (hM : M + 1 = (m + 1) * (n + 1)) (hc : Cop (m + 1) (n + 1)) (x y : Nat) (hx : x < M + 1) (hy : y < M + 1)
    (h1 : md m x = md m y) (h2 : md n x = md n y) : x = y := by
  have key : ∀ x d, x + d < M + 1 → md m (x + d) = md m x → md n (x + d) = md n x → d = 0 := fun x d hxd e1 e2 => by
    have hp := dvd_of_Dv (diff_dv m x d e1)
    have hq := dvd_of_Dv (diff_dv n x d e2)
    obtain ⟨k, hk⟩ := coprime_mul_dvd hc hp hq
    have hd : d < M + 1 := Nat.lt_of_le_of_lt (by rw [Nat.add_comm]; exact le_add' d x) hxd
    rw [hM] at hd
    exact lt_cancel hd k hk
  cases Nat.lt_or_ge x y with
  | inl hlt =>
    obtain ⟨d, hd⟩ := le_dest (Nat.le_of_lt hlt)
    rw [hd] at hy h1 h2
    rw [hd, key x d hy h1.symm h2.symm]
    all_goals rfl
  | inr hge =>
    obtain ⟨d, hd⟩ := le_dest hge
    rw [hd] at hx h1 h2
    rw [hd, key y d hx h1 h2]
    all_goals rfl

/-- **q is invertible modulo p.** -/
theorem inv_nat (hc : Cop (m + 1) (n + 1)) : ∃ B, md m ((n + 1) * B) = md m 1 := by
  obtain ⟨a, b, hab⟩ := coprime_bezout hc
  cases a with
  | ofNat s =>
    cases b with
    | ofNat t =>
      have e : s * (m + 1) + t * (n + 1) = 1 := Int.ofNat.inj hab
      refine ⟨t, ?_⟩
      rw [← md_add_mul m ((n + 1) * t) s, show (n + 1) * t + s * (m + 1) = 1 from
        (show (n + 1) * t + s * (m + 1) = s * (m + 1) + t * (n + 1) by lib_nat).trans e]
    | negSucc t =>
      have hn : Int.negSucc t = -(Int.ofNat (t + 1)) := rfl
      rw [hn] at hab
      have e : s * (m + 1) = 1 + (t + 1) * (n + 1) := Int.ofNat.inj (by
        show Int.ofNat s * Int.ofNat (m + 1) = 1 + Int.ofNat (t + 1) * Int.ofNat (n + 1)
        calc Int.ofNat s * Int.ofNat (m + 1)
            = (Int.ofNat s * Int.ofNat (m + 1) + -Int.ofNat (t + 1) * Int.ofNat (n + 1)) + Int.ofNat (t + 1) * Int.ofNat (n + 1) := by lib_int
          _ = 1 + Int.ofNat (t + 1) * Int.ofNat (n + 1) := by rw [hab])
      refine ⟨(t + 1) * m, ?_⟩
      rw [← md_add_mul m ((n + 1) * ((t + 1) * m)) s,
        show (n + 1) * ((t + 1) * m) + s * (m + 1) = 1 + ((t + 1) * (n + 1)) * (m + 1) by rw [e]; lib_nat,
        md_add_mul]
  | negSucc s =>
    have hn : Int.negSucc s = -(Int.ofNat (s + 1)) := rfl
    rw [hn] at hab
    cases b with
    | ofNat t =>
      have e : t * (n + 1) = 1 + (s + 1) * (m + 1) := Int.ofNat.inj (by
        show Int.ofNat t * Int.ofNat (n + 1) = 1 + Int.ofNat (s + 1) * Int.ofNat (m + 1)
        calc Int.ofNat t * Int.ofNat (n + 1)
            = (-Int.ofNat (s + 1) * Int.ofNat (m + 1) + Int.ofNat t * Int.ofNat (n + 1)) + Int.ofNat (s + 1) * Int.ofNat (m + 1) := by lib_int
          _ = 1 + Int.ofNat (s + 1) * Int.ofNat (m + 1) := by rw [hab])
      refine ⟨t, ?_⟩
      rw [show (n + 1) * t = 1 + (s + 1) * (m + 1) from (show (n + 1) * t = t * (n + 1) by lib_nat).trans e, md_add_mul]
    | negSucc t =>
      have hn' : Int.negSucc t = -(Int.ofNat (t + 1)) := rfl
      rw [hn'] at hab
      exfalso
      have e : (s + 1) * (m + 1) + (t + 1) * (n + 1) + 1 = 0 := Int.ofNat.inj (by
        show Int.ofNat (s + 1) * Int.ofNat (m + 1) + Int.ofNat (t + 1) * Int.ofNat (n + 1) + 1 = 0
        calc Int.ofNat (s + 1) * Int.ofNat (m + 1) + Int.ofNat (t + 1) * Int.ofNat (n + 1) + 1
            = Int.ofNat (s + 1) * Int.ofNat (m + 1) + Int.ofNat (t + 1) * Int.ofNat (n + 1)
              + (-Int.ofNat (s + 1) * Int.ofNat (m + 1) + -Int.ofNat (t + 1) * Int.ofNat (n + 1)) := by rw [hab]
          _ = 0 := by lib_int)
      exact Nat.noConfusion e

variable (B B' : Nat)

theorem red1 (hB : md m ((n + 1) * B) = md m 1) (u v : Nat) : md m (u * ((n + 1) * B) + v * ((m + 1) * B')) = md m u := by
  have z : md m (v * ((m + 1) * B')) = 0 := dv_md_zero m _ ⟨v * B', by lib_nat⟩
  rw [md_add2, z, Nat.add_zero, md_idem, md_mul2, hB, ← md_mul2, Nat.mul_one]

theorem red2 (hB' : md n ((m + 1) * B') = md n 1) (u v : Nat) : md n (u * ((n + 1) * B) + v * ((m + 1) * B')) = md n v := by
  have z : md n (u * ((n + 1) * B)) = 0 := dv_md_zero n _ ⟨u * B, by lib_nat⟩
  rw [md_add2, z, Nat.zero_add, md_idem, md_mul2, hB', ← md_mul2, Nat.mul_one]

def phi (x : Zp M) : Zp m × Zp n := (mk m x.val, mk n x.val)

def psi (w : Zp m × Zp n) : Zp M := mk M (w.1.val * ((n + 1) * B) + w.2.val * ((m + 1) * B'))

theorem phi_psi (hM : M + 1 = (m + 1) * (n + 1)) (hB : md m ((n + 1) * B) = md m 1) (hB' : md n ((m + 1) * B') = md n 1)
    (w : Zp m × Zp n) : phi m n M (psi m n M B B' w) = w := by
  apply Prod.ext
  · apply Subtype.ext
    show md m (md M (w.1.val * ((n + 1) * B) + w.2.val * ((m + 1) * B'))) = w.1.val
    rw [md_md m n M hM, red1 m n B B' hB, md_small m _ w.1.property]
  · apply Subtype.ext
    show md n (md M (w.1.val * ((n + 1) * B) + w.2.val * ((m + 1) * B'))) = w.2.val
    rw [md_md' m n M hM, red2 m n B B' hB', md_small n _ w.2.property]

theorem psi_phi (hM : M + 1 = (m + 1) * (n + 1)) (hB : md m ((n + 1) * B) = md m 1) (hB' : md n ((m + 1) * B') = md n 1)
    (hc : Cop (m + 1) (n + 1)) (x : Zp M) : psi m n M B B' (phi m n M x) = x := by
  apply Subtype.ext
  show md M (md m x.val * ((n + 1) * B) + md n x.val * ((m + 1) * B')) = x.val
  apply inj m n M hM hc _ _ (md_lt M _) x.property
  · rw [md_md m n M hM, red1 m n B B' hB, md_idem]
  · rw [md_md' m n M hM, red2 m n B B' hB', md_idem]

end CRTZp

#print axioms CRTZp.md_md
#print axioms CRTZp.md_md'
#print axioms CRTZp.diff_dv
#print axioms CRTZp.dvd_of_Dv
#print axioms CRTZp.lt_cancel
#print axioms CRTZp.inj
#print axioms CRTZp.inv_nat
#print axioms CRTZp.red1
#print axioms CRTZp.red2
#print axioms CRTZp.phi
#print axioms CRTZp.psi
#print axioms CRTZp.phi_psi
#print axioms CRTZp.psi_phi

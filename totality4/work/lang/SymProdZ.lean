/-
  lang/SymProdZ — T49 (general ℓ, symbol form): **the P_c symbols read at the Teichmüller root**.
  ℓ = m + 3 prime, z of exact order ℓ in a commutative ring (z = g^((p−1)/ℓ) in 𝔽_p), s = q^((p−1)/ℓ) = z^j.
  The symbol of q at P_c (where ζ ↦ z^c) is ζ^(k_c) with (z^c)^(k_c) = s. Then
    exp_eq      z^a = z^b ⇒ a ≡ b (mod ℓ)                         (order ℓ, no division)
    pw_pw       (z^a)^b = z^(a·b)
    sym_prod_z  for every w with w^ℓ = 1:  w^(Σ_c k_c v_c) = w^j,   v_c + c + 1 = ℓ
  i.e. Π_c (q/P_c)^(v_(P_c)(A)) = (q/P_1) (lang/SymProdW, lang/ValC5 for v_c = v_(P_c)(A)).
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SymProdW
import lang.OrdMul

namespace SymProdZ

open FTAChain ZMod YMChain FiniteRecChain

variable (m : Nat)

theorem le_ex {a b : Nat} (h : a ≤ b) : ∃ d, a + d = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

theorem pw_pw {R : Type} (Rg : DetChain.CRing R) (x : R) (a : Nat) :
    ∀ b, Frobenius.pw Rg (Frobenius.pw Rg x a) b = Frobenius.pw Rg x (a * b)
  | 0 => rfl
  | b + 1 => by
    show Rg.mul (Frobenius.pw Rg (Frobenius.pw Rg x a) b) (Frobenius.pw Rg x a) = Frobenius.pw Rg x (a * b + a)
    rw [pw_pw Rg x a b, SymProdW.pw_add]

/-- equal powers below the order are equal exponents. -/
theorem small_eq {R : Type} (Rg : DetChain.CRing R) (z : R) (hz : OrdMul.Ord Rg z (m + 1 + 1 + 1))
    (r1 r2 : Nat) (h2 : r2 < m + 1 + 1 + 1) (hle : r1 ≤ r2)
    (he : Frobenius.pw Rg z r1 = Frobenius.pw Rg z r2) : r1 = r2 := by
  obtain ⟨d, hd⟩ := le_ex hle
  have hdle : d ≤ r2 := by rw [← hd]; exact Nat.le_add_left d r1
  have hdl : d < m + 1 + 1 + 1 := Nat.lt_of_le_of_lt hdle h2
  have hL : Frobenius.pw Rg z (r1 * (m + 1 + 1 + 1)) = Rg.one := SymProdW.pw_mulE Rg z _ hz.1 r1
  have hsplit : r1 * (m + 1 + 1 + 1) = r1 * (m + 1 + 1) + r1 := by lib_nat
  rw [hsplit, SymProdW.pw_add] at hL
  have hx : Frobenius.pw Rg z r1 = Rg.mul (Frobenius.pw Rg z r1) (Frobenius.pw Rg z d) := by
    rw [← SymProdW.pw_add, hd]; exact he
  have h1 : Frobenius.pw Rg z d = Rg.one :=
    calc Frobenius.pw Rg z d
        = Rg.mul (Rg.mul (Frobenius.pw Rg z (r1 * (m + 1 + 1))) (Frobenius.pw Rg z r1)) (Frobenius.pw Rg z d) := by
          rw [hL, Rg.one_mul]
      _ = Rg.mul (Frobenius.pw Rg z (r1 * (m + 1 + 1)))
            (Rg.mul (Frobenius.pw Rg z r1) (Frobenius.pw Rg z d)) := Rg.mul_assoc _ _ _
      _ = Rg.mul (Frobenius.pw Rg z (r1 * (m + 1 + 1))) (Frobenius.pw Rg z r1) := by rw [← hx]
      _ = Rg.one := hL
  obtain ⟨t, ht⟩ := hz.2 d h1
  cases t with
  | zero =>
    have : d = 0 := by rw [ht]; lib_nat
    calc r1 = r1 + 0 := rfl
      _ = r1 + d := by rw [this]
      _ = r2 := hd
  | succ t =>
    have hge : m + 1 + 1 + 1 ≤ d := by
      rw [ht]
      have e : (m + 1 + 1 + 1) * (t + 1) = (m + 1 + 1 + 1) * t + (m + 1 + 1 + 1) := by lib_nat
      rw [e]; exact Nat.le_add_left _ _
    exact absurd (Nat.lt_of_lt_of_le hdl hge) (Nat.lt_irrefl _)

/-- **z^a = z^b ⇒ a ≡ b (mod ℓ)** for z of exact order ℓ. -/
theorem exp_eq {R : Type} (Rg : DetChain.CRing R) (z : R) (hz : OrdMul.Ord Rg z (m + 1 + 1 + 1)) (a b : Nat)
    (he : Frobenius.pw Rg z a = Frobenius.pw Rg z b) : md (m + 1 + 1) a = md (m + 1 + 1) b := by
  have h' : Frobenius.pw Rg z (md (m + 1 + 1) a) = Frobenius.pw Rg z (md (m + 1 + 1) b) := by
    rw [← SymProdW.pw_md m Rg z hz.1 a, ← SymProdW.pw_md m Rg z hz.1 b]; exact he
  cases Nat.lt_or_ge (md (m + 1 + 1) a) (md (m + 1 + 1) b) with
  | inl hlt => exact small_eq m Rg z hz _ _ (md_lt (m + 1 + 1) b) (Nat.le_of_lt hlt) h'
  | inr hge => exact (small_eq m Rg z hz _ _ (md_lt (m + 1 + 1) a) hge h'.symm).symm

/-- **Π_c (q/P_c)^(v_(P_c)(A)) = (q/P_1)**: if (z^c)^(k_c) = s = z^j for 1 ≤ c ≤ ℓ − 1 and v_c + c + 1 = ℓ,
  then w^(Σ_c k_c v_c) = w^j for every w with w^ℓ = 1. -/
theorem sym_prod_z (hpr : ∀ d, Dv d (m + 1 + 1 + 1) → d = 1 ∨ d = m + 1 + 1 + 1)
    {R : Type} (Rg : DetChain.CRing R) (z s : R) (hz : OrdMul.Ord Rg z (m + 1 + 1 + 1)) (j : Nat)
    (hj : Frobenius.pw Rg z j = s) (k v : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → Frobenius.pw Rg (Frobenius.pw Rg z c) (k c) = s)
    (hv : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → v c + c + 1 = m + 1 + 1 + 1)
    {E : Type} (Eg : DetChain.CRing E) (w : E) (hw : Frobenius.pw Eg w (m + 1 + 1 + 1) = Eg.one) :
    Frobenius.pw Eg w (SymProdW.T k v (m + 1 + 1)) = Frobenius.pw Eg w j :=
  SymProdW.sym_root m hpr k v j
    (fun c h1 h2 => exp_eq m Rg z hz _ _ (by rw [← pw_pw, hk c h1 h2, hj])) hv Eg w hw

end SymProdZ

#print axioms SymProdZ.le_ex
#print axioms SymProdZ.pw_pw
#print axioms SymProdZ.small_eq
#print axioms SymProdZ.exp_eq
#print axioms SymProdZ.sym_prod_z

/-
  lang/SymProdW — T49 (general ℓ, symbol form): **Π_c (q/P_c)^(v_c) = (q/P_1)** with natural-number exponents.
  ℓ = m + 3 prime. Exponents k_c ∈ ℕ (c = 1, …, ℓ − 1) with c·k_c ≡ j (mod ℓ) and Stickelberger weights
  v_c + c + 1 = ℓ (v_c = v_(P_c)(A), lang/ValC5). T n = Σ_(c=1..n) k_c v_c.
    sum_allZ     Σ_(x ∈ allZ (n+1)) K_x (−1 − x) = mk (T n)       (K_x = mk k_(x.val), K_0 = 0)
    exp_nat      T (ℓ − 1) ≡ j (mod ℓ)                            (lang/SymProd.sym_exp)
    sym_root     w^ℓ = 1 in any commutative ring ⇒ w^(T (ℓ − 1)) = w^j,
                 i.e. Π_c (w^(k_c))^(v_c) = w^j
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SymProd
import lib.Semi

namespace SymProdW

open FTAChain ZMod YMChain FiniteRecChain

variable (m : Nat)

/-- T n = Σ_(c = 1..n) k_c·v_c. -/
def T (k v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => T k v n + k (n + 1) * v (n + 1)

def K (k : Nat → Nat) (x : Zp (m + 1 + 1)) : Zp (m + 1 + 1) :=
  if x.val = 0 then (ring (m + 1 + 1)).zero else mk (m + 1 + 1) (k x.val)

theorem mk_add (a b : Nat) : (ring (m + 1 + 1)).add (mk (m + 1 + 1) a) (mk (m + 1 + 1) b) = mk (m + 1 + 1) (a + b) :=
  Subtype.ext (by
    show md (m + 1 + 1) (md (m + 1 + 1) a + md (m + 1 + 1) b) = md (m + 1 + 1) (a + b)
    rw [← md_add2])

theorem mk_mul (a b : Nat) : (ring (m + 1 + 1)).mul (mk (m + 1 + 1) a) (mk (m + 1 + 1) b) = mk (m + 1 + 1) (a * b) :=
  Subtype.ext (by
    show md (m + 1 + 1) (md (m + 1 + 1) a * md (m + 1 + 1) b) = md (m + 1 + 1) (a * b)
    rw [← md_mul2])

theorem K_zero (k : Nat → Nat) : K m k (ring (m + 1 + 1)).zero = (ring (m + 1 + 1)).zero := by
  show (if (mk (m + 1 + 1) 0).val = 0 then (ring (m + 1 + 1)).zero else mk (m + 1 + 1) (k (mk (m + 1 + 1) 0).val))
    = (ring (m + 1 + 1)).zero
  exact ZMod.ite_t _ _ (rfl : (mk (m + 1 + 1) 0).val = 0)

theorem K_mk (k : Nat → Nat) (c : Nat) (h1 : 1 ≤ c) (h2 : c < m + 1 + 1 + 1) :
    K m k (mk (m + 1 + 1) c) = mk (m + 1 + 1) (k c) := by
  have hv : (mk (m + 1 + 1) c).val = c := md_small (m + 1 + 1) c h2
  show (if (mk (m + 1 + 1) c).val = 0 then (ring (m + 1 + 1)).zero else mk (m + 1 + 1) (k (mk (m + 1 + 1) c).val))
    = mk (m + 1 + 1) (k c)
  rw [hv]
  exact ZMod.ite_f _ _ (fun e => by rw [e] at h1; exact Nat.not_succ_le_zero 0 h1)

/-- the summand of SymProd.sym_exp. -/
def F (k : Nat → Nat) (x : Zp (m + 1 + 1)) : Zp (m + 1 + 1) :=
  (ring (m + 1 + 1)).mul (K m k x)
    ((ring (m + 1 + 1)).add ((ring (m + 1 + 1)).neg (ring (m + 1 + 1)).one) ((ring (m + 1 + 1)).neg x))

theorem sum_allZ (k v : Nat → Nat) (hv : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → v c + c + 1 = m + 1 + 1 + 1) :
    ∀ n, n < m + 1 + 1 + 1 →
      sumK (ring (m + 1 + 1)) (F m k) (CMInert.allZ (m + 1 + 1) (n + 1)) = mk (m + 1 + 1) (T k v n)
  | 0, _ => by
    show (ring (m + 1 + 1)).add (F m k (mk (m + 1 + 1) 0)) (ring (m + 1 + 1)).zero = mk (m + 1 + 1) 0
    show (ring (m + 1 + 1)).add ((ring (m + 1 + 1)).mul (K m k (ring (m + 1 + 1)).zero)
      ((ring (m + 1 + 1)).add ((ring (m + 1 + 1)).neg (ring (m + 1 + 1)).one)
        ((ring (m + 1 + 1)).neg (ring (m + 1 + 1)).zero))) (ring (m + 1 + 1)).zero = (ring (m + 1 + 1)).zero
    rw [K_zero]
    lib_ring
  | n + 1, h => by
    have h' : n < m + 1 + 1 + 1 := Nat.lt_trans (Nat.lt_succ_self n) h
    have ih := sum_allZ k v hv n h'
    show sumK (ring (m + 1 + 1)) (F m k) (CMInert.allZ (m + 1 + 1) (n + 1) ++ [mk (m + 1 + 1) (n + 1)])
      = mk (m + 1 + 1) (T k v n + k (n + 1) * v (n + 1))
    rw [CMInert.sumK_app', ih]
    show (ring (m + 1 + 1)).add (mk (m + 1 + 1) (T k v n))
      ((ring (m + 1 + 1)).add (F m k (mk (m + 1 + 1) (n + 1))) (ring (m + 1 + 1)).zero)
      = mk (m + 1 + 1) (T k v n + k (n + 1) * v (n + 1))
    have hF : F m k (mk (m + 1 + 1) (n + 1)) = mk (m + 1 + 1) (k (n + 1) * v (n + 1)) := by
      show (ring (m + 1 + 1)).mul (K m k (mk (m + 1 + 1) (n + 1)))
        ((ring (m + 1 + 1)).add ((ring (m + 1 + 1)).neg (ring (m + 1 + 1)).one)
          ((ring (m + 1 + 1)).neg (mk (m + 1 + 1) (n + 1)))) = mk (m + 1 + 1) (k (n + 1) * v (n + 1))
      rw [K_mk m k (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) h,
        ← SymProd.weight m (v (n + 1)) (n + 1) (hv (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) h), mk_mul]
    rw [hF, ← mk_add m]
    lib_ring

/-- **T (ℓ − 1) ≡ j (mod ℓ)**: the Stickelberger-weighted exponent sum of the P_c symbols. -/
theorem exp_nat (hpr : ∀ d, Dv d (m + 1 + 1 + 1) → d = 1 ∨ d = m + 1 + 1 + 1) (k v : Nat → Nat) (j : Nat)
    (hk : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → md (m + 1 + 1) (c * k c) = md (m + 1 + 1) j)
    (hv : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → v c + c + 1 = m + 1 + 1 + 1) :
    md (m + 1 + 1) (T k v (m + 1 + 1)) = md (m + 1 + 1) j := by
  have hK : ∀ x, x ≠ (ring (m + 1 + 1)).zero → (ring (m + 1 + 1)).mul x (K m k x) = mk (m + 1 + 1) j := by
    intro x hx
    have hx1 : 1 ≤ x.val := by
      cases hxv : x.val with
      | zero => exact absurd (Subtype.ext (by rw [hxv]; rfl)) hx
      | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
    have hmk : mk (m + 1 + 1) x.val = x := mk_val (m + 1 + 1) x
    calc (ring (m + 1 + 1)).mul x (K m k x)
        = (ring (m + 1 + 1)).mul (mk (m + 1 + 1) x.val) (K m k (mk (m + 1 + 1) x.val)) := by rw [hmk]
      _ = mk (m + 1 + 1) (x.val * k x.val) := by rw [K_mk m k x.val hx1 x.property, mk_mul]
      _ = mk (m + 1 + 1) j := Subtype.ext (hk x.val hx1 x.property)
  have hs := SymProd.sym_exp m hpr (mk (m + 1 + 1) j) (K m k) hK (K_zero m k)
  have ha := sum_allZ m k v hv (m + 1 + 1) (Nat.lt_succ_self _)
  have he : mk (m + 1 + 1) (T k v (m + 1 + 1)) = mk (m + 1 + 1) j := by
    rw [← ha]; exact hs
  exact congrArg Subtype.val he

theorem pw_add {R : Type} (Rg : DetChain.CRing R) (x : R) (a : Nat) :
    ∀ b, Frobenius.pw Rg x (a + b) = Rg.mul (Frobenius.pw Rg x a) (Frobenius.pw Rg x b)
  | 0 => by show Frobenius.pw Rg x a = Rg.mul (Frobenius.pw Rg x a) Rg.one; rw [Rg.mul_comm, Rg.one_mul]
  | b + 1 => by
    show Rg.mul (Frobenius.pw Rg x (a + b)) x = Rg.mul (Frobenius.pw Rg x a) (Rg.mul (Frobenius.pw Rg x b) x)
    rw [pw_add Rg x a b, Rg.mul_assoc]

theorem pw_mulE {R : Type} (Rg : DetChain.CRing R) (x : R) (L : Nat) (hL : Frobenius.pw Rg x L = Rg.one) :
    ∀ q, Frobenius.pw Rg x (q * L) = Rg.one
  | 0 => by
    have e : 0 * L = 0 := by lib_nat
    rw [e]; rfl
  | q + 1 => by
    have e : (q + 1) * L = q * L + L := by lib_nat
    rw [e, pw_add, pw_mulE Rg x L hL q, hL, Rg.one_mul]

/-- w^ℓ = 1 ⇒ w^a = w^(a mod ℓ). -/
theorem pw_md {R : Type} (Rg : DetChain.CRing R) (x : R) (hL : Frobenius.pw Rg x (m + 1 + 1 + 1) = Rg.one) (a : Nat) :
    Frobenius.pw Rg x a = Frobenius.pw Rg x (md (m + 1 + 1) a) := by
  obtain ⟨q, hq⟩ := md_spec (m + 1 + 1) a
  calc Frobenius.pw Rg x a = Frobenius.pw Rg x (md (m + 1 + 1) a + q * (m + 1 + 1 + 1)) := by rw [← hq]
    _ = Frobenius.pw Rg x (md (m + 1 + 1) a) := by rw [pw_add, pw_mulE Rg x _ hL q, Rg.mul_comm, Rg.one_mul]

/-- **Π_c (q/P_c)^(v_(P_c)(A)) = (q/P_1)**: for any w with w^ℓ = 1, w^(Σ_c k_c v_c) = w^j. -/
theorem sym_root (hpr : ∀ d, Dv d (m + 1 + 1 + 1) → d = 1 ∨ d = m + 1 + 1 + 1) (k v : Nat → Nat) (j : Nat)
    (hk : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → md (m + 1 + 1) (c * k c) = md (m + 1 + 1) j)
    (hv : ∀ c, 1 ≤ c → c < m + 1 + 1 + 1 → v c + c + 1 = m + 1 + 1 + 1)
    {R : Type} (Rg : DetChain.CRing R) (w : R) (hw : Frobenius.pw Rg w (m + 1 + 1 + 1) = Rg.one) :
    Frobenius.pw Rg w (T k v (m + 1 + 1)) = Frobenius.pw Rg w j := by
  rw [pw_md m Rg w hw, exp_nat m hpr k v j hk hv, ← pw_md m Rg w hw]

end SymProdW

#print axioms SymProdW.mk_add
#print axioms SymProdW.mk_mul
#print axioms SymProdW.K_zero
#print axioms SymProdW.K_mk
#print axioms SymProdW.sum_allZ
#print axioms SymProdW.exp_nat
#print axioms SymProdW.pw_add
#print axioms SymProdW.pw_mulE
#print axioms SymProdW.pw_md
#print axioms SymProdW.sym_root

/-
  lib/FactorStrict.lean — T46 shared library (G2398–G2401, for agent1 T48 (unique factorization, normalized products)):
  factorization into irreducible atoms in O = ℤ[θ] (θ² = θ − K) for all six class-number-one K (d = 7, 11, 19, 43, 67, 163).
    dec_sqrt       1 < q ⇒ (∃ s, q ∣ s² + D) ∨ ¬ (∃ s, q ∣ s² + D)     (finite check s < q, no classical logic)
    Inert, Dich    q inert: q ∣ N(u, v) ⇒ q ∣ u ∧ q ∣ v;  Dich K: every prime q has an element of norm q or is inert
    dich_odd       class number one: odd primes satisfy the dichotomy
    factor_strict  Dich K ⇒ every β with N β = n + 1 is ± a product of atoms: elements of prime norm or inert (q, 0)
    factorS7 … factorS163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FactorO

namespace LibFactorStrict
open LibInt LibGcd LibNormPiA LibNormCS LibNormClassify LibPiDvd LibPowCover LibInertDvd LibSqrtOfRep LibRepRed
  LibPeel LibFactorO

/-- search over r < B. -/
theorem search {q : Nat} (h1 : 1 < q) (D : Int) : ∀ B : Nat,
    (∃ r : Nat, r < B ∧ IDv (q : Int) ((r : Int) * (r : Int) + D)) ∨ (∀ r : Nat, r < B → ¬ IDv (q : Int) ((r : Int) * (r : Int) + D))
  | 0 => Or.inr (fun r hr => absurd hr (Nat.not_succ_le_zero r))
  | B + 1 => by
    cases search h1 D B with
    | inl h => obtain ⟨r, hr, hd⟩ := h; exact Or.inl ⟨r, Nat.le_trans hr (Nat.le_succ B), hd⟩
    | inr h =>
      cases idv_dec h1 ((B : Int) * (B : Int) + D) with
      | inl hd => exact Or.inl ⟨B, Nat.lt_succ_self B, hd⟩
      | inr hd =>
        refine Or.inr (fun r hr => ?_)
        cases Nat.decEq r B with
        | isTrue e => rw [e]; exact hd
        | isFalse ne =>
          have : r < B := by
            cases Nat.lt_or_ge r B with
            | inl l => exact l
            | inr g => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ hr) g) ne
          exact h r this

/-- **Is D a negative square mod q?** — decided by the residues 0, …, q − 1. -/
theorem dec_sqrt {q : Nat} (h1 : 1 < q) (D : Int) :
    (∃ s : Int, IDv (q : Int) (s * s + D)) ∨ ¬ (∃ s : Int, IDv (q : Int) (s * s + D)) := by
  obtain ⟨e, he⟩ : ∃ e, q = e + 1 := ⟨q - 1, by
    cases q with
    | zero => exact absurd h1 (by decide)
    | succ q => rfl⟩
  cases search h1 D q with
  | inl h => obtain ⟨r, _, hd⟩ := h; exact Or.inl ⟨(r : Int), hd⟩
  | inr h =>
    refine Or.inr (fun ⟨s, hs⟩ => ?_)
    obtain ⟨r, t, hr, hst⟩ := divZ e s
    rw [← he] at hst
    apply h r (by rw [he]; exact Nat.lt_succ_of_le hr)
    obtain ⟨c, hc⟩ := hs
    refine ⟨c - (2 * (r : Int) * t + (q : Int) * (t * t)), ?_⟩
    have e1 : (r : Int) * (r : Int) + D = (s * s + D) - (q : Int) * (2 * (r : Int) * t + (q : Int) * (t * t)) := by
      rw [hst]; lib_int
    rw [e1, hc]; lib_int

def Inert (K : Int) (q : Nat) : Prop := ∀ u v : Int, IDv (q : Int) (N K u v) → IDv (q : Int) u ∧ IDv (q : Int) v

def Dich (K : Int) : Prop := ∀ q : Nat, LibPrimePow.Prime q → (∃ π : Int × Int, Nm K π = (q : Int)) ∨ Inert K q

/-- **Class number one: split or inert** (odd primes). -/
theorem dich_odd {k : Nat} (hOne : LibRepClassOne.One (k + 1)) {q : Nat} (hq : LibPrimePow.Prime q) (h2 : q ≠ 2) :
    (∃ π : Int × Int, Nm ((k + 2 : Nat) : Int) π = (q : Int)) ∨ Inert ((k + 2 : Nat) : Int) q := by
  cases dec_sqrt hq.1 (4 * ((k + 2 : Nat) : Int) - 1) with
  | inl h =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨x, y, hxy⟩ := LibRootFromSqrt.rep_of_sqrt hOne hq.2 hq.1 h2 s hs
    exact Or.inl ⟨(x, y), (f_eq (k + 1) x y).symm.trans hxy⟩
  | inr h => exact Or.inr (fun u v hd => inert_dvd hq.2 hq.1 _ u v h hd)

def AtomS (K : Int) (a : Int × Int) : Prop :=
  ∃ q : Nat, LibPrimePow.Prime q ∧ (Nm K a = (q : Int) ∨ (a = ((q : Int), 0) ∧ Inert K q))

def FactoredS (K : Int) (β : Int × Int) : Prop :=
  ∃ L : List (Int × Int), (∀ g, g ∈ L → AtomS K g) ∧ (β = prodL K L ∨ β = neg (prodL K L))

theorem consS (K : Int) (a γ β : Int × Int) (ha : AtomS K a) (e : β = mul K a γ) (hγ : FactoredS K γ) : FactoredS K β := by
  obtain ⟨L, hL, hγ⟩ := hγ
  refine ⟨a :: L, fun g hg => ?_, ?_⟩
  · cases hg with
    | head => exact ha
    | tail _ h => exact hL g h
  · cases hγ with
    | inl h => exact Or.inl (by rw [e, h]; rfl)
    | inr h => exact Or.inr (by rw [e, h, mul_neg]; rfl)

/-- **Factorization into irreducible atoms**, given the split/inert dichotomy. -/
theorem factor_strict (k : Nat) (hD : Dich ((k + 2 : Nat) : Int)) :
    ∀ (F n : Nat) (β : Int × Int), n ≤ F → Nm ((k + 2 : Nat) : Int) β = ((n + 1 : Nat) : Int) →
      FactoredS ((k + 2 : Nat) : Int) β
  | _, 0, (u, v), _, h => by
    obtain ⟨hv, hu⟩ := LibUnitGen.unit_gen k u v h
    refine ⟨[], (fun g hg => by cases hg), ?_⟩
    cases hu with
    | inl e => exact Or.inl (by rw [e, hv]; rfl)
    | inr e => exact Or.inr (by rw [e, hv]; show ((-1, 0) : Int × Int) = (-1, -0); exact pair_eq rfl (by lib_int))
  | 0, n + 1, _, hF, _ => absurd hF (Nat.not_succ_le_zero n)
  | F + 1, n + 1, (u, v), hF, h => by
    have hn : n ≤ F := Nat.le_of_succ_le_succ hF
    have hN : N ((k + 2 : Nat) : Int) u v = ((n + 2 : Nat) : Int) := h
    obtain ⟨q, hq, hqd⟩ := LibPrimePow.exists_prime_dvd (n + 2) (n + 2) (Nat.le_refl _)
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
    obtain ⟨e, he⟩ := hqd
    have recS : ∀ (a : Int × Int) (g1 g2 : Int) (r : Nat), 2 ≤ r → AtomS ((k + 2 : Nat) : Int) a →
        ((u, v) : Int × Int) = mul ((k + 2 : Nat) : Int) a (g1, g2) →
        N ((k + 2 : Nat) : Int) u v = (r : Int) * N ((k + 2 : Nat) : Int) g1 g2 →
        FactoredS ((k + 2 : Nat) : Int) (u, v) := fun a g1 g2 r hr ha eβ eN => by
      obtain ⟨c, hc⟩ := nonneg_N k g1 g2
      rw [hc, hN] at eN
      obtain ⟨m, hm, hmn⟩ := shrink r c n hr (Int.ofNat.inj eN).symm
      rw [hm] at hc
      exact consS _ a (g1, g2) (u, v) ha eβ (factor_strict k hD F m (g1, g2) (Nat.le_trans hmn hn) hc)
    cases hD q hq with
    | inr hin =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hin u v ⟨(e : Int), by rw [hN, he]; rfl⟩
      refine recS ((q : Int), 0) a b (q * q) (Nat.le_trans hq.1 (sq_ge q)) ⟨q, hq, Or.inr ⟨rfl, hin⟩⟩ ?_ ?_
      · rw [ha, hb]; exact scal_eq _ (q : Int) a b
      · rw [ha, hb, norm_scal]; rfl
    | inl hsp =>
      obtain ⟨π, hπ⟩ := hsp
      obtain ⟨⟨g1, g2⟩, hγ, _⟩ := prime_div hq.2 hq.1 _ π hπ (u, v) (e : Int) (by show N _ u v = _; rw [hN, he]; rfl)
      have hcj : Nm ((k + 2 : Nat) : Int) (cj π) = (q : Int) := by
        rw [← hπ]; show N _ (π.1 + π.2) (-π.2) = N _ π.1 π.2; unfold N; lib_int
      have eN : ∀ a : Int × Int, Nm ((k + 2 : Nat) : Int) a = (q : Int) →
          ((u, v) : Int × Int) = mul ((k + 2 : Nat) : Int) a (g1, g2) →
          N ((k + 2 : Nat) : Int) u v = (q : Int) * N ((k + 2 : Nat) : Int) g1 g2 := fun a ha eβ => by
        have := norm_mul' ((k + 2 : Nat) : Int) a (g1, g2)
        rw [← eβ, ha] at this; exact this
      cases hγ with
      | inl eβ => exact recS π g1 g2 q hq.1 ⟨q, hq, Or.inl hπ⟩ eβ (eN π hπ eβ)
      | inr eβ => exact recS (cj π) g1 g2 q hq.1 ⟨q, hq, Or.inl hcj⟩ eβ (eN (cj π) hcj eβ)

/-- the dichotomy for K odd (2 inert) and K = 2 (2 = N(0, 1)). -/
theorem dich_Kodd (j : Nat) (hOne : LibRepClassOne.One (2 * j + 1 + 1)) : Dich ((2 * j + 1 + 2 : Nat) : Int) := fun q hq => by
  cases Nat.decEq q 2 with
  | isTrue e => subst e; exact Or.inr (fun u v hd => two_inert j u v hd)
  | isFalse ne => exact dich_odd hOne hq ne

theorem dich7 : Dich ((0 + 2 : Nat) : Int) := fun q hq => by
  cases Nat.decEq q 2 with
  | isTrue e => subst e; exact Or.inl ⟨(0, 1), by show N 2 0 1 = 2; unfold N; lib_int⟩
  | isFalse ne => exact dich_odd LibRepClassOne.rep7 hq ne

theorem factorS7 (n : Nat) (β : Int × Int) (h : Nm 2 β = ((n + 1 : Nat) : Int)) : FactoredS 2 β :=
  factor_strict 0 dich7 n n β (Nat.le_refl n) h
theorem factorS11 (n : Nat) (β : Int × Int) (h : Nm 3 β = ((n + 1 : Nat) : Int)) : FactoredS 3 β :=
  factor_strict 1 (dich_Kodd 0 LibRepClassOne.rep11) n n β (Nat.le_refl n) h
theorem factorS19 (n : Nat) (β : Int × Int) (h : Nm 5 β = ((n + 1 : Nat) : Int)) : FactoredS 5 β :=
  factor_strict 3 (dich_Kodd 1 LibRepClassOne.rep19) n n β (Nat.le_refl n) h
theorem factorS43 (n : Nat) (β : Int × Int) (h : Nm 11 β = ((n + 1 : Nat) : Int)) : FactoredS 11 β :=
  factor_strict 9 (dich_Kodd 4 LibRepClassOne.rep43) n n β (Nat.le_refl n) h
theorem factorS67 (n : Nat) (β : Int × Int) (h : Nm 17 β = ((n + 1 : Nat) : Int)) : FactoredS 17 β :=
  factor_strict 15 (dich_Kodd 7 LibRepClassOne.rep67) n n β (Nat.le_refl n) h
theorem factorS163 (n : Nat) (β : Int × Int) (h : Nm 41 β = ((n + 1 : Nat) : Int)) : FactoredS 41 β :=
  factor_strict 39 (dich_Kodd 19 LibRepClassOne.rep163) n n β (Nat.le_refl n) h

end LibFactorStrict

#print axioms LibFactorStrict.search
#print axioms LibFactorStrict.dec_sqrt
#print axioms LibFactorStrict.dich_odd
#print axioms LibFactorStrict.factor_strict
#print axioms LibFactorStrict.dich_Kodd
#print axioms LibFactorStrict.dich7
#print axioms LibFactorStrict.factorS7
#print axioms LibFactorStrict.factorS163

#print axioms LibFactorStrict.consS
#print axioms LibFactorStrict.factorS11
#print axioms LibFactorStrict.factorS19
#print axioms LibFactorStrict.factorS43
#print axioms LibFactorStrict.factorS67

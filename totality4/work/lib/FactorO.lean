/-
  lib/FactorO.lean — T46 shared library (G2393–G2395, for agent1 T48 (unique factorization, normalized products)):
  existence of factorizations in O = ℤ[θ] (θ² = θ − K) for class number one with K odd (d = 11, 19, 43, 67, 163).
    split_elem   class number one, p odd prime, p ∣ N(β), p ∤ y ⇒ ∃ π, N π = p ∧ (β = πγ ∨ β = π̄γ), N γ = N β / p
    two_inert    K = 2j + 3:  2 ∣ N(x, y) ⇒ 2 ∣ x ∧ 2 ∣ y
    nonneg_N     N(x, y) is a natural number (K ≥ 2)
    shrink       q ≥ 2, q·c = n + 2 ⇒ c = m + 1 with m ≤ n
    factor       every β with N(β) = n + 1 is ± a product of atoms: elements of prime norm or rational primes (q, 0)
    factor11 … factor163
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Peel
import lib.RootFromSqrt

namespace LibFactorO
open LibInt LibGcd LibNormPiA LibNormCS LibPrimeRepUnique LibNormClassify LibPiDvd LibPowCover LibInertDvd
  LibSqrtOfRep LibRepRed LibPeel

/-- **A prime element above p** (class number one, p odd prime, p ∣ N β, p ∤ y). -/
theorem split_elem {k : Nat} (hOne : LibRepClassOne.One (k + 1)) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (h1 : 1 < p) (h2 : p ≠ 2) (β : Int × Int) (m : Int) (hβ : Nm ((k + 2 : Nat) : Int) β = (p : Int) * m)
    (hy : ¬ IDv (p : Int) β.2) :
    ∃ π γ : Int × Int, Nm ((k + 2 : Nat) : Int) π = (p : Int) ∧
      (β = mul ((k + 2 : Nat) : Int) π γ ∨ β = mul ((k + 2 : Nat) : Int) (cj π) γ) ∧ Nm ((k + 2 : Nat) : Int) γ = m := by
  obtain ⟨u, v⟩ := β
  obtain ⟨s, hs⟩ := sqrt_of_dvd hP _ u v ⟨m, hβ⟩ hy
  obtain ⟨x, y, hxy⟩ := LibRootFromSqrt.rep_of_sqrt hOne hP h1 h2 s hs
  have hπ : Nm ((k + 2 : Nat) : Int) (x, y) = (p : Int) := (f_eq (k + 1) x y).symm.trans hxy
  obtain ⟨γ, hγ, hn⟩ := prime_div hP h1 _ (x, y) hπ (u, v) m hβ
  exact ⟨(x, y), γ, hπ, hγ, hn⟩

theorem not_two_odd (c : Int) : ¬ IDv 2 (2 * c + 1) := fun ⟨e, he⟩ => by
  have h : (2 : Int) * (e - c) = 1 := by
    have : (2 : Int) * (e - c) = 2 * e - 2 * c := by lib_int
    rw [this, ← he]; lib_int
  have h' := congrArg Int.natAbs h
  rw [natAbs_mul] at h'
  have h'' : 2 * (e - c).natAbs = 1 := h'
  cases hz : (e - c).natAbs with
  | zero => rw [hz] at h''; exact Nat.noConfusion h''
  | succ z => rw [hz] at h''; exact Nat.noConfusion (Nat.succ.inj h'')

/-- **2 is inert for K odd.** -/
theorem two_inert (j : Nat) (x y : Int) (h : IDv 2 (N ((2 * j + 1 + 2 : Nat) : Int) x y)) : IDv 2 x ∧ IDv 2 y := by
  have hK : ((2 * j + 1 + 2 : Nat) : Int) = 2 * (j : Int) + 3 := rfl
  rw [hK] at h
  rcases LibRootFromSqrt.half_odd x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases LibRootFromSqrt.half_odd y with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine absurd h ?_
    have e : N (2 * (j : Int) + 3) x y = 2 * (2 * (a * a) + 3 * a + 2 * (a * b) + b + 4 * (j : Int) * (b * b)
        + 4 * (j : Int) * b + (j : Int) + 6 * (b * b) + 6 * b + 2) + 1 := by rw [ha, hb]; unfold N; lib_int
    rw [e]; exact not_two_odd _
  · refine absurd h ?_
    have e : N (2 * (j : Int) + 3) x y = 2 * (2 * (a * a) + 2 * a + 2 * (a * b) + b + 2 * (2 * (j : Int) + 3) * (b * b)) + 1 := by
      rw [ha, hb]; unfold N; lib_int
    rw [e]; exact not_two_odd _
  · refine absurd h ?_
    have e : N (2 * (j : Int) + 3) x y = 2 * (2 * (a * a) + 2 * (a * b) + a + 2 * (2 * (j : Int) + 3) * (b * b)
        + 2 * (2 * (j : Int) + 3) * b + (j : Int) + 1) + 1 := by rw [ha, hb]; unfold N; lib_int
    rw [e]; exact not_two_odd _
  · exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

/-- N(x, y) is a natural number for K ≥ 2: 4N = (2x + y)² + (4K − 1)y². -/
theorem nonneg_N (k : Nat) (x y : Int) : ∃ c : Nat, N ((k + 2 : Nat) : Int) x y = (c : Int) := by
  have e : 4 * N ((k + 2 : Nat) : Int) x y
      = (((2 * x + y).natAbs * (2 * x + y).natAbs + (4 * k + 7) * (y.natAbs * y.natAbs) : Nat) : Int) := by
    show _ = ((((2 * x + y).natAbs * (2 * x + y).natAbs : Nat) : Int) + (4 * (k : Int) + 7) * ((y.natAbs * y.natAbs : Nat) : Int))
    rw [← sq_natAbs, ← sq_natAbs]
    unfold N; show 4 * (x * x + x * y + ((k : Int) + 2) * (y * y)) = _; lib_int
  cases hN : N ((k + 2 : Nat) : Int) x y with
  | ofNat c => exact ⟨c, rfl⟩
  | negSucc t =>
    rw [hN] at e
    have e2 : (4 : Int) * Int.negSucc t = Int.negSucc (4 * t + 3) := rfl
    rw [e2] at e
    exact Int.noConfusion e

theorem sq_ge : ∀ q : Nat, q ≤ q * q
  | 0 => Nat.le_refl 0
  | q + 1 => by show q + 1 ≤ (q + 1) * (q + 1); lib_nat_le

/-- q ≥ 2, q·c = n + 2 ⇒ c = m + 1, m ≤ n. -/
theorem shrink (q c n : Nat) (hq : 2 ≤ q) (h : q * c = n + 2) : ∃ m, c = m + 1 ∧ m ≤ n := by
  cases c with
  | zero => exact Nat.noConfusion h
  | succ m =>
    refine ⟨m, rfl, ?_⟩
    have h2 : 2 * (m + 1) ≤ n + 2 := by rw [← h]; exact Nat.mul_le_mul_right (m + 1) hq
    have h3 : 2 * m ≤ n := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h2)
    exact Nat.le_trans (by lib_nat_le : m ≤ 2 * m) h3

def prodL (K : Int) : List (Int × Int) → Int × Int
  | [] => (1, 0)
  | a :: L => mul K a (prodL K L)

/-- atoms: elements of prime norm, or rational primes (q, 0). -/
def Atom (K : Int) (a : Int × Int) : Prop := ∃ q : Nat, LibPrimePow.Prime q ∧ (Nm K a = (q : Int) ∨ a = ((q : Int), 0))

/-- one step: β = a·γ with a an atom and γ factored ⇒ β factored. -/
theorem cons_step (K : Int) (a γ β : Int × Int) (ha : Atom K a) (e : β = mul K a γ) (L : List (Int × Int))
    (hL : ∀ g, g ∈ L → Atom K g) (hγ : γ = prodL K L ∨ γ = neg (prodL K L)) :
    ∃ L' : List (Int × Int), (∀ g, g ∈ L' → Atom K g) ∧ (β = prodL K L' ∨ β = neg (prodL K L')) := by
  refine ⟨a :: L, fun g hg => ?_, ?_⟩
  · cases hg with
    | head => exact ha
    | tail _ h => exact hL g h
  · cases hγ with
    | inl h => exact Or.inl (by rw [e, h]; rfl)
    | inr h => exact Or.inr (by rw [e, h, mul_neg]; rfl)

/-- multiplying by (q, 0). -/
theorem scal_eq (K : Int) (q a b : Int) : ((q * a, q * b) : Int × Int) = mul K (q, 0) (a, b) := by
  show ((q * a, q * b) : Int × Int) = (mulA K q 0 a b, mulB K q 0 a b)
  exact pair_eq (by unfold mulA; lib_int) (by unfold mulB; lib_int)

theorem norm_scal (K q a b : Int) : N K (q * a) (q * b) = (q * q) * N K a b := by unfold N; lib_int

/-- **Existence of factorizations** (class number one, 2 inert). -/
theorem factor (k : Nat) (hOne : LibRepClassOne.One (k + 1))
    (h2i : ∀ x y : Int, IDv 2 (N ((k + 2 : Nat) : Int) x y) → IDv 2 x ∧ IDv 2 y) :
    ∀ (F n : Nat) (β : Int × Int), n ≤ F → Nm ((k + 2 : Nat) : Int) β = ((n + 1 : Nat) : Int) →
      ∃ L : List (Int × Int), (∀ g, g ∈ L → Atom ((k + 2 : Nat) : Int) g) ∧
        (β = prodL ((k + 2 : Nat) : Int) L ∨ β = neg (prodL ((k + 2 : Nat) : Int) L))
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
    obtain ⟨q, ⟨hq1, hqP⟩, hqd⟩ := LibPrimePow.exists_prime_dvd (n + 2) (n + 2) (Nat.le_refl _)
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
    obtain ⟨e, he⟩ := hqd
    have hdiv : IDv (q : Int) (N ((k + 2 : Nat) : Int) u v) := ⟨(e : Int), by rw [hN, he]; rfl⟩
    -- recursion helper: β = a·γ with N β = r · N γ, r ≥ 2
    have recS : ∀ (a : Int × Int) (g1 g2 : Int) (r : Nat), 2 ≤ r → Atom ((k + 2 : Nat) : Int) a →
        ((u, v) : Int × Int) = mul ((k + 2 : Nat) : Int) a (g1, g2) →
        N ((k + 2 : Nat) : Int) u v = (r : Int) * N ((k + 2 : Nat) : Int) g1 g2 →
        ∃ L : List (Int × Int), (∀ g, g ∈ L → Atom ((k + 2 : Nat) : Int) g) ∧
          (((u, v) : Int × Int) = prodL ((k + 2 : Nat) : Int) L ∨ ((u, v) : Int × Int) = neg (prodL ((k + 2 : Nat) : Int) L)) :=
      fun a g1 g2 r hr ha eβ eN => by
        obtain ⟨c, hc⟩ := nonneg_N k g1 g2
        rw [hc, hN] at eN
        obtain ⟨m, hm, hmn⟩ := shrink r c n hr (Int.ofNat.inj eN).symm
        rw [hm] at hc
        obtain ⟨L, hL, hγ⟩ := factor k hOne h2i F m (g1, g2) (Nat.le_trans hmn hn) hc
        exact cons_step _ a (g1, g2) (u, v) ha eβ L hL hγ
    cases Nat.decEq q 2 with
    | isTrue hq2 =>
      subst hq2
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h2i u v hdiv
      refine recS (2, 0) a b 4 (by decide) ⟨2, ⟨by decide, hqP⟩, Or.inr rfl⟩ ?_ ?_
      · rw [ha, hb]; exact scal_eq _ 2 a b
      · rw [ha, hb, norm_scal]; rfl
    | isFalse hq2 =>
      cases idv_dec hq1 v with
      | inl hv =>
        obtain ⟨b, hb⟩ := hv
        have hxx : IDv (q : Int) (u * u) := by
          obtain ⟨c, hc⟩ := hdiv
          exact ⟨c - u * b - ((k + 2 : Nat) : Int) * (b * v), by
            have e1 : u * u = N ((k + 2 : Nat) : Int) u v - u * v - ((k + 2 : Nat) : Int) * (v * v) := by unfold N; lib_int
            rw [e1, hc, hb]; lib_int⟩
        obtain ⟨a, ha⟩ := (euclid_int hqP hxx).elim id id
        refine recS ((q : Int), 0) a b (q * q) (Nat.le_trans hq1 (sq_ge q))
          ⟨q, ⟨hq1, hqP⟩, Or.inr rfl⟩ ?_ ?_
        · rw [ha, hb]; exact scal_eq _ (q : Int) a b
        · rw [ha, hb, norm_scal]; rfl
      | inr hv =>
        obtain ⟨π, ⟨g1, g2⟩, hπ, hγ, hn'⟩ := split_elem hOne hqP hq1 hq2 (u, v) (e : Int)
          (by show N _ u v = _; rw [hN, he]; rfl) hv
        have hcj : Nm ((k + 2 : Nat) : Int) (cj π) = (q : Int) := by
          rw [← hπ]; show N _ (π.1 + π.2) (-π.2) = N _ π.1 π.2; unfold N; lib_int
        have eN : ∀ a : Int × Int, Nm ((k + 2 : Nat) : Int) a = (q : Int) →
            ((u, v) : Int × Int) = mul ((k + 2 : Nat) : Int) a (g1, g2) →
            N ((k + 2 : Nat) : Int) u v = (q : Int) * N ((k + 2 : Nat) : Int) g1 g2 := fun a ha eβ => by
          have := norm_mul' ((k + 2 : Nat) : Int) a (g1, g2)
          rw [← eβ, ha] at this; exact this
        cases hγ with
        | inl eβ => exact recS π g1 g2 q hq1 ⟨q, ⟨hq1, hqP⟩, Or.inl hπ⟩ eβ (eN π hπ eβ)
        | inr eβ => exact recS (cj π) g1 g2 q hq1 ⟨q, ⟨hq1, hqP⟩, Or.inl hcj⟩ eβ (eN (cj π) hcj eβ)

theorem factor_odd (j : Nat) (hOne : LibRepClassOne.One (2 * j + 1 + 1)) (n : Nat) (β : Int × Int)
    (h : Nm ((2 * j + 1 + 2 : Nat) : Int) β = ((n + 1 : Nat) : Int)) :
    ∃ L : List (Int × Int), (∀ g, g ∈ L → Atom ((2 * j + 1 + 2 : Nat) : Int) g) ∧
      (β = prodL ((2 * j + 1 + 2 : Nat) : Int) L ∨ β = neg (prodL ((2 * j + 1 + 2 : Nat) : Int) L)) :=
  factor (2 * j + 1) hOne (two_inert j) n n β (Nat.le_refl n) h

/-- the factored predicate. -/
def Factored (K : Int) (β : Int × Int) : Prop :=
  ∃ L : List (Int × Int), (∀ g, g ∈ L → Atom K g) ∧ (β = prodL K L ∨ β = neg (prodL K L))

/-- d = 11, 19, 43, 67, 163 (K = 3, 5, 11, 17, 41). -/
theorem factor11 (n : Nat) (β : Int × Int) (h : Nm 3 β = ((n + 1 : Nat) : Int)) : Factored 3 β :=
  factor_odd 0 LibRepClassOne.rep11 n β h
theorem factor19 (n : Nat) (β : Int × Int) (h : Nm 5 β = ((n + 1 : Nat) : Int)) : Factored 5 β :=
  factor_odd 1 LibRepClassOne.rep19 n β h
theorem factor43 (n : Nat) (β : Int × Int) (h : Nm 11 β = ((n + 1 : Nat) : Int)) : Factored 11 β :=
  factor_odd 4 LibRepClassOne.rep43 n β h
theorem factor67 (n : Nat) (β : Int × Int) (h : Nm 17 β = ((n + 1 : Nat) : Int)) : Factored 17 β :=
  factor_odd 7 LibRepClassOne.rep67 n β h
theorem factor163 (n : Nat) (β : Int × Int) (h : Nm 41 β = ((n + 1 : Nat) : Int)) : Factored 41 β :=
  factor_odd 19 LibRepClassOne.rep163 n β h

end LibFactorO

#print axioms LibFactorO.split_elem
#print axioms LibFactorO.two_inert
#print axioms LibFactorO.nonneg_N
#print axioms LibFactorO.shrink
#print axioms LibFactorO.factor
#print axioms LibFactorO.factor_odd
#print axioms LibFactorO.factor11
#print axioms LibFactorO.factor163

#print axioms LibFactorO.not_two_odd
#print axioms LibFactorO.sq_ge
#print axioms LibFactorO.cons_step
#print axioms LibFactorO.scal_eq
#print axioms LibFactorO.norm_scal
#print axioms LibFactorO.factor19
#print axioms LibFactorO.factor43
#print axioms LibFactorO.factor67

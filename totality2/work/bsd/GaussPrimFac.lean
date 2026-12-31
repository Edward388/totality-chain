/-
  bsd/GaussPrimFac.lean — T39 goal BB-1q-4e (the primary factorization in Z[i], existence): every Gaussian integer of
  odd norm is a unit times a product of primary irreducibles (prim_factor), where x + y i is primary when y is even and
  x + y = 1 mod 4. From bsd/GaussFactor.factor: the factors have odd norm (the norm is multiplicative and a product of
  integers is odd only if both are, odd_list), each has a primary associate p v with N(v) = 1
  (bsd/GaussPrimary.prim_exists; assoc), an associate of an irreducible is irreducible (irr_assoc), and the units
  conj(v) collect in front (prim_list, comm4).
    Primary, odd_factor, odd_factor_r, unit_mul, conj_norm
    assoc, irr_assoc, odd_list, comm4, prim_list
    prim_factor     the statement
  Lean 4 core plus bsd/GaussFactor, bsd/GaussPrimary, bsd/V2Odd. Proofs by hand.
-/
import bsd.GaussFactor
import bsd.GaussPrimary
import bsd.V2Odd

namespace GaussPrimFac
open LibInt EulerMatch GaussEuclid GaussNorm GaussPrime GaussFactor

/-- x + y i is primary: y even and x + y = 1 mod 4. -/
def Primary (p : Int × Int) : Prop := ∃ c w : Int, p.2 = 2 * c ∧ p.1 + p.2 = 1 + 4 * w

/-- An odd product has odd factors. -/
theorem odd_factor (x y n : Int) (h : x * y = 2 * n + 1) : ∃ m, x = 2 * m + 1 := by
  obtain ⟨k, hk⟩ := ApFermat.int_parity x
  cases hk with
  | inl hk =>
    exfalso
    have e : 2 * n + 1 = 2 * (k * y) := by
      rw [← h, hk]
      lib_int
    exact V2Odd.i_odd_even n (k * y) e
  | inr hk => exact ⟨k, hk⟩

theorem odd_factor_r (x y n : Int) (h : x * y = 2 * n + 1) : ∃ m, y = 2 * m + 1 :=
  odd_factor y x n (by rw [← h]; lib_int)

theorem unit_mul (u v : Int × Int) (hu : gnormI u = 1) (hv : gnormI v = 1) : gnormI (gmul u v) = 1 := by
  rw [norm_mul, hu, hv]
  rfl

theorem conj_norm (v : Int × Int) : gnormI (conj v) = gnormI v := by
  obtain ⟨v1, v2⟩ := v
  show v1 * v1 + (-v2) * (-v2) = v1 * v1 + v2 * v2
  lib_int

/-- **Every element of odd norm has a primary associate p v with N(v) = 1.** -/
theorem assoc (p : Int × Int) (n : Int) (h : gnormI p = 2 * n + 1) :
    ∃ q v, Primary q ∧ gnormI v = 1 ∧ q = gmul p v := by
  obtain ⟨a, b⟩ := p
  have h' : a * a + b * b = 2 * n + 1 := h
  obtain ⟨x, y, c, w, hxy, hc, hw⟩ := GaussPrimary.prim_exists a b n h'
  cases hxy with
  | inl e =>
    obtain ⟨e1, e2⟩ := e
    subst e1 e2
    refine ⟨(x, y), (1, 0), ⟨c, w, hc, hw⟩, rfl, ?_⟩
    exact (GaussIrr.g_mul_one _).symm
  | inr e =>
    cases e with
    | inl e =>
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      refine ⟨(-b, y), (0, 1), ⟨c, w, hc, hw⟩, rfl, ?_⟩
      show (-b, y) = ((y * 0 - b * 1), (y * 1 + b * 0))
      exact pe _ _ _ _ (by lib_int) (by lib_int)
    | inr e =>
      cases e with
      | inl e =>
        obtain ⟨e1, e2⟩ := e
        subst e1 e2
        refine ⟨(-a, -b), (-1, 0), ⟨c, w, hc, hw⟩, rfl, ?_⟩
        show (-a, -b) = ((a * (-1) - b * 0), (a * 0 + b * (-1)))
        exact pe _ _ _ _ (by lib_int) (by lib_int)
      | inr e =>
        obtain ⟨e1, e2⟩ := e
        subst e1 e2
        refine ⟨(x, -a), (0, -1), ⟨c, w, hc, hw⟩, rfl, ?_⟩
        show (x, -a) = ((a * 0 - x * (-1)), (a * (-1) + x * 0))
        exact pe _ _ _ _ (by lib_int) (by lib_int)

/-- **An associate of an irreducible is irreducible.** -/
theorem irr_assoc (p v : Int × Int) (hp : GIrr p) (hv : gnormI v = 1) : GIrr (gmul p v) := by
  intro d hd
  obtain ⟨e, he⟩ := hd
  have u1 : gmul p (gmul v (conj v)) = p := by rw [unit_of_norm1 v hv, GaussIrr.g_mul_one]
  have hdp : GDvd d p := ⟨gmul e (conj v), by rw [← id4, ← he, id4, u1]⟩
  cases hp d hdp with
  | inl hu => exact Or.inl hu
  | inr hpd =>
    obtain ⟨f, hf⟩ := hpd
    refine Or.inr ⟨gmul (conj v) f, ?_⟩
    rw [hf, id4, ← id4 v (conj v) f, unit_of_norm1 v hv, id3]

/-- **The factors of a product of odd norm have odd norm.** -/
theorem odd_list : ∀ (ps : List (Int × Int)) (n : Int), gnormI (gprod ps) = 2 * n + 1 →
    ∀ p, p ∈ ps → ∃ m, gnormI p = 2 * m + 1
  | [], _, _, _, hp => by cases hp
  | q :: ps, n, h, p, hp => by
    have h2 : gnormI q * gnormI (gprod ps) = 2 * n + 1 := by
      rw [← norm_mul]
      exact h
    cases hp with
    | head => exact odd_factor _ _ n h2
    | tail _ hp' =>
      obtain ⟨m, hm⟩ := odd_factor_r _ _ n h2
      exact odd_list ps m hm p hp'

theorem comm4 (a w p v P : Int × Int) :
    gmul (gmul a w) (gmul (gmul p v) P) = gmul (gmul a v) (gmul p (gmul w P)) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨w1, w2⟩ := w
  obtain ⟨p1, p2⟩ := p
  obtain ⟨v1, v2⟩ := v
  obtain ⟨P1, P2⟩ := P
  show (((a1 * w1 - a2 * w2) * ((p1 * v1 - p2 * v2) * P1 - (p1 * v2 + p2 * v1) * P2)
      - (a1 * w2 + a2 * w1) * ((p1 * v1 - p2 * v2) * P2 + (p1 * v2 + p2 * v1) * P1)),
    ((a1 * w1 - a2 * w2) * ((p1 * v1 - p2 * v2) * P2 + (p1 * v2 + p2 * v1) * P1)
      + (a1 * w2 + a2 * w1) * ((p1 * v1 - p2 * v2) * P1 - (p1 * v2 + p2 * v1) * P2)))
    = (((a1 * v1 - a2 * v2) * (p1 * (w1 * P1 - w2 * P2) - p2 * (w1 * P2 + w2 * P1))
      - (a1 * v2 + a2 * v1) * (p1 * (w1 * P2 + w2 * P1) + p2 * (w1 * P1 - w2 * P2))),
    ((a1 * v1 - a2 * v2) * (p1 * (w1 * P2 + w2 * P1) + p2 * (w1 * P1 - w2 * P2))
      + (a1 * v2 + a2 * v1) * (p1 * (w1 * P1 - w2 * P2) - p2 * (w1 * P2 + w2 * P1))))
  exact pe _ _ _ _ (by lib_int) (by lib_int)

/-- **A product of irreducibles of odd norm is a unit times a product of primary irreducibles.** -/
theorem prim_list : ∀ ps : List (Int × Int), (∀ p, p ∈ ps → GIrr p ∧ ∃ m, gnormI p = 2 * m + 1) →
    ∃ w qs, gnormI w = 1 ∧ (∀ q, q ∈ qs → GIrr q ∧ Primary q) ∧ gprod ps = gmul w (gprod qs)
  | [], _ => ⟨(1, 0), [], rfl, (fun q hq => by cases hq), (GaussIrr.g_mul_one _).symm⟩
  | p :: ps, h => by
    obtain ⟨hp, m, hm⟩ := h p (List.Mem.head _)
    obtain ⟨q, v, hq, hv, hqe⟩ := assoc p m hm
    obtain ⟨w, qs, hw, hqs, he⟩ := prim_list ps (fun r hr => h r (List.Mem.tail _ hr))
    refine ⟨gmul (conj v) w, q :: qs, ?_, ?_, ?_⟩
    · rw [norm_mul, conj_norm, hv, hw]
      rfl
    · intro r hr
      cases hr with
      | head =>
        refine ⟨?_, hq⟩
        rw [hqe]
        exact irr_assoc p v hp hv
      | tail _ h2 => exact hqs r h2
    · show gmul p (gprod ps) = gmul (gmul (conj v) w) (gmul q (gprod qs))
      rw [he, hqe, comm4, gm_comm (conj v) v, unit_of_norm1 v hv, id3]

/-- **Every Gaussian integer of odd norm is a unit times a product of primary irreducibles.** -/
theorem prim_factor (a : Int × Int) (n : Int) (h : gnormI a = 2 * n + 1) :
    ∃ u qs, gnormI u = 1 ∧ (∀ q, q ∈ qs → GIrr q ∧ Primary q) ∧ a = gmul u (gprod qs) := by
  have hk : 0 < GaussBox.normN a := by
    cases e : GaussBox.normN a with
    | zero =>
      exfalso
      have t := GaussBox.norm_eq a
      rw [e, h] at t
      exact V2Odd.i_odd_even n 0 (by rw [t]; rfl)
    | succ k => exact Nat.succ_pos k
  obtain ⟨u, ps, hu, hps, hau⟩ := factor a _ hk (GaussBox.norm_eq a)
  have h1 : gnormI u * gnormI (gprod ps) = 2 * n + 1 := by
    rw [← norm_mul, ← hau]
    exact h
  have hodd : gnormI (gprod ps) = 2 * n + 1 := by
    rw [← h1, hu]
    lib_int
  obtain ⟨w, qs, hw, hqs, he⟩ := prim_list ps (fun p hp => ⟨hps p hp, odd_list ps n hodd p hp⟩)
  refine ⟨gmul u w, qs, unit_mul u w hu hw, hqs, ?_⟩
  rw [hau, he, id4]

end GaussPrimFac

#print axioms GaussPrimFac.Primary
#print axioms GaussPrimFac.odd_factor
#print axioms GaussPrimFac.odd_factor_r
#print axioms GaussPrimFac.unit_mul
#print axioms GaussPrimFac.conj_norm
#print axioms GaussPrimFac.assoc
#print axioms GaussPrimFac.irr_assoc
#print axioms GaussPrimFac.odd_list
#print axioms GaussPrimFac.comm4
#print axioms GaussPrimFac.prim_list
#print axioms GaussPrimFac.prim_factor

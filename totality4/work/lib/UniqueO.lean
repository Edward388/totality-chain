/-
  lib/UniqueO.lean — T46 shared library (G2411–G2414, for agent1 T48 (OPEN: bijectivity of the normalized product map)):
  uniqueness of factorization into atoms in O = ℤ[θ] (θ² = θ − K, K ≥ 2).
    AP             associate permutation of atom lists (cons up to ±, swap, trans)
    extract        g ∈ L ⇒ AP L (g :: L₀) ∧ prodL L = g · prodL L₀
    inert_in_list  q inert, (q, 0) ∣ prodL L (atoms) ⇒ ±(q, 0) ∈ L
    unique         prodL L = ± prodL L′ (atoms) ⇒ AP L L′
    ap_length      AP L L′ ⇒ |L| = |L′|      (Ω is well defined)
  With lib/FactorStrict.factorS7 … factorS163 this gives unique factorization for the six class-number-one K.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EuclidO

namespace LibUniqueO
open LibInt LibGcd LibNormPiA LibNormCS LibPrimeRepUnique LibNormClassify LibPiDvd LibPowCover LibInertDvd
  LibSqrtOfRep LibPeel LibFactorO LibFactorStrict LibEuclidO LibInertPow

inductive AP : List (Int × Int) → List (Int × Int) → Prop
  | nil : AP [] []
  | cons {a b : Int × Int} {L L' : List (Int × Int)} : (a = b ∨ a = neg b) → AP L L' → AP (a :: L) (b :: L')
  | swap (a b : Int × Int) (L : List (Int × Int)) : AP (a :: b :: L) (b :: a :: L)
  | trans {L1 L2 L3 : List (Int × Int)} : AP L1 L2 → AP L2 L3 → AP L1 L3

theorem ap_refl : ∀ L : List (Int × Int), AP L L
  | [] => AP.nil
  | _ :: L => AP.cons (Or.inl rfl) (ap_refl L)

theorem ap_length : ∀ {L L' : List (Int × Int)}, AP L L' → L.length = L'.length
  | _, _, AP.nil => rfl
  | _, _, AP.cons _ h => congrArg Nat.succ (ap_length h)
  | _, _, AP.swap _ _ _ => rfl
  | _, _, AP.trans h1 h2 => (ap_length h1).trans (ap_length h2)

/-- **Extraction.** -/
theorem extract (K : Int) (g : Int × Int) : ∀ L : List (Int × Int), g ∈ L →
    ∃ L0 : List (Int × Int), AP L (g :: L0) ∧ prodL K L = mul K g (prodL K L0) ∧ (∀ x, x ∈ L0 → x ∈ L)
  | _ :: L, List.Mem.head _ => ⟨L, ap_refl _, rfl, fun x hx => List.Mem.tail _ hx⟩
  | a :: L, List.Mem.tail _ h => by
    obtain ⟨L0, hap, hp, hsub⟩ := extract K g L h
    refine ⟨a :: L0, AP.trans (AP.cons (Or.inl rfl) hap) (AP.swap a g L0), ?_, fun x hx => ?_⟩
    · show mul K a (prodL K L) = mul K g (mul K a (prodL K L0))
      rw [hp, mul_assoc, mul_comm K a g, ← mul_assoc]
    · cases hx with
      | head => exact List.Mem.head L
      | tail _ h' => exact List.Mem.tail a (hsub x h')

theorem atom_norm (K : Int) (a : Int × Int) (ha : AtomS K a) : ∃ r : Nat, 1 < r ∧ Nm K a = (r : Int) := by
  obtain ⟨q, ⟨hq1, _⟩, hq⟩ := ha
  cases hq with
  | inl h => exact ⟨q, hq1, h⟩
  | inr h =>
    obtain ⟨e, _⟩ := h
    refine ⟨q * q, Nat.le_trans hq1 (sq_ge q), ?_⟩
    rw [e]; show N K (q : Int) 0 = ((q * q : Nat) : Int); unfold N; show _ = (q : Int) * (q : Int); lib_int

/-- an inert atom divides an atom only if they are associate. -/
theorem inert_atom_dvd (k : Nat) {q : Nat} (hQ : LibPrimePow.Prime q) (g : Int × Int)
    (hg : AtomS ((k + 2 : Nat) : Int) g) (h : Dv ((k + 2 : Nat) : Int) ((q : Int), 0) g) :
    g = ((q : Int), 0) ∨ g = neg ((q : Int), 0) := by
  obtain ⟨⟨c1, c2⟩, hc⟩ := h
  have hgc : g = ((q : Int) * c1, (q : Int) * c2) := by rw [hc, ← scal_eq]
  obtain ⟨r, ⟨hr1, hrP⟩, hr⟩ := hg
  cases hr with
  | inl hn =>
    exfalso
    rw [hgc] at hn
    have e : (q : Int) * ((q : Int) * N ((k + 2 : Nat) : Int) c1 c2) = (r : Int) := by
      rw [← hn]; show _ = N _ ((q : Int) * c1) ((q : Int) * c2); rw [norm_scal]; lib_int
    have hqr : IDv (q : Int) (r : Int) := ⟨_, e.symm⟩
    have hq' : q = r := by
      cases hrP q (idv_natAbs hqr) with
      | inl e1 => rw [e1] at hQ; exact absurd hQ.1 (by decide)
      | inr e1 => exact e1
    rw [← hq'] at e
    have en := congrArg Int.natAbs e
    rw [natAbs_mul, natAbs_mul] at en
    exact no_sq_dvd hQ.1 _ en
  | inr hn =>
    obtain ⟨eg, _⟩ := hn
    rw [hgc] at eg
    have e1 : (q : Int) * c1 = (r : Int) := congrArg Prod.fst eg
    have e2' : (q : Int) * c2 = 0 := congrArg Prod.snd eg
    have e2 : (q : Int) * c2 = (q : Int) * 0 := e2'.trans (by lib_int)
    have hc2 : c2 = 0 := cancel_p hQ.1 e2
    have hqr : IDv (q : Int) (r : Int) := ⟨c1, e1.symm⟩
    have hq' : q = r := by
      cases hrP q (idv_natAbs hqr) with
      | inl e3 => rw [e3] at hQ; exact absurd hQ.1 (by decide)
      | inr e3 => exact e3
    rw [← hq'] at e1
    have hc1 : c1 = 1 := cancel_p hQ.1 (e1.trans (by lib_int))
    rw [hgc, hc1, hc2]
    exact Or.inl (pair_eq (by lib_int) (by lib_int))

/-- **An inert rational prime dividing a product of atoms is one of them.** -/
theorem inert_in_list (k : Nat) {q : Nat} (hQ : LibPrimePow.Prime q) (hin : Inert ((k + 2 : Nat) : Int) q) :
    ∀ L : List (Int × Int), (∀ g, g ∈ L → AtomS ((k + 2 : Nat) : Int) g) →
      Dv ((k + 2 : Nat) : Int) ((q : Int), 0) (prodL ((k + 2 : Nat) : Int) L) →
      ∃ g, g ∈ L ∧ (g = ((q : Int), 0) ∨ g = neg ((q : Int), 0))
  | [], _, ⟨γ, hγ⟩ => by
    exfalso
    have e := congrArg (Nm ((k + 2 : Nat) : Int)) hγ
    rw [norm_mul'] at e
    have e1 : Nm ((k + 2 : Nat) : Int) (prodL ((k + 2 : Nat) : Int) []) = 1 := by
      show N _ 1 0 = 1; unfold N; lib_int
    have e2 : Nm ((k + 2 : Nat) : Int) ((q : Int), 0) = (q : Int) * (q : Int) := by
      show N _ (q : Int) 0 = _; unfold N; lib_int
    rw [e1, e2] at e
    exact not_idv_one hQ.1 ⟨(q : Int) * Nm ((k + 2 : Nat) : Int) γ, e.trans (by lib_int)⟩
  | a :: L, hL, h => by
    cases euclid_inert hQ.2 _ hin a (prodL ((k + 2 : Nat) : Int) L) h with
    | inl ha => exact ⟨a, List.Mem.head L, inert_atom_dvd k hQ a (hL a (List.Mem.head L)) ha⟩
    | inr hr =>
      obtain ⟨g, hg, he⟩ := inert_in_list k hQ hin L (fun g hg => hL g (List.Mem.tail a hg)) hr
      exact ⟨g, List.Mem.tail a hg, he⟩

/-- an atom dividing a product of atoms is associate to one of them. -/
theorem atom_in_list (k : Nat) (b : Int × Int) (hb : AtomS ((k + 2 : Nat) : Int) b) (L : List (Int × Int))
    (hL : ∀ g, g ∈ L → AtomS ((k + 2 : Nat) : Int) g) (h : Dv ((k + 2 : Nat) : Int) b (prodL ((k + 2 : Nat) : Int) L)) :
    ∃ g, g ∈ L ∧ (g = b ∨ g = neg b) := by
  obtain ⟨q, hQ, hq⟩ := hb
  cases hq with
  | inl hn => exact pi_in_list k hQ.2 hQ.1 b hn L hL h
  | inr hn =>
    obtain ⟨e, hin⟩ := hn
    subst e
    exact inert_in_list k hQ hin L hL h

theorem neg_neg2 (a : Int × Int) : neg (neg a) = a := LibInertPow.neg_neg' a

/-- **Uniqueness of factorization into atoms.** -/
theorem unique (k : Nat) : ∀ (L' L : List (Int × Int)), (∀ g, g ∈ L → AtomS ((k + 2 : Nat) : Int) g) →
    (∀ g, g ∈ L' → AtomS ((k + 2 : Nat) : Int) g) →
    (prodL ((k + 2 : Nat) : Int) L = prodL ((k + 2 : Nat) : Int) L' ∨
      prodL ((k + 2 : Nat) : Int) L = neg (prodL ((k + 2 : Nat) : Int) L')) → AP L L'
  | [], [], _, _, _ => AP.nil
  | [], a :: L, hL, _, h => by
    exfalso
    obtain ⟨r, hr1, hr⟩ := atom_norm _ a (hL a (List.Mem.head L))
    have hN : Nm ((k + 2 : Nat) : Int) (prodL ((k + 2 : Nat) : Int) (a :: L)) = 1 := by
      have e1 : Nm ((k + 2 : Nat) : Int) (prodL ((k + 2 : Nat) : Int) []) = 1 := by
        show N _ 1 0 = 1; unfold N; lib_int
      cases h with
      | inl e => rw [e, e1]
      | inr e =>
        rw [e]
        show N _ (-(1 : Int)) (-0) = 1; unfold N; lib_int
    have e2 : Nm ((k + 2 : Nat) : Int) (prodL ((k + 2 : Nat) : Int) (a :: L))
        = (r : Int) * Nm ((k + 2 : Nat) : Int) (prodL ((k + 2 : Nat) : Int) L) := by
      show Nm _ (mul ((k + 2 : Nat) : Int) a (prodL ((k + 2 : Nat) : Int) L)) = _; rw [norm_mul', hr]
    rw [hN] at e2
    exact not_idv_one hr1 ⟨_, e2⟩
  | b :: L', L, hL, hL', h => by
    have hb := hL' b (List.Mem.head L')
    -- b ∣ prodL L
    have hdv : Dv ((k + 2 : Nat) : Int) b (prodL ((k + 2 : Nat) : Int) L) := by
      cases h with
      | inl e => exact ⟨prodL ((k + 2 : Nat) : Int) L', e⟩
      | inr e => exact ⟨neg (prodL ((k + 2 : Nat) : Int) L'), by rw [e, mul_neg]; rfl⟩
    obtain ⟨g, hgL, hgb⟩ := atom_in_list k b hb L hL hdv
    obtain ⟨L0, hap, hp, hsub⟩ := extract ((k + 2 : Nat) : Int) g L hgL
    have hL0 : ∀ x, x ∈ L0 → AtomS ((k + 2 : Nat) : Int) x := fun x hx => hL x (hsub x hx)
    obtain ⟨r, hr1, hr⟩ := atom_norm _ b hb
    -- cancel b
    have hc : prodL ((k + 2 : Nat) : Int) L0 = prodL ((k + 2 : Nat) : Int) L' ∨
        prodL ((k + 2 : Nat) : Int) L0 = neg (prodL ((k + 2 : Nat) : Int) L') := by
      have hgb' : mul ((k + 2 : Nat) : Int) g (prodL ((k + 2 : Nat) : Int) L0) = mul ((k + 2 : Nat) : Int) b (prodL ((k + 2 : Nat) : Int) L0) ∨
          mul ((k + 2 : Nat) : Int) g (prodL ((k + 2 : Nat) : Int) L0) = mul ((k + 2 : Nat) : Int) b (neg (prodL ((k + 2 : Nat) : Int) L0)) := by
        cases hgb with
        | inl e => exact Or.inl (by rw [e])
        | inr e => exact Or.inr (by rw [e, mul_neg_left, mul_neg])
      have hL'p : prodL ((k + 2 : Nat) : Int) (b :: L') = mul ((k + 2 : Nat) : Int) b (prodL ((k + 2 : Nat) : Int) L') := rfl
      rw [← hp] at hgb'
      cases h with
      | inl e =>
        rw [e, hL'p] at hgb'
        cases hgb' with
        | inl e2 => exact Or.inl (cancel_mul hr1 _ b hr _ _ e2).symm
        | inr e2 => exact Or.inr (by
            have := (cancel_mul hr1 _ b hr _ _ e2).symm
            rw [← neg_neg2 (prodL ((k + 2 : Nat) : Int) L0), ← this])
      | inr e =>
        rw [e, hL'p, ← mul_neg] at hgb'
        cases hgb' with
        | inl e2 => exact Or.inr (cancel_mul hr1 _ b hr _ _ e2).symm
        | inr e2 => exact Or.inl (by
            have := cancel_mul hr1 _ b hr _ _ e2
            rw [← neg_neg2 (prodL ((k + 2 : Nat) : Int) L0), ← this, neg_neg2])
    exact AP.trans hap (AP.cons hgb (unique k L' L0 hL0 (fun x hx => hL' x (List.Mem.tail b hx)) hc))
/-- **Ω is well defined**: two atom factorizations of the same element (up to sign) have the same length. -/
theorem omega_welldef (k : Nat) (L L' : List (Int × Int)) (hL : ∀ g, g ∈ L → AtomS ((k + 2 : Nat) : Int) g)
    (hL' : ∀ g, g ∈ L' → AtomS ((k + 2 : Nat) : Int) g)
    (h : prodL ((k + 2 : Nat) : Int) L = prodL ((k + 2 : Nat) : Int) L' ∨
      prodL ((k + 2 : Nat) : Int) L = neg (prodL ((k + 2 : Nat) : Int) L')) : L.length = L'.length :=
  ap_length (unique k L' L hL hL' h)

/-- **Unique factorization for d = 163**: a factorization exists, and any two are associate permutations. -/
theorem ufd163 (n : Nat) (β : Int × Int) (h : Nm 41 β = ((n + 1 : Nat) : Int)) :
    FactoredS 41 β ∧ ∀ L L' : List (Int × Int), (∀ g, g ∈ L → AtomS 41 g) → (∀ g, g ∈ L' → AtomS 41 g) →
      (β = prodL 41 L ∨ β = neg (prodL 41 L)) → (β = prodL 41 L' ∨ β = neg (prodL 41 L')) → AP L L' := by
  refine ⟨factorS163 n β h, fun L L' hL hL' h1 h2 => unique 39 L' L hL hL' ?_⟩
  cases h1 with
  | inl e1 =>
    cases h2 with
    | inl e2 => exact Or.inl (e1.symm.trans e2)
    | inr e2 => exact Or.inr (e1.symm.trans e2)
  | inr e1 =>
    have e0 : prodL 41 L = neg β := by rw [e1, neg_neg2]
    cases h2 with
    | inl e2 => exact Or.inr (show prodL 41 L = neg (prodL 41 L') by rw [e0, e2])
    | inr e2 => exact Or.inl (show prodL 41 L = prodL 41 L' by rw [e0, e2, neg_neg2])

end LibUniqueO

#print axioms LibUniqueO.ap_refl
#print axioms LibUniqueO.ap_length
#print axioms LibUniqueO.extract
#print axioms LibUniqueO.atom_norm
#print axioms LibUniqueO.inert_atom_dvd
#print axioms LibUniqueO.inert_in_list
#print axioms LibUniqueO.atom_in_list
#print axioms LibUniqueO.unique
#print axioms LibUniqueO.omega_welldef
#print axioms LibUniqueO.ufd163

#print axioms LibUniqueO.neg_neg2

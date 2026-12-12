/-
  lang/ZPDeg2 — degree and top coefficient (lang/NumField: degZ, lead through trimZ) read off the coefficients;
  degrees add for monic products; monic polynomials of degree 1 are irreducible (tool P1a).
    cf_trim            trimZ keeps every coefficient
    last_trim          a nonempty trimZ p ends in a nonzero coefficient
    monic_top          Monic g ⇒ VanAbove g (degZ g) ∧ cf g (degZ g) = 1
    deg_of_top         VanAbove q d, cf q d ≠ 0 ⇒ degZ q = d
    deg_mul_monic      Monic g, Monic h ⇒ degZ (g h) = degZ h + degZ g
    irr_deg1           Monic f, degZ f = 1 ⇒ IrrQ f
  Lean 4 core plus lang/ZPDeg; proofs by hand, no axioms.
-/
import lang.ZPDeg

namespace ZPDeg2

open NumField ZPDeg

theorem isZ_true : ∀ a : Int, isZ a = true → a = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => nomatch h
  | .negSucc _, h => nomatch h

theorem zero_ne_one' : (0 : Int) ≠ 1 := fun h => Nat.noConfusion (Int.ofNat.inj h)

theorem trim_cons (a : Int) (p : ZP) : trimZ (a :: p) =
    (match trimZ p with
     | [] => if isZ a then [] else [a]
     | b :: q => a :: b :: q) := rfl

theorem cf_trim : ∀ (p : ZP) (i : Nat), cf (trimZ p) i = cf p i
  | [], _ => rfl
  | a :: p, i => by
    have ih := cf_trim p
    rw [trim_cons]
    cases ht : trimZ p with
    | nil =>
      have hp : ∀ j, cf p j = 0 := fun j => by
        have e := ih j
        rw [ht] at e
        exact e.symm.trans (cf_nil j)
      cases hz : isZ a with
      | false =>
        show cf [a] i = cf (a :: p) i
        cases i with
        | zero => rfl
        | succ i => exact (cf_nil i).trans (hp i).symm
      | true =>
        show cf [] i = cf (a :: p) i
        cases i with
        | zero => exact (isZ_true a hz).symm
        | succ i => exact (cf_nil (i + 1)).trans (hp i).symm
    | cons b q =>
      show cf (a :: b :: q) i = cf (a :: p) i
      cases i with
      | zero => rfl
      | succ i =>
        have e := ih i
        rw [ht] at e
        exact e

theorem cf_len : ∀ (t : ZP) (i : Nat), cf t (i + t.length) = 0
  | [], i => cf_nil i
  | _ :: t, i => cf_len t i

theorem getLast_cons2 (a b : Int) (t : ZP) : (a :: b :: t).getLastD 0 = (b :: t).getLastD 0 := rfl

theorem cf_last (a : Int) : ∀ t : ZP, cf (a :: t) t.length = (a :: t).getLastD 0
  | [] => rfl
  | b :: t => (cf_last b t).trans (getLast_cons2 a b t).symm

theorem last_trim : ∀ (p : ZP) (a : Int) (t : ZP), trimZ p = a :: t → (a :: t).getLastD 0 ≠ 0
  | [], a, t, h => by
    have h' : ([] : ZP) = a :: t := h
    exact nomatch h'
  | c :: p, a, t, h => by
    rw [trim_cons] at h
    cases ht : trimZ p with
    | nil =>
      rw [ht] at h
      cases hz : isZ c with
      | false =>
        rw [hz] at h
        have h' : [c] = a :: t := h
        cases h'
        intro h0
        have hc0 : c = 0 := h0
        have e : isZ c = true := by rw [hc0]; rfl
        rw [hz] at e
        exact nomatch e
      | true =>
        rw [hz] at h
        have h' : ([] : ZP) = a :: t := h
        exact nomatch h'
    | cons b q =>
      rw [ht] at h
      have h' : c :: b :: q = a :: t := h
      cases h'
      rw [getLast_cons2]
      exact last_trim p b q ht

/-- Monic g: the coefficients vanish above degZ g and the one at degZ g is 1. -/
theorem monic_top (g : ZP) (hg : Monic g) : VanAbove g (degZ g) ∧ cf g (degZ g) = 1 := by
  unfold Monic lead at hg
  unfold degZ
  cases ht : trimZ g with
  | nil =>
    rw [ht] at hg
    exact absurd hg zero_ne_one'
  | cons a t =>
    rw [ht] at hg
    refine ⟨fun i => ?_, ?_⟩
    · show cf g (i + (t.length + 1)) = 0
      rw [← cf_trim g, ht]
      exact cf_len (a :: t) i
    · show cf g t.length = 1
      rw [← cf_trim g, ht, cf_last]
      exact hg

theorem tri : ∀ L d : Nat, L = d ∨ (Exists fun k => d = k + (L + 1)) ∨ (Exists fun k => L = k + (d + 1))
  | 0, 0 => Or.inl rfl
  | 0, d + 1 => Or.inr (Or.inl ⟨d, by lib_nat⟩)
  | L + 1, 0 => Or.inr (Or.inr ⟨L, by lib_nat⟩)
  | L + 1, d + 1 => match tri L d with
    | Or.inl h => Or.inl (congrArg Nat.succ h)
    | Or.inr (Or.inl ⟨k, h⟩) => Or.inr (Or.inl ⟨k, by rw [h]; lib_nat⟩)
    | Or.inr (Or.inr ⟨k, h⟩) => Or.inr (Or.inr ⟨k, by rw [h]; lib_nat⟩)

/-- the degree is the top nonzero coefficient. -/
theorem deg_of_top (q : ZP) (d : Nat) (hv : VanAbove q d) (hc : cf q d ≠ 0) : degZ q = d := by
  unfold degZ
  cases ht : trimZ q with
  | nil =>
    have e := cf_trim q d
    rw [ht] at e
    exact absurd (e.symm.trans (cf_nil d)) hc
  | cons a t =>
    show t.length = d
    match tri t.length d with
    | Or.inl h => exact h
    | Or.inr (Or.inl ⟨k, h⟩) =>
      have e := cf_trim q d
      rw [ht, h] at e
      exact absurd (e.symm.trans (cf_len (a :: t) k)) (by rw [← h]; exact hc)
    | Or.inr (Or.inr ⟨k, h⟩) =>
      have e := cf_trim q t.length
      rw [ht, cf_last] at e
      have z : cf q t.length = 0 := by rw [h]; exact hv k
      exact absurd (e.trans z) (last_trim q a t ht)

/-- **degrees add for monic products**. -/
theorem deg_mul_monic (g h : ZP) (hg : Monic g) (hh : Monic h) : degZ (mulZ g h) = degZ h + degZ g := by
  have tg := monic_top g hg
  have th := monic_top h hh
  have tm := top_mul h (degZ h) th.1 g (degZ g) tg.1
  apply deg_of_top _ _ tm.1
  rw [tm.2, tg.2, th.2]
  exact fun e => zero_ne_one' (e.symm.trans (by lib_int : (1 : Int) * 1 = 1))

theorem sum_one : ∀ a b : Nat, a + b = 1 → a = 0 ∨ b = 0
  | 0, _, _ => Or.inl rfl
  | _, 0, _ => Or.inr rfl
  | a + 1, b + 1, h => by
    have h2 : a + b + 1 + 1 = 0 + 1 := (by lib_nat : a + b + 1 + 1 = a + 1 + (b + 1)).trans h
    exact absurd (Nat.succ.inj h2) (fun e => Nat.noConfusion e)

/-- **a monic integer polynomial of degree 1 is irreducible over ℚ**. -/
theorem irr_deg1 (f : ZP) (hf : Monic f) (hd : degZ f = 1) : IrrQ f := by
  intro g h hg hh he
  have tf := monic_top f hf
  rw [hd] at tf
  have hv : VanAbove (mulZ g h) 1 := fun i => (he (i + (1 + 1))).trans (tf.1 i)
  have hc : cf (mulZ g h) 1 ≠ 0 := by
    rw [he 1, tf.2]
    exact fun e => zero_ne_one' e.symm
  have d1 := deg_of_top _ _ hv hc
  rw [deg_mul_monic g h hg hh] at d1
  match sum_one _ _ d1 with
  | Or.inl h0 => exact Or.inr h0
  | Or.inr h0 => exact Or.inl h0

end ZPDeg2

#print axioms ZPDeg2.isZ_true
#print axioms ZPDeg2.zero_ne_one'
#print axioms ZPDeg2.trim_cons
#print axioms ZPDeg2.cf_trim
#print axioms ZPDeg2.cf_len
#print axioms ZPDeg2.getLast_cons2
#print axioms ZPDeg2.cf_last
#print axioms ZPDeg2.last_trim
#print axioms ZPDeg2.monic_top
#print axioms ZPDeg2.tri
#print axioms ZPDeg2.deg_of_top
#print axioms ZPDeg2.deg_mul_monic
#print axioms ZPDeg2.sum_one
#print axioms ZPDeg2.irr_deg1

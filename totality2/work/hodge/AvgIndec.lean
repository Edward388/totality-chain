/-
  hodge/AvgIndec.lean — T41 cycle 1167 (goal G757): the subgroup-average criterion for indecomposability, generalising
  PadCriterion.sum_indec (H = {1}) and the argument of FamIndec3. For a list H of units of m and
  D(x) = Σ_{t∈H} ⟨t·x⟩_m:
    hsum_gs    Σ_{t∈H} tsum m t A = Σ_{x∈A} D(x)
    avg_indec  if no split (A, B) of c with A, B nonempty has 2·Σ_{x∈A} D(x) = |A|·|H|·m, then c is indecomposable.
  A balanced part satisfies 2·tsum = |A|·m for every unit t, hence for the sum over H. The per-split test needs only
  the precomputed values D(x) (for the m = 72 seed with H = ⟨5, 13⟩ ⊂ (Z/36)ˣ only the split {32} | rest survives).

  Lean 4 core plus hodge/FamIndec3 (bal_unit, splits lemmas), hodge/QFamPrime (gs).
-/
import hodge.FamIndec3

namespace AvgIndec
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamBal FamIndec3 Q4Conv QFamPrime

def hs (m : Nat) (H : List Nat) (A : List Nat) : Nat := gs (fun t => tsum m t A) H

def D (m : Nat) (H : List Nat) (x : Nat) : Nat := gs (fun t => (t * x) % m) H

theorem gs_addf (f g : Nat → Nat) : ∀ H : List Nat, gs (fun t => f t + g t) H = gs f H + gs g H
  | [] => rfl
  | t :: H => by
    show (f t + g t) + gs (fun t => f t + g t) H = (f t + gs f H) + (g t + gs g H)
    rw [gs_addf f g H]; lib_nat

theorem hsum_gs (m : Nat) (H : List Nat) : ∀ A : List Nat, hs m H A = gs (D m H) A
  | [] => by
    show gs (fun _ => 0) H = 0
    induction H with
    | nil => rfl
    | cons t H ih => show 0 + gs (fun _ => 0) H = 0; rw [ih]
  | x :: A => by
    show gs (fun t => (t * x) % m + tsum m t A) H = D m H x + gs (D m H) A
    rw [gs_addf, ← hsum_gs m H A]; rfl

theorem bal_hs (m : Nat) (H : List Nat) (hH : ∀ t, t ∈ H → t < m ∧ Nat.gcd t m = 1) (A : List Nat)
    (hb : bal m A = true) : ∀ H' : List Nat, (∀ t, t ∈ H' → t ∈ H) → hs m H' A + hs m H' A = A.length * (H'.length * m)
  | [], _ => by show 0 + 0 = A.length * (0 * m); lib_nat
  | t :: H', hsub => by
    have ih := bal_hs m H hH A hb H' (fun s hs' => hsub s (List.Mem.tail _ hs'))
    have ht := hH t (hsub t (List.Mem.head _))
    have e := bal_unit m t A hb ht.1 ht.2
    show (tsum m t A + hs m H' A) + (tsum m t A + hs m H' A) = A.length * ((H'.length + 1) * m)
    calc (tsum m t A + hs m H' A) + (tsum m t A + hs m H' A)
        = (tsum m t A + tsum m t A) + (hs m H' A + hs m H' A) := by lib_nat
      _ = A.length * m + A.length * (H'.length * m) := by rw [e, ih]
      _ = _ := by lib_nat

/-- **the subgroup-average criterion** -/
theorem avg_indec (m : Nat) (c H : List Nat) (hH : ∀ t, t ∈ H → t < m ∧ Nat.gcd t m = 1)
    (hcrit : ∀ A B, (A, B) ∈ splits c → A.isEmpty = false → B.isEmpty = false →
      gs (D m H) A + gs (D m H) A ≠ A.length * (H.length * m)) : indec m c = true := by
  cases hind : indec m c with
  | true => rfl
  | false =>
    exfalso
    cases all_false _ (splits c) hind with
    | intro sp hsp =>
      have hf : (sp.1.isEmpty || sp.2.isEmpty || !(bal m sp.1 && bal m sp.2)) = false := hsp.2
      cases h1 : sp.1.isEmpty with
      | true => rw [h1] at hf; exact nomatch hf
      | false => cases h2 : sp.2.isEmpty with
        | true => rw [h1, h2] at hf; exact nomatch hf
        | false => cases hA : bal m sp.1 with
          | false => rw [h1, h2, hA] at hf; exact nomatch hf
          | true =>
            have e := bal_hs m H hH sp.1 hA H (fun t ht => ht)
            rw [hsum_gs] at e
            exact hcrit sp.1 sp.2 hsp.1 h1 h2 e

/-- a Bool certificate for avg_indec -/
def unitsOK (m : Nat) (H : List Nat) : Bool := H.all (fun t => Nat.blt t m && Nat.beq (Nat.gcd t m) 1)

def splitOK (m : Nat) (H : List Nat) (sp : List Nat × List Nat) : Bool :=
  sp.1.isEmpty || sp.2.isEmpty || !Nat.beq (gs (D m H) sp.1 + gs (D m H) sp.1) (sp.1.length * (H.length * m))

def avgCheck (m : Nat) (c H : List Nat) : Bool := unitsOK m H && (splits c).all (splitOK m H)

theorem all_mem' {α : Type} (P : α → Bool) : ∀ (l : List α), l.all P = true → ∀ r, r ∈ l → P r = true
  | [], _, _, h => nomatch h
  | x :: l, hl, r, hr => by
    have hx : P x = true ∧ l.all P = true := by
      cases e1 : P x with
      | false => rw [show (x :: l).all P = (P x && l.all P) from rfl, e1] at hl; exact nomatch hl
      | true => rw [show (x :: l).all P = (P x && l.all P) from rfl, e1] at hl; exact ⟨rfl, hl⟩
    cases hr with
    | head => exact hx.1
    | tail _ h' => exact all_mem' P l hx.2 r h'

theorem avg_sound (m : Nat) (c H : List Nat) (h : avgCheck m c H = true) : indec m c = true := by
  have h12 : unitsOK m H = true ∧ (splits c).all (splitOK m H) = true := by
    cases e1 : unitsOK m H with
    | false => rw [show avgCheck m c H = (unitsOK m H && (splits c).all (splitOK m H)) from rfl, e1] at h; exact nomatch h
    | true => rw [show avgCheck m c H = (unitsOK m H && (splits c).all (splitOK m H)) from rfl, e1] at h; exact ⟨rfl, h⟩
  apply avg_indec m c H
  · intro t ht
    have u := all_mem' _ H h12.1 t ht
    cases e1 : Nat.blt t m with
    | false => rw [e1] at u; exact nomatch u
    | true =>
      rw [e1] at u
      exact ⟨Nat.le_of_ble_eq_true e1, Nat.eq_of_beq_eq_true u⟩
  · intro A B hAB hA hB heq
    have u := all_mem' _ _ h12.2 (A, B) hAB
    have u' : (A.isEmpty || B.isEmpty || !Nat.beq (gs (D m H) A + gs (D m H) A) (A.length * (H.length * m))) = true := u
    rw [hA, hB, heq, beq_refl'] at u'
    exact nomatch u'

/-- the m = 72 seed of G510b, certified with H = {t : t mod 36 ∈ ⟨5, 13⟩} ∪ {1} -/
theorem seed72 : indec 72 [2, 10, 50, 54, 64] = true :=
  avg_sound 72 _ [1, 5, 13, 17, 25, 29, 37, 41, 49, 53, 61, 65, 1] rfl

end AvgIndec

#print axioms AvgIndec.gs_addf
#print axioms AvgIndec.hsum_gs
#print axioms AvgIndec.bal_hs
#print axioms AvgIndec.avg_indec
#print axioms AvgIndec.all_mem'
#print axioms AvgIndec.avg_sound
#print axioms AvgIndec.seed72

/-
  lang/GaussP — Gauss's lemma mod p (tool F2 of NFDom): for a prime P = p + 2, if P divides every coefficient of
  q · g then P divides every coefficient of q or every coefficient of g (𝔽_p[y] has no zero divisors).
  Induction on q: if P | q_0, peel it off; if P ∤ q_0, then P | (q g)_0 = q_0 g_0 gives P | g_0, and peeling g_0 off g
  gives the same situation for the tail of g (inner). P | x is decided in ZMod (int_dec).
    DvA P q        P divides every coefficient of q
    castP, int_dec   P ≡ 0 in ℤ/P; P | x or not
    inner          P ∤ q_0, P | q g ⇒ P | g
    prim_mul       P | q g ⇒ P | q ∨ P | g
  Lean 4 core plus lang/EisenCrit, lang/ZPMod; proofs by hand, no axioms.
-/
import lang.EisenCrit
import lang.ZPMod

namespace GaussP

open NumField ZPDeg ZPDeg2 ZPMod FTAChain

/-- P divides every coefficient of q. -/
def DvA (P : Int) (q : ZP) : Prop := ∀ k, Exists fun t : Int => cf q k = P * t

theorem castP (p : Nat) : LibRing.castZ (ZMod.ring (p + 1)) (Int.ofNat (p + 1 + 1)) = (ZMod.ring (p + 1)).zero := by
  show LibRing.castN (ZMod.ring (p + 1)) (p + 1 + 1) = _
  rw [IntCast.castN_mk]
  exact Subtype.ext (ZMod.dv_md_zero (p + 1) _ ⟨1, by lib_nat⟩)

/-- P | x is decidable. -/
theorem int_dec (p : Nat) (x : Int) : (Exists fun u : Int => x = Int.ofNat (p + 1 + 1) * u) ∨
    ((Exists fun u : Int => x = Int.ofNat (p + 1 + 1) * u) → False) :=
  match Nat.decEq (LibRing.castZ (ZMod.ring (p + 1)) x).val (ZMod.ring (p + 1)).zero.val with
  | isTrue h => Or.inl (HasseDavenport.castZ_zero_dvd (p + 1) x (Subtype.ext h))
  | isFalse h => Or.inr (fun ⟨u, hu⟩ => h (congrArg Subtype.val (by
      rw [hu, HasseDavenport.castZ_mul, castP, DetChain.zero_mul'])))

theorem dvA_nil (P : Int) : DvA P [] := fun k => ⟨0, by rw [cf_nil]; lib_int⟩

/-- **P ∤ q_0 and P | q g ⇒ P | g**. -/
theorem inner (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (a : Int) (q' : ZP)
    (ha : (Exists fun u : Int => a = Int.ofNat (p + 1 + 1) * u) → False) :
    ∀ g : ZP, DvA (Int.ofNat (p + 1 + 1)) (mulZ (a :: q') g) → DvA (Int.ofNat (p + 1 + 1)) g
  | [], _ => dvA_nil _
  | b :: g', h =>
    match h 0 with
    | ⟨t, ht⟩ =>
      have hab : a * b = Int.ofNat (p + 1 + 1) * t :=
        (by lib_int : a * b = a * b + 0).trans ((cf_mul_cons a q' (b :: g') 0).symm.trans ht)
      match FermatUnique.int_euclid p hp a b t hab with
      | Or.inl ha' => absurd ha' ha
      | Or.inr ⟨u, hu⟩ =>
        have hg' : DvA (Int.ofNat (p + 1 + 1)) (mulZ (a :: q') g') := fun k =>
          match h (k + 1) with
          | ⟨t1, ht1⟩ => ⟨t1 - u * cf (a :: q') (k + 1), by
              have e := mul_cons_right b g' (a :: q') (k + 1)
              have e2 : cf (mulZ (a :: q') g') k
                  = cf (mulZ (a :: q') (b :: g')) (k + 1) - b * cf (a :: q') (k + 1) := by
                rw [e]
                show cf (mulZ (a :: q') g') k = b * cf (a :: q') (k + 1) + cf (mulZ (a :: q') g') k - b * cf (a :: q') (k + 1)
                lib_int
              rw [e2, ht1, hu]
              lib_int⟩
        have ih := inner p hp a q' ha g' hg'
        fun k => match k with
          | 0 => ⟨u, hu⟩
          | k + 1 => ih k

/-- **Gauss's lemma mod P**: P | q g ⇒ P | q ∨ P | g. -/
theorem prim_mul (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) :
    ∀ q g : ZP, DvA (Int.ofNat (p + 1 + 1)) (mulZ q g) → DvA (Int.ofNat (p + 1 + 1)) q ∨ DvA (Int.ofNat (p + 1 + 1)) g
  | [], _, _ => Or.inl (dvA_nil _)
  | a :: q', g, h =>
    match int_dec p a with
    | Or.inr ha => Or.inr (inner p hp a q' ha g h)
    | Or.inl ⟨u, hu⟩ =>
      have hq' : DvA (Int.ofNat (p + 1 + 1)) (mulZ q' g) := fun k =>
        match h (k + 1) with
        | ⟨t, ht⟩ => ⟨t - u * cf g (k + 1), by
            have e := cf_mul_cons a q' g (k + 1)
            have e2 : cf (mulZ q' g) k = cf (mulZ (a :: q') g) (k + 1) - a * cf g (k + 1) := by
              rw [e]
              show cf (mulZ q' g) k = a * cf g (k + 1) + cf (mulZ q' g) k - a * cf g (k + 1)
              lib_int
            rw [e2, ht, hu]
            lib_int⟩
      match prim_mul p hp q' g hq' with
      | Or.inl hq => Or.inl (fun k => match k with
          | 0 => ⟨u, hu⟩
          | k + 1 => hq k)
      | Or.inr hg => Or.inr hg

end GaussP

#print axioms GaussP.DvA
#print axioms GaussP.castP
#print axioms GaussP.int_dec
#print axioms GaussP.dvA_nil
#print axioms GaussP.inner
#print axioms GaussP.prim_mul

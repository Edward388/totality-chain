/-
  lib/FiveLemma.lean — T46 shared library: the five lemma for finite free modules (matrices acting on vectors).
  Rows A1 →a1 A2 →a2 A3 →a3 A4 →a4 A5 and B1 →b1 B2 →b2 B3 →b3 B4 →b4 B5 (dimensions n_i, m_i),
  verticals f_i : A_i → B_i, all squares commuting on vectors.
    five_inj    f2, f4 injective, f1 onto, rows exact at A3 and B2 ⇒ f3 injective
    five_surj   f2, f4 onto, f5 injective, rows exact at A4 and B3 ⇒ f3 onto
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap
import lib.Connecting

namespace LibFiveLemma
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibConnecting

variable {R : Type} (K : CRing R)

/-- **Five lemma, injective half.** -/
theorem five_inj (n1 n2 n3 n4 m1 m2 m3 m4 : Nat) (a1 a2 a3 b1 b2 b3 f1 f2 f3 f4 : Nat → Nat → R)
    (sq1 : ∀ u i, i < m2 → mvec (toSemi K) n2 f2 (mvec (toSemi K) n1 a1 u) i
      = mvec (toSemi K) m1 b1 (mvec (toSemi K) n1 f1 u) i)
    (sq2 : ∀ w i, i < m3 → mvec (toSemi K) n3 f3 (mvec (toSemi K) n2 a2 w) i
      = mvec (toSemi K) m2 b2 (mvec (toSemi K) n2 f2 w) i)
    (sq3 : ∀ x i, i < m4 → mvec (toSemi K) n4 f4 (mvec (toSemi K) n3 a3 x) i
      = mvec (toSemi K) m3 b3 (mvec (toSemi K) n3 f3 x) i)
    (a2a1 : ∀ u i, i < n3 → mvec (toSemi K) n2 a2 (mvec (toSemi K) n1 a1 u) i = K.zero)
    (exA3 : ∀ x, Ker K n4 n3 a3 x → Img K n3 n2 a2 x)
    (exB2 : ∀ y, Ker K m3 m2 b2 y → Img K m2 m1 b1 y)
    (surj1 : ∀ z, Img K m1 n1 f1 z)
    (inj2 : ∀ w, Ker K m2 n2 f2 w → VEq n2 w (vzero K))
    (inj4 : ∀ x, Ker K m4 n4 f4 x → VEq n4 x (vzero K))
    (x : Nat → R) (hx : Ker K m3 n3 f3 x) : VEq n3 x (vzero K) := by
  have h4 : Ker K n4 n3 a3 x :=
    inj4 _ (fun i hi => (sq3 x i hi).trans (after_cocyc K m3 n3 f3 b3 x hx i))
  obtain ⟨w, hw⟩ := exA3 x h4
  have kb : Ker K m3 m2 b2 (mvec (toSemi K) n2 f2 w) :=
    fun i hi => (sq2 w i hi).symm.trans ((mvec_congr K n3 f3 _ _ hw i).trans (hx i hi))
  obtain ⟨z, hz⟩ := exB2 _ kb
  obtain ⟨u, hu⟩ := surj1 z
  have k2 : Ker K m2 n2 f2 (vadd K w (vneg K (mvec (toSemi K) n1 a1 u))) := fun i hi => by
    rw [mvec_add, mvec_neg, sq1 u i hi, mvec_congr K m1 b1 _ _ hu i, hz i hi]; lib_ring
  have e : VEq n2 w (mvec (toSemi K) n1 a1 u) := fun i hi => eq_of_sub_zero K _ _ (inj2 _ k2 i hi)
  intro i hi
  exact (hw i hi).symm.trans ((mvec_congr K n2 a2 _ _ e i).trans (a2a1 u i hi))

/-- **Five lemma, surjective half.** -/
theorem five_surj (n2 n3 n4 n5 m2 m3 m4 m5 : Nat) (a2 a3 a4 b2 b3 b4 f2 f3 f4 f5 : Nat → Nat → R)
    (sq2 : ∀ w i, i < m3 → mvec (toSemi K) n3 f3 (mvec (toSemi K) n2 a2 w) i
      = mvec (toSemi K) m2 b2 (mvec (toSemi K) n2 f2 w) i)
    (sq3 : ∀ x i, i < m4 → mvec (toSemi K) n4 f4 (mvec (toSemi K) n3 a3 x) i
      = mvec (toSemi K) m3 b3 (mvec (toSemi K) n3 f3 x) i)
    (sq4 : ∀ x i, i < m5 → mvec (toSemi K) n5 f5 (mvec (toSemi K) n4 a4 x) i
      = mvec (toSemi K) m4 b4 (mvec (toSemi K) n4 f4 x) i)
    (b4b3 : ∀ y i, i < m5 → mvec (toSemi K) m4 b4 (mvec (toSemi K) m3 b3 y) i = K.zero)
    (exA4 : ∀ x, Ker K n5 n4 a4 x → Img K n4 n3 a3 x)
    (exB3 : ∀ y, Ker K m4 m3 b3 y → Img K m3 m2 b2 y)
    (surj2 : ∀ y, Img K m2 n2 f2 y)
    (surj4 : ∀ y, Img K m4 n4 f4 y)
    (inj5 : ∀ x, Ker K m5 n5 f5 x → VEq n5 x (vzero K))
    (y : Nat → R) : Img K m3 n3 f3 y := by
  obtain ⟨x4, h4⟩ := surj4 (mvec (toSemi K) m3 b3 y)
  have k5 : Ker K m5 n5 f5 (mvec (toSemi K) n4 a4 x4) :=
    fun i hi => (sq4 x4 i hi).trans ((mvec_congr K m4 b4 _ _ h4 i).trans (b4b3 y i hi))
  obtain ⟨x3, h3⟩ := exA4 x4 (inj5 _ k5)
  have k : Ker K m4 m3 b3 (vadd K y (vneg K (mvec (toSemi K) n3 f3 x3))) := fun i hi => by
    rw [mvec_add, mvec_neg, ← sq3 x3 i hi, mvec_congr K n4 f4 _ _ h3 i, h4 i hi]; lib_ring
  obtain ⟨y2, hy2⟩ := exB3 _ k
  obtain ⟨x2, hx2⟩ := surj2 y2
  refine ⟨vadd K x3 (mvec (toSemi K) n2 a2 x2), fun i hi => ?_⟩
  have t : mvec (toSemi K) m2 b2 y2 i = K.add (y i) (K.neg (mvec (toSemi K) n3 f3 x3 i)) := hy2 i hi
  rw [mvec_add, sq2 x2 i hi, mvec_congr K m2 b2 _ _ hx2 i, t]; lib_ring

end LibFiveLemma

#print axioms LibFiveLemma.five_inj
#print axioms LibFiveLemma.five_surj

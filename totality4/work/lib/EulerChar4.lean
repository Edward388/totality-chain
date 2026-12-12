/-
  lib/EulerChar4.lean — T46 shared library: Euler characteristic of a four-term exact sequence
  0 → A →α B →β C →γ D → 0 (action form). Data: a basis Ea of A (p columns), a basis EI of the middle image
  im β = ker γ (k columns, vectors of C) with lifts LI (β LI = EI), a basis Ed of D (r columns) with lifts
  Ld (γ Ld = Ed). Then B has the basis (α Ea, LI) of size p + k and C has the basis (EI, Ld) of size k + r,
  so dim A − dim B + dim C − dim D = p − (p + k) + (k + r) − r = 0.
    euler_span_B, euler_indep_B    α(Ea u) + LI w spans B and is independent
    euler_span_C, euler_indep_C    EI w + Ld v spans C and is independent
    euler_count                    p + (k + r) = (p + k) + r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibEulerChar4
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

section E
variable (na nb nc nd p k r : Nat) (α β γ Ea EI LI Ed Ld : Nat → Nat → R)

def famB (u w : Nat → R) : Nat → R :=
  vadd K (mvec (toSemi K) na α (mvec (toSemi K) p Ea u)) (mvec (toSemi K) k LI w)
def famC (w v : Nat → R) : Nat → R :=
  vadd K (mvec (toSemi K) k EI w) (mvec (toSemi K) r Ld v)

theorem add_cancel_r (x y : R) (h : K.add x y = K.zero) (hy : y = K.zero) : x = K.zero := by
  have e : x = K.add (K.add x y) (K.neg y) := by lib_ring
  rw [e, h, hy]; lib_ring

/-- **B is spanned by α(Ea u) + LI w.** -/
theorem euler_span_B
    (spanA : ∀ x, ∃ u, VEq na (mvec (toSemi K) p Ea u) x)
    (spanI : ∀ z, Ker K nd nc γ z → ∃ w, VEq nc (mvec (toSemi K) k EI w) z)
    (gb : ∀ y i, i < nd → mvec (toSemi K) nc γ (mvec (toSemi K) nb β y) i = K.zero)
    (liftI : ∀ w i, i < nc → mvec (toSemi K) nb β (mvec (toSemi K) k LI w) i = mvec (toSemi K) k EI w i)
    (exB : ∀ y, Ker K nc nb β y → Img K nb na α y)
    (y : Nat → R) : ∃ u w, VEq nb (famB K na p k α Ea LI u w) y := by
  obtain ⟨w, hw⟩ := spanI (mvec (toSemi K) nb β y) (fun i hi => gb y i hi)
  have hk : Ker K nc nb β (vadd K y (vneg K (mvec (toSemi K) k LI w))) := fun i hi => by
    rw [mvec_add, mvec_neg, liftI w i hi, hw i hi]; lib_ring
  obtain ⟨x, hx⟩ := exB _ hk
  obtain ⟨u, hu⟩ := spanA x
  refine ⟨u, w, fun i hi => ?_⟩
  show K.add (mvec (toSemi K) na α (mvec (toSemi K) p Ea u) i) (mvec (toSemi K) k LI w i) = y i
  rw [mvec_congr K na α _ x hu i, hx i hi]
  show K.add (K.add (y i) (K.neg (mvec (toSemi K) k LI w i))) (mvec (toSemi K) k LI w i) = y i
  lib_ring

/-- **The family on B is independent.** -/
theorem euler_indep_B
    (indA : ∀ u, Ker K na p Ea u → VEq p u (vzero K))
    (indI : ∀ w, Ker K nc k EI w → VEq k w (vzero K))
    (liftI : ∀ w i, i < nc → mvec (toSemi K) nb β (mvec (toSemi K) k LI w) i = mvec (toSemi K) k EI w i)
    (ba : ∀ x i, i < nc → mvec (toSemi K) nb β (mvec (toSemi K) na α x) i = K.zero)
    (injα : ∀ x, Ker K nb na α x → VEq na x (vzero K))
    (u w : Nat → R) (h : VEq nb (famB K na p k α Ea LI u w) (vzero K)) :
    VEq p u (vzero K) ∧ VEq k w (vzero K) := by
  have hw : VEq k w (vzero K) := indI w (fun i hi => by
    have e := mvec_congr K nb β _ _ h i
    rw [mvec_zero] at e
    have e2 : mvec (toSemi K) nb β (famB K na p k α Ea LI u w) i
        = K.add (mvec (toSemi K) nb β (mvec (toSemi K) na α (mvec (toSemi K) p Ea u)) i)
            (mvec (toSemi K) nb β (mvec (toSemi K) k LI w) i) := mvec_add K nb β _ _ i
    rw [e2, ba _ i hi, liftI w i hi] at e
    rw [← e]; lib_ring)
  have hL : ∀ i, mvec (toSemi K) k LI w i = K.zero := fun i =>
    (mvec_congr K k LI w (vzero K) hw i).trans (mvec_zero K k LI i)
  have hα : Ker K nb na α (mvec (toSemi K) p Ea u) := fun i hi =>
    add_cancel_r K _ _ (h i hi) (hL i)
  exact ⟨indA u (fun i hi => injα _ hα i hi), hw⟩

/-- **C is spanned by EI w + Ld v.** -/
theorem euler_span_C
    (spanD : ∀ z, ∃ v, VEq nd (mvec (toSemi K) r Ed v) z)
    (spanI : ∀ z, Ker K nd nc γ z → ∃ w, VEq nc (mvec (toSemi K) k EI w) z)
    (liftD : ∀ v i, i < nd → mvec (toSemi K) nc γ (mvec (toSemi K) r Ld v) i = mvec (toSemi K) r Ed v i)
    (z : Nat → R) : ∃ w v, VEq nc (famC K k r EI Ld w v) z := by
  obtain ⟨v, hv⟩ := spanD (mvec (toSemi K) nc γ z)
  have hk : Ker K nd nc γ (vadd K z (vneg K (mvec (toSemi K) r Ld v))) := fun i hi => by
    rw [mvec_add, mvec_neg, liftD v i hi, hv i hi]; lib_ring
  obtain ⟨w, hw⟩ := spanI _ hk
  refine ⟨w, v, fun i hi => ?_⟩
  show K.add (mvec (toSemi K) k EI w i) (mvec (toSemi K) r Ld v i) = z i
  rw [hw i hi]
  show K.add (K.add (z i) (K.neg (mvec (toSemi K) r Ld v i))) (mvec (toSemi K) r Ld v i) = z i
  lib_ring

/-- **The family on C is independent.** -/
theorem euler_indep_C
    (indD : ∀ v, Ker K nd r Ed v → VEq r v (vzero K))
    (indI : ∀ w, Ker K nc k EI w → VEq k w (vzero K))
    (liftD : ∀ v i, i < nd → mvec (toSemi K) nc γ (mvec (toSemi K) r Ld v) i = mvec (toSemi K) r Ed v i)
    (gI : ∀ w i, i < nd → mvec (toSemi K) nc γ (mvec (toSemi K) k EI w) i = K.zero)
    (w v : Nat → R) (h : VEq nc (famC K k r EI Ld w v) (vzero K)) :
    VEq k w (vzero K) ∧ VEq r v (vzero K) := by
  have hv : VEq r v (vzero K) := indD v (fun i hi => by
    have e := mvec_congr K nc γ _ _ h i
    rw [mvec_zero] at e
    have e2 : mvec (toSemi K) nc γ (famC K k r EI Ld w v) i
        = K.add (mvec (toSemi K) nc γ (mvec (toSemi K) k EI w) i)
            (mvec (toSemi K) nc γ (mvec (toSemi K) r Ld v) i) := mvec_add K nc γ _ _ i
    rw [e2, gI w i hi, liftD v i hi] at e
    rw [← e]; lib_ring)
  have hL : ∀ i, mvec (toSemi K) r Ld v i = K.zero := fun i =>
    (mvec_congr K r Ld v (vzero K) hv i).trans (mvec_zero K r Ld i)
  exact ⟨indI w (fun i hi => add_cancel_r K _ _ (h i hi) (hL i)), hv⟩

end E

/-- **Alternating count: p − (p + k) + (k + r) − r = 0, in additive form.** -/
theorem euler_count (p k r : Nat) : p + (k + r) = (p + k) + r := (Nat.add_assoc p k r).symm

end LibEulerChar4

#print axioms LibEulerChar4.add_cancel_r
#print axioms LibEulerChar4.euler_span_B
#print axioms LibEulerChar4.euler_indep_B
#print axioms LibEulerChar4.euler_span_C
#print axioms LibEulerChar4.euler_indep_C
#print axioms LibEulerChar4.euler_count

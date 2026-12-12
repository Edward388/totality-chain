/-
  lib/HeckePPs.lean — T46 shared library: the representatives z = (A, B, D) of determinant p²(m + 1) with p | A, B, D
  are exactly z = p w for the representatives w of determinant m + 1 (p = q + 2), so
    Σ_z [z valid] [p | A, B, D] G(z) = Σ_w [w valid] G(p w).
    sc, valid_sc, allB_sc, sc_inj     the scaling w ↦ p w and its properties
    lt_of_mul_lt                      k m < k n ⇒ m < n (core's version uses classical axioms)
    sum_sc                            the reindexing
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePPr
import lib.HeckeLattice

namespace LibHeckePPs
open DetChain LibRing LibSum LibSemi LibLegSum LibRelSum LibHeckeBox LibHeckeSum LibHeckePPc LibHeckePPr

def sc (q : Nat) (w : Tri) : Tri := ((q + 2) * w.1, (q + 2) * w.2.1, (q + 2) * w.2.2)

theorem lt_of_mul_lt {k m n : Nat} (h : k * m < k * n) : m < n := by
  cases Nat.lt_or_ge m n with
  | inl hl => exact hl
  | inr hg => exact absurd (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left k hg)) (Nat.lt_irrefl _)

section
variable (q M' N' : Nat) (hNM : (q + 2) * (q + 2) * (M' + 1) = N' + 1)

theorem valid_sc (hNM : (q + 2) * (q + 2) * (M' + 1) = N' + 1) (w : Tri) : validB N' (sc q w) = validB M' w := by
  have hP : 0 < q + 2 := Nat.succ_le_succ (Nat.zero_le (q + 1))
  obtain ⟨A, B, D⟩ := w
  cases hv : validB M' (A, B, D) with
  | true =>
    obtain ⟨hAD, hBD⟩ := valid_spec hv
    dsimp only at hAD hBD
    refine valid_mk ?_ (Nat.mul_lt_mul_of_pos_left hBD hP)
    show (q + 2) * A * ((q + 2) * D) = N' + 1
    rw [← hNM, ← hAD]; lib_nat
  | false =>
    cases hs : validB N' (sc q (A, B, D)) with
    | false => rfl
    | true =>
      obtain ⟨hAD, hBD⟩ := valid_spec hs
      have e : A * D = M' + 1 := by
        apply Nat.eq_of_mul_eq_mul_left hP
        apply Nat.eq_of_mul_eq_mul_left hP
        rw [show (q + 2) * ((q + 2) * (M' + 1)) = (q + 2) * (q + 2) * (M' + 1) by lib_nat, hNM, ← hAD]
        show (q + 2) * ((q + 2) * (A * D)) = (q + 2) * A * ((q + 2) * D)
        lib_nat
      rw [valid_mk e (lt_of_mul_lt hBD)] at hv
      exact Bool.noConfusion hv

theorem allB_sc (w : Tri) : allB q (sc q w).1 (sc q w).2.1 (sc q w).2.2 = true := by
  have hP : 0 < q + 2 := Nat.succ_le_succ (Nat.zero_le (q + 1))
  have c : ∀ a, LibIntDvdB.idvB (q + 2) (((q + 2) * a : Nat) : Int) = true := fun a =>
    LibIntDvdB.idvB_complete _ hP _ (dv_of_nat _ _ ⟨a, rfl⟩)
  show (LibIntDvdB.idvB (q + 2) (((q + 2) * w.1 : Nat) : Int) && (LibIntDvdB.idvB (q + 2) (((q + 2) * w.2.1 : Nat) : Int)
    && LibIntDvdB.idvB (q + 2) (((q + 2) * w.2.2 : Nat) : Int))) = true
  rw [c, c, c]; rfl

theorem sc_inj {w w' : Tri} (h : sc q w = sc q w') : w = w' := by
  have hP : 0 < q + 2 := Nat.succ_le_succ (Nat.zero_le (q + 1))
  obtain ⟨a, b, d⟩ := w
  obtain ⟨a', b', d'⟩ := w'
  have e1 : (q + 2) * a = (q + 2) * a' := congrArg (fun t : Tri => t.1) h
  have e2 : (q + 2) * b = (q + 2) * b' := congrArg (fun t : Tri => t.2.1) h
  have e3 : (q + 2) * d = (q + 2) * d' := congrArg (fun t : Tri => t.2.2) h
  rw [Nat.eq_of_mul_eq_mul_left hP e1, Nat.eq_of_mul_eq_mul_left hP e2, Nat.eq_of_mul_eq_mul_left hP e3]

theorem sc_of_allB (A B D : Nat) (h : allB q A B D = true) : ∃ w : Tri, (A, B, D) = sc q w := by
  obtain ⟨a, ha⟩ := nat_of_dv _ _ (LibIntDvdB.idvB_sound _ _ (LibHeckeSum.and_l h))
  obtain ⟨b, hb⟩ := nat_of_dv _ _ (LibIntDvdB.idvB_sound _ _ (LibHeckeSum.and_l (LibHeckeSum.and_r h)))
  obtain ⟨d, hd⟩ := nat_of_dv _ _ (LibIntDvdB.idvB_sound _ _ (LibHeckeSum.and_r (LibHeckeSum.and_r h)))
  exact ⟨(a, b, d), by rw [ha, hb, hd]; rfl⟩

variable {R : Type} (K : CSemi R)

/-- **Reindexing the p-divisible representatives.** -/
theorem sum_sc (hNM : (q + 2) * (q + 2) * (M' + 1) = N' + 1) (G : Tri → R) :
    sum K (fun z => K.mul (indK K (validB N' z)) (K.mul (indK K (allB q z.1 z.2.1 z.2.2)) (G z))) (box (N' + 2))
      = sum K (fun w => K.mul (indK K (validB M' w)) (G (sc q w))) (box (M' + 2)) := by
  symm
  refine rel_sum' K (fun w z => decide (z = sc q w)) (box (M' + 2)) (box (N' + 2)) _ _ (fun w => ?_) (fun z => ?_)
    (fun w z h => ?_)
  · cases hv : validB M' w with
    | false => show K.mul _ (K.mul K.zero _) = K.mul K.zero _; rw [K.zero_mul, LibSemi.mul_zero' K]
    | true =>
      have hb := in_box ((valid_sc q M' N' hNM w).trans hv)
      rw [onehot_box K (N' + 2) _ _ _ hb.1 hb.2.1 hb.2.2]; exact K.one_mul _
  · obtain ⟨A, B, D⟩ := z
    cases hv : validB N' (A, B, D) with
    | false => show K.mul _ (K.mul K.zero _) = K.mul K.zero _; rw [K.zero_mul, LibSemi.mul_zero' K]
    | true =>
      cases ha : allB q A B D with
      | false => show K.mul _ (K.mul K.one (K.mul K.zero _)) = K.mul K.one (K.mul K.zero _); rw [K.zero_mul, LibSemi.mul_zero' K, LibSemi.mul_zero' K]
      | true =>
        obtain ⟨w0, hw0⟩ := sc_of_allB q A B D ha
        have hv0 : validB M' w0 = true := (valid_sc q M' N' hNM w0).symm.trans (hw0 ▸ hv)
        have hb := in_box hv0
        rw [sum_ext K _ (fun w => indK K (decide (w = w0))) (fun w => by
          cases hd : decide (w = w0) with
          | true => rw [of_decide_eq_true hd, ← hw0]; exact congrArg (indK K) (decide_eq_true rfl)
          | false => exact congrArg (indK K) (decide_eq_false (fun e =>
              absurd (sc_inj q (hw0.symm.trans e).symm) (of_decide_eq_false hd)))),
          onehot_box K (M' + 2) _ _ _ hb.1 hb.2.1 hb.2.2]
        exact K.one_mul _
  · have e := of_decide_eq_true h
    subst e
    show _ = K.mul (indK K (validB N' (sc q w))) (K.mul (indK K (allB q (sc q w).1 (sc q w).2.1 (sc q w).2.2)) (G (sc q w)))
    rw [valid_sc q M' N' hNM w, allB_sc q w]
    show _ = K.mul _ (K.mul K.one _)
    rw [K.one_mul]
end

section
open LibHamSplit LibSL2Z LibHeckeLattice LibCastZ
variable {V : Type} (K : CRing V)

def scl (c : V) (ω : V × V) : V × V := (K.mul c ω.1, K.mul c ω.2)

/-- Scaling a representative by p scales the lattice basis by p. -/
theorem actC_sc (q : Nat) (w : Tri) (ω : V × V) :
    actC K (Ut (sc q w)) ω = scl K (castZ K ((q + 2 : Nat) : Int)) (actC K (Ut w) ω) := by
  have c : ∀ a : Nat, castZ K (((q + 2) * a : Nat) : Int) = K.mul (castZ K ((q + 2 : Nat) : Int)) (castZ K (a : Int)) :=
    fun a => by rw [Int.natCast_mul, castZ_mul]
  refine Prod.ext ?_ ?_
  · show K.add (K.mul (castZ K (((q + 2) * w.1 : Nat) : Int)) ω.1) (K.mul (castZ K (((q + 2) * w.2.1 : Nat) : Int)) ω.2)
      = K.mul (castZ K ((q + 2 : Nat) : Int)) (K.add (K.mul (castZ K (w.1 : Int)) ω.1) (K.mul (castZ K (w.2.1 : Int)) ω.2))
    rw [c, c]; lib_ring
  · show K.add (K.mul (castZ K Z.zero) ω.1) (K.mul (castZ K (((q + 2) * w.2.2 : Nat) : Int)) ω.2)
      = K.mul (castZ K ((q + 2 : Nat) : Int)) (K.add (K.mul (castZ K Z.zero) ω.1) (K.mul (castZ K (w.2.2 : Int)) ω.2))
    rw [c, show castZ K Z.zero = K.zero from rfl]; lib_ring

/-- **The T_p T_(p^k) recursion in standard form**: T_p T_n f = T_(pn) f + p · T_(n/p) (f ∘ p). -/
theorem hecke_pp_std (q M' n' N' : Nat) (hn : (q + 2) * (M' + 1) = n' + 1) (hN : (q + 2) * (n' + 1) = N' + 1)
    (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (hpp : ∀ d, d ∣ N' + 1 → ¬ (q + 2) ∣ d → d = 1)
    (f : V × V → V) (hfT : ∀ b ω, f (actC K (LibSL2Elem.e12 Z b) ω) = f ω) (ω : V × V) :
    Tlat K (q + 1) (fun w => Tlat K n' f w) ω
      = K.add (Tlat K N' f ω)
          (sum (toSemi K) (fun _ => Tlat K M' (fun w => f (scl K (castZ K ((q + 2 : Nat) : Int)) w)) ω) (rng (q + 2))) := by
  have hNM : (q + 2) * (q + 2) * (M' + 1) = N' + 1 := by rw [← hN, ← hn]; lib_nat
  rw [hecke_pp K q n' N' hN hP hpp f hfT ω]
  refine congrArg (K.add _) ?_
  rw [sum_ext (toSemi K) _ (fun z => (toSemi K).mul (indK (toSemi K) (validB N' z)) ((toSemi K).mul (indK (toSemi K) (allB q z.1 z.2.1 z.2.2))
      (sum (toSemi K) (fun _ => f (actC K (Ut z) ω)) (rng (q + 2))))) (fun z => by
      show (toSemi K).mul _ ((toSemi K).mul (sum (toSemi K) _ _) _) = (toSemi K).mul _ ((toSemi K).mul _ (sum (toSemi K) _ _))
      rw [sum_mul, mul_sum, mul_sum, mul_sum]),
    sum_sc q M' N' (toSemi K) hNM]
  unfold Tlat
  rw [sum_ext (toSemi K) _ (fun w => sum (toSemi K) (fun _ => K.mul (indK (toSemi K) (validB M' w))
      (f (scl K (castZ K ((q + 2 : Nat) : Int)) (actC K (Ut w) ω)))) (rng (q + 2))) (fun w => by
      rw [show K.mul (indK (toSemi K) (validB M' w)) _ = (toSemi K).mul (indK (toSemi K) (validB M' w)) _ from rfl, mul_sum]
      exact sum_ext (toSemi K) _ _ (fun _ => by rw [actC_sc]) _),
    sum_swap]
end

end LibHeckePPs

#print axioms LibHeckePPs.lt_of_mul_lt
#print axioms LibHeckePPs.valid_sc
#print axioms LibHeckePPs.allB_sc
#print axioms LibHeckePPs.sc_inj
#print axioms LibHeckePPs.sc_of_allB
#print axioms LibHeckePPs.sum_sc
#print axioms LibHeckePPs.actC_sc
#print axioms LibHeckePPs.hecke_pp_std

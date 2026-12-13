/-
  lib/TlatTrBp.lean — T46 shared library: the trace from Gamma_0(N p) to Gamma_0(N) (lib/TlatTrace2) of B_p h for a
  Gamma_0(N)-invariant h is the lattice Hecke operator T_p h (lib/HeckeLattice.Tlat with n + 1 = p), p prime,
  N u − p v = 1. The p + 1 matrices diag(p, 1) Rep_i are matched with the p + 1 representatives U_x of determinant p:
  diag(p, 1) Rep_i = g U_x with g ∈ Gamma_0(N) exactly when p divides every entry of diag(p, 1) Rep_i adj(U_x), and for
  U_x = diag(p, 1) or [[1, B], [0, p]] this is the TlatTrace2 relation for the row (0, −1) or (1, B).
    idvB_pmul, shape          p | p e; a valid x of determinant p is (p, 0, 1) or (1, B, p)
    div_row                   the divisibility of diag(p,1) Rep_i adj(U_x) is the TlatTrace2 relation
    tr_bp                     Tr (B_p h) = T_p h
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatALTn
import lib.TlatTrConst

namespace LibTlatTrBp
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeLattice
  LibGamma0 LibHeckeAct LibHeckeSum LibHeckeBox LibTlatBd LibTlatTrace2 LibTlatALTn LibTlatTnFricke

theorem idvB_pmul (q : Nat) (e : Int) : LibIntDvdB.idvB (q + 2) (Z.mul ((q + 2 : Nat) : Int) e) = true :=
  LibIntDvdB.idvB_complete _ (Nat.zero_lt_succ _) _ ⟨e, rfl⟩

theorem idvB_congr (q : Nat) {a b : Int} (h : a = b) : LibIntDvdB.idvB (q + 2) a = LibIntDvdB.idvB (q + 2) b := by rw [h]

/-- A valid triple of determinant p is (p, 0, 1) or (1, B, p). -/
theorem shape (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (A B D : Nat) (h : validB (q + 1) (A, B, D) = true) :
    (A = q + 2 ∧ B = 0 ∧ D = 1) ∨ (A = 1 ∧ D = q + 2) := by
  obtain ⟨hAD, hB⟩ := valid_spec h
  have hAD' : A * D = q + 2 := hAD
  cases hP A ⟨D, hAD'.symm⟩ with
  | inl hA =>
    subst hA
    exact Or.inr ⟨rfl, by rw [← hAD', Nat.one_mul]⟩
  | inr hA =>
    subst hA
    have hD : D = 1 := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) (hAD'.trans (Nat.mul_one _).symm)
    subst hD
    have hB0 : B = 0 := by
      cases B with
      | zero => rfl
      | succ b => exact absurd hB (Nat.not_succ_le_zero b ∘ Nat.le_of_succ_le_succ)
    exact Or.inl ⟨rfl, hB0, rfl⟩

/-- The scaled representative diag(p, 1) Rep_i. -/
def DR (q : Nat) (c : Int) (i : Nat) : M2 Int := mmul Z (U (q + 2) 0 1) (Rep c i)

theorem det_DR (q : Nat) (c : Int) (i : Nat) : det2 Z (DR q c i) = (((q + 1) + 1 : Nat) : Int) := by
  unfold DR
  rw [det_mul, det_U, det_rep]
  show Z.mul (((q + 2) * 1 : Nat) : Int) Z.one = (((q + 2) : Nat) : Int)
  rw [Nat.mul_one]; lib_ring

theorem mat1 (q : Nat) (r0 r1 r2 r3 : Int) :
    mmul Z (mmul Z (U (q + 2) 0 1) ⟨r0, r1, r2, r3⟩) (adj2 Z (Ut (q + 2, 0, 1)))
      = ⟨Z.mul ((q + 2 : Nat) : Int) r0, Z.mul ((q + 2 : Nat) : Int) (Z.mul ((q + 2 : Nat) : Int) r1), r2,
         Z.mul ((q + 2 : Nat) : Int) r3⟩ := by
  rw [show U (q + 2) 0 1 = (⟨((q + 2 : Nat) : Int), Z.zero, Z.zero, Z.one⟩ : M2 Int) from rfl,
    show Ut (q + 2, 0, 1) = (⟨((q + 2 : Nat) : Int), Z.zero, Z.zero, Z.one⟩ : M2 Int) from rfl]
  apply m2_ext <;> (dsimp only [mmul, adj2] <;> lib_ring)

theorem mat2 (q B : Nat) (r0 r1 r2 r3 : Int) :
    mmul Z (mmul Z (U (q + 2) 0 1) ⟨r0, r1, r2, r3⟩) (adj2 Z (Ut (1, B, q + 2)))
      = ⟨Z.mul ((q + 2 : Nat) : Int) (Z.mul ((q + 2 : Nat) : Int) r0),
         Z.mul ((q + 2 : Nat) : Int) (Z.add r1 (Z.neg (Z.mul (B : Int) r0))),
         Z.mul ((q + 2 : Nat) : Int) r2, Z.add r3 (Z.neg (Z.mul (B : Int) r2))⟩ := by
  rw [show U (q + 2) 0 1 = (⟨((q + 2 : Nat) : Int), Z.zero, Z.zero, Z.one⟩ : M2 Int) from rfl,
    show Ut (1, B, q + 2) = (⟨Z.one, (B : Int), Z.zero, ((q + 2 : Nat) : Int)⟩ : M2 Int) from rfl]
  apply m2_ext <;> (dsimp only [mmul, adj2] <;> lib_ring)

/-- **Divisibility = TlatTrace2 relation** for x = (p, 0, 1): row (0, −1). -/
theorem div_row1 (q : Nat) (c : Int) (i : Nat) :
    divAll (q + 2) (mmul Z (DR q c i) (adj2 Z (Ut (q + 2, 0, 1)))) = relv q c Z.zero (Z.neg Z.one) i := by
  unfold DR relv
  generalize Rep c i = R
  obtain ⟨r0, r1, r2, r3⟩ := R
  rw [mat1]
  show (LibIntDvdB.idvB (q + 2) (Z.mul ((q + 2 : Nat) : Int) r0) && (LibIntDvdB.idvB (q + 2) (Z.mul ((q + 2 : Nat) : Int) (Z.mul ((q + 2 : Nat) : Int) r1))
    && (LibIntDvdB.idvB (q + 2) r2 && LibIntDvdB.idvB (q + 2) (Z.mul ((q + 2 : Nat) : Int) r3)))) = _
  rw [idvB_pmul, idvB_pmul, idvB_pmul, Bool.true_and, Bool.true_and, Bool.and_true]
  exact idvB_congr q (by show r2 = Z.add (Z.mul Z.zero r3) (Z.neg (Z.mul (Z.neg Z.one) r2)); lib_ring)

/-- **Divisibility = TlatTrace2 relation** for x = (1, B, p): row (1, B). -/
theorem div_row2 (q B : Nat) (c : Int) (i : Nat) :
    divAll (q + 2) (mmul Z (DR q c i) (adj2 Z (Ut (1, B, q + 2)))) = relv q c Z.one (B : Int) i := by
  unfold DR relv
  generalize Rep c i = R
  obtain ⟨r0, r1, r2, r3⟩ := R
  rw [mat2]
  show (LibIntDvdB.idvB (q + 2) (Z.mul ((q + 2 : Nat) : Int) (Z.mul ((q + 2 : Nat) : Int) r0))
    && (LibIntDvdB.idvB (q + 2) (Z.mul ((q + 2 : Nat) : Int) (Z.add r1 (Z.neg (Z.mul (B : Int) r0))))
    && (LibIntDvdB.idvB (q + 2) (Z.mul ((q + 2 : Nat) : Int) r2) && LibIntDvdB.idvB (q + 2) (Z.add r3 (Z.neg (Z.mul (B : Int) r2)))))) = _
  rw [idvB_pmul, idvB_pmul, idvB_pmul, Bool.true_and, Bool.true_and, Bool.true_and]
  exact idvB_congr q (by show _ = Z.add (Z.mul Z.one r3) (Z.neg (Z.mul (B : Int) r2)); lib_ring)

/-- Lower-left parameter of Rep_i. -/
def rcU (u : Int) : Nat → Int
  | 0 => Z.zero
  | _ + 1 => u

theorem dr_m10 (q : Nat) (N u : Int) (i : Nat) : (DR q (Z.mul N u) i).m10 = Z.mul N (rcU u i) := by
  show Z.add (Z.mul Z.zero (Rep (Z.mul N u) i).m00) (Z.mul Z.one (Rep (Z.mul N u) i).m10) = _
  cases i with
  | zero => show Z.add (Z.mul Z.zero Z.one) (Z.mul Z.one Z.zero) = Z.mul N Z.zero; lib_ring
  | succ j => show Z.add (Z.mul Z.zero Z.one) (Z.mul Z.one (Z.mul N u)) = Z.mul N u; lib_ring

section
variable {V : Type} (K : CRing V)

/-- **Trace of B_p**: Tr (B_p h) = T_p h for Gamma_0(N)-invariant h (p prime, N u − p v = 1). -/
theorem tr_bp (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (h : V × V → V)
    (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω) (ω : V × V) :
    Tr2 K q (Z.mul N u) (Bd K (q + 2) h) ω = Tlat K (q + 1) h ω := by
  show sum (toSemi K) (fun i => h (actC K (U (q + 2) 0 1) (actC K (Rep (Z.mul N u) i) ω))) (rng (q + 3))
    = sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB (q + 1) x)) (h (actC K (Ut x) ω))) (box (q + 1 + 2))
  rw [sum_ext (toSemi K) _ (fun i => h (actC K (DR q (Z.mul N u) i) ω)) (fun i => by
    show h (actC K (U (q + 2) 0 1) (actC K (Rep (Z.mul N u) i) ω)) = h (actC K (mmul Z (U (q + 2) 0 1) (Rep (Z.mul N u) i)) ω)
    rw [actC_mul])]
  refine rel_sum' (toSemi K)
    (fun i x => validB (q + 1) x && divAll (q + 1 + 1) (mmul Z (DR q (Z.mul N u) i) (adj2 Z (Ut x))))
    (rng (q + 3)) (box (q + 1 + 2)) _ _ (fun i => ?_) (fun x => ?_) (fun i x hr => ?_)
  · rw [count_P (q + 1) (DR q (Z.mul N u) i) (det_DR q _ i) (toSemi K)]
    show K.mul K.one _ = _; lib_ring
  · obtain ⟨A, B, D⟩ := x
    cases hv : validB (q + 1) (A, B, D) with
    | false =>
      rw [show indK (toSemi K) false = K.zero from rfl]
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _; lib_ring
    | true =>
      have hs : sum (toSemi K) (fun i => indK (toSemi K)
          (true && divAll (q + 1 + 1) (mmul Z (DR q (Z.mul N u) i) (adj2 Z (Ut (A, B, D))))))
          (rng (q + 3)) = K.one := by
        rcases shape q hP A B D hv with ⟨hA, hB, hD⟩ | ⟨hA, hD⟩
        · subst hA; subst hB; subst hD
          rw [sum_ext (toSemi K) _ (fun i => indK (toSemi K) (relv q (Z.mul N u) Z.zero (Z.neg Z.one) i)) (fun i => by
            show indK (toSemi K) (true && divAll (q + 2) (mmul Z (DR q (Z.mul N u) i) (adj2 Z (Ut (q + 2, 0, 1))))) = _
            rw [Bool.true_and, div_row1])]
          exact count K q hP N u v h1 _ _ (Z.neg Z.one) Z.zero
            (by show Z.add (Z.mul (Z.neg Z.one) (Z.neg Z.one)) (Z.neg (Z.mul Z.zero Z.zero)) = Z.one; lib_ring)
        · subst hA; subst hD
          rw [sum_ext (toSemi K) _ (fun i => indK (toSemi K) (relv q (Z.mul N u) Z.one (B : Int) i)) (fun i => by
            show indK (toSemi K) (true && divAll (q + 2) (mmul Z (DR q (Z.mul N u) i) (adj2 Z (Ut (1, B, q + 2))))) = _
            rw [Bool.true_and, div_row2])]
          exact count K q hP N u v h1 _ _ Z.zero (Z.neg Z.one)
            (by show Z.add (Z.mul Z.zero (B : Int)) (Z.neg (Z.mul (Z.neg Z.one) Z.one)) = Z.one; lib_ring)
      have key : ∀ T : V, (toSemi K).mul (sum (toSemi K) (fun i => indK (toSemi K)
          (true && divAll (q + 1 + 1) (mmul Z (DR q (Z.mul N u) i) (adj2 Z (Ut (A, B, D))))))
          (rng (q + 3))) T = T := fun T => by rw [hs]; show K.mul K.one T = T; lib_ring
      exact key _
  · have hv := and_l hr
    obtain ⟨g, hg, e⟩ := rel_of_div (DR q (Z.mul N u) i) (det_DR q _ i) hv (and_r hr)
    have huv : Z.add (Z.mul (Z.neg v) ((q + 1 + 1 : Nat) : Int)) (Z.mul u N) = Z.one := by
      rw [← h1]; show _ = Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 1 + 1 : Nat) : Int) v)); lib_ring
    have hg0 := g0_P (q + 1) N (rcU u i) (Z.neg v) u huv (DR q (Z.mul N u) i) (dr_m10 q N u i) x hv g hg e
    show h (actC K (DR q (Z.mul N u) i) ω) = K.mul (indK (toSemi K) (validB (q + 1) x)) (h (actC K (Ut x) ω))
    rw [hv, e, actC_mul, hh g hg0]
    show _ = K.mul K.one _; lib_ring
end

end LibTlatTrBp

#print axioms LibTlatTrBp.idvB_pmul
#print axioms LibTlatTrBp.idvB_congr
#print axioms LibTlatTrBp.shape
#print axioms LibTlatTrBp.det_DR
#print axioms LibTlatTrBp.mat1
#print axioms LibTlatTrBp.mat2
#print axioms LibTlatTrBp.div_row1
#print axioms LibTlatTrBp.div_row2
#print axioms LibTlatTrBp.dr_m10
#print axioms LibTlatTrBp.tr_bp

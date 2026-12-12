/-
  ym/SUTrace — T45, G35b-2 (step D2m): for a unit SU(2) pair u = (a, b) (|a|² + |b|² = 1) over an ordered field,
  the trace of the degree-n representation matrix is the SU(2) character: T_n(toM2 u) = (χ_n(2 Re a), 0), χ_n = ChiBound.c.
  Lean 4 core only, no axioms.
-/
import ym.SUInv
import ym.IsPoly
import ym.SUM2

namespace SUTrace

open DetChain LibRing LibSum Homog HomogId MatTrace ChebSum ConjComp TPoly CxPair YMChain

variable {R : Type} (K : CRing R) (O : ORing K) (F : OField.OF K O)

abbrev CK := CxRing.ring K

theorem mem_map_inv {A B : Type} {f : A → B} {x : B} : ∀ {l : List A}, x ∈ l.map f → ∃ a, a ∈ l ∧ x = f a
  | _ :: _, List.Mem.head _ => ⟨_, List.Mem.head _, rfl⟩
  | _ :: l, List.Mem.tail _ h => by
    obtain ⟨a, ha, e⟩ := mem_map_inv (l := l) h
    exact ⟨a, List.Mem.tail _ ha, e⟩

theorem T_SU (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u : SU R) (hu : snrm K u = K.one) (n : Nat) :
    MatTrace.T (CK K) (SUM2.toM2 K u) n = (ChiBound.c K (K.add u.1.1 u.1.1) n, K.zero) := by
  let c : Cx R := (K.add K.one (K.mul u.2.1 u.2.1), K.zero)
  have hI := IdThmC.idThm_C K O h1 h10 n
  have hinv' : ∀ x, x ∈ IdThmC.ptsC K (n + 1) →
      ∃ w, (CK K).mul (ps (CK K) ((CK K).add (SUM2.toM2 K u).p2 c) x) w = (CK K).one := by
    intro x hx
    obtain ⟨r, hr, ex⟩ := mem_map_inv hx
    obtain ⟨j, _, er⟩ := IdThmR.mem_map_rng hr
    rw [ex, er]
    obtain ⟨q0, qn⟩ := SUInv.quad_pos K O h1 h10 u.2.1
    have ez : (ps (CK K) ((CK K).add (SUM2.toM2 K u).p2 c) (SU2Char.cN K j, K.zero)).1 = K.add (SU2Char.cN K j) (K.add K.one (K.add u.2.1 (K.mul u.2.1 u.2.1))) := by
      show (cadd K (cmul K (K.one, K.zero) (SU2Char.cN K j, K.zero)) (cadd K u.2 (K.add K.one (K.mul u.2.1 u.2.1), K.zero))).1 = _
      dsimp only [cadd, cmul]; lib_ring
    have cj := SU2CharExp.cN_nn K O h1 j
    have z0 : O.le K.zero (ps (CK K) ((CK K).add (SUM2.toM2 K u).p2 c) (SU2Char.cN K j, K.zero)).1 := by
      rw [ez]; have := O.add_le_add _ _ _ _ cj q0; rw [K.zero_add] at this; exact this
    have zn : (ps (CK K) ((CK K).add (SUM2.toM2 K u).p2 c) (SU2Char.cN K j, K.zero)).1 ≠ K.zero := by
      intro e
      rw [ez] at e
      have l : O.le (K.add K.one (K.add u.2.1 (K.mul u.2.1 u.2.1))) K.zero := by
        have := O.add_le_add _ _ _ _ cj (O.le_refl (K.add K.one (K.add u.2.1 (K.mul u.2.1 u.2.1))))
        rw [K.zero_add, e] at this; exact this
      exact qn (O.le_antisymm _ _ l q0)
    exact SUInv.cx_inv K O F _ z0 zn
  rw [TraceCheb.trace_cheb (CK K) n _ hI (SUM2.toM2 K u) c hinv']
  have ht : tr (CK K) (SUM2.toM2 K u) = (K.add u.1.1 u.1.1, K.zero) := by
    show cadd K u.1 (cconj K u.1) = _; dsimp only [cadd, cconj]; congr 1; lib_ring
  have hd : (CK K).neg (det (CK K) (SUM2.toM2 K u)) = (K.neg K.one, K.zero) := by
    have : snrm K u = K.add (K.add (K.mul u.1.1 u.1.1) (K.mul u.1.2 u.1.2)) (K.add (K.mul u.2.1 u.2.1) (K.mul u.2.2 u.2.2)) := rfl
    show cneg K (cadd K (cmul K u.1 (cconj K u.1)) (cneg K (cmul K (cneg K (cconj K u.2)) u.2))) = _
    rw [← hu, this]
    dsimp only [cneg, cadd, cmul, cconj]; congr 1 <;> lib_ring
  rw [ht, hd, SReal.S_real, SReal.S_chi]

end SUTrace

#print axioms SUTrace.T_SU

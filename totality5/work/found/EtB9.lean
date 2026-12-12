/-
  T209 (Lawvere–Mitchell), direction B, part 9. found/EtB9 — the axiom of
  infinity for candidate sets of an ETCS model: by recursion on the natural
  numbers object, π : N → P N with π(0) = ∅ and π(n + 1) = π(n) ∪ {n}
  (recursion on N × P N; its first component is the identity). The graph
  on N with m → n iff m ∈ π(n) gives the von Neumann numerals; collecting
  all of them gives ω, which contains ∅ and is closed under x ↦ x ∪ {x};
  by induction on N (for internal subsets) the numerals graph is
  well-founded.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtB8

namespace Found

namespace ETB

namespace ETCS

variable (E : ETCS)

theorem pred_map (K : CP.Classical') : ∃ π : E.Hom E.N (P E E.N),
    (∀ m, Mem E m (E.comp π E.zN) → False) ∧
    ∀ n m, Mem E m (E.comp π (E.comp E.sN n)) ↔ Mem E m (E.comp π n) ∨ m = n := by
  match comprE E K (Γ := []) (A := E.N) .bot () with
  | ⟨e, he⟩ =>
  match test1 E K (C := E.prod (E.prod E.N (P E E.N)) E.N)
      (.or (memT E (.ap E.p2 (.var .z)) (.ap E.p2 (.ap E.p1 (.var .z)))) (.eq (.ap E.p2 (.var .z)) (.ap E.p1 (.ap E.p1 (.var .z))))) with
  | ⟨χ, hχ⟩ =>
  match compr E (C := E.prod E.N (P E E.N)) (A := E.N) ⟨χ, fun p => (hχ p).symm⟩ with
  | ⟨g, hg⟩ =>
  have gm : ∀ c m, Mem E m (E.comp g c) ↔ Mem E m (E.comp E.p2 c) ∨ m = E.comp E.p1 c := fun c m => (hg c m).trans (by
    show E.comp E.ev (E.pair (E.comp E.p2 (E.comp E.p1 (E.pair c m))) (E.comp E.p2 (E.pair c m))) = E.tru ∨
      E.comp E.p2 (E.pair c m) = E.comp E.p1 (E.comp E.p1 (E.pair c m)) ↔ _
    rw [E.p1_pair, E.p2_pair]; exact Iff.rfl)
  let f : E.Hom (E.prod E.N (P E E.N)) (E.prod E.N (P E E.N)) := E.pair (E.comp E.sN E.p1) g
  let u := E.nrec (E.pair E.zN e) f
  have p1u : E.comp E.p1 u = E.id E.N := by
    have a : E.comp E.p1 u = E.nrec E.zN E.sN := E.rec_u _ _ _
      (by rw [← E.assoc, E.rec_z, E.p1_pair])
      (by rw [← E.assoc, E.rec_s, E.assoc, E.p1_pair, ← E.assoc])
    have b : E.id E.N = E.nrec E.zN E.sN := E.rec_u _ _ _ (E.id_l _) (by rw [E.id_l, E.id_r])
    rw [a, b]
  have un : ∀ n : E.Hom E.one E.N, E.comp u n = E.pair n (E.comp (E.comp E.p2 u) n) := fun n => by
    rw [E.pair_u (E.comp u n), E.assoc E.p1 u n, p1u, E.id_l, E.assoc E.p2 u n]
  refine ⟨E.comp E.p2 u, fun m hm => (he m).1 (by
      have : E.comp (E.comp E.p2 u) E.zN = e := by rw [← E.assoc, E.rec_z, E.p2_pair]
      rw [this] at hm; exact hm), fun n m => ?_⟩
  have h : E.comp (E.comp E.p2 u) (E.comp E.sN n) = E.comp g (E.comp u n) := by
    rw [← E.assoc, E.assoc u, E.rec_s, ← E.assoc, E.assoc E.p2, E.p2_pair]
  rw [h]
  exact (gm _ m).trans (by rw [un n, E.p1_pair, E.p2_pair])

/-- the numerals graph -/
def omG (π : E.Hom E.N (P E E.N)) : Gr E := ⟨E.N, E.comp E.ev (E.pair (E.comp π E.p2) E.p1)⟩

theorem omG_edge (π : E.Hom E.N (P E E.N)) (m n : E.Hom E.one E.N) : Edge E (omG E π) m n ↔ Mem E m (E.comp π n) := by
  show E.comp (E.comp E.ev (E.pair (E.comp π E.p2) E.p1)) (E.pair m n) = E.tru ↔ _
  rw [← E.assoc, pair_comp, ← E.assoc, E.p2_pair, E.p1_pair]
  exact Iff.rfl

/-- induction on N -/
theorem nno_ind (K : CP.Classical') (T : E.Hom E.one (P E E.N)) (h0 : Mem E E.zN T)
    (hs : ∀ n, Mem E n T → Mem E (E.comp E.sN n) T) : ∀ n, Mem E n T := by
  match sub_obj E (Q := fun n => Mem E n T) (int_of_test E (C := E.N) (φ := memT E (.var .z) (.cst T)) K) with
  | ⟨S, m, mm, hm, fm⟩ =>
  match (hm E.zN).1 h0 with
  | ⟨z', hz'⟩ =>
  match fm (E.comp E.sN m) (fun b => by
      rw [← E.assoc]; exact hs _ ((hm _).2 ⟨b, rfl⟩)) with
  | ⟨s', hs'⟩ =>
  have hid : E.comp m (E.nrec z' s') = E.id E.N := by
    have a : E.comp m (E.nrec z' s') = E.nrec E.zN E.sN := E.rec_u _ _ _
      (by rw [← E.assoc, E.rec_z, hz'])
      (by rw [← E.assoc, E.rec_s, E.assoc, hs', ← E.assoc])
    have b : E.id E.N = E.nrec E.zN E.sN := E.rec_u _ _ _ (E.id_l _) (by rw [E.id_l, E.id_r])
    rw [a, b]
  intro n
  exact (hm n).2 ⟨E.comp (E.nrec z' s') n, by rw [E.assoc, hid, E.id_l]⟩

/-- the numerals graph is well-founded -/
theorem omG_wf (K : CP.Classical') (π : E.Hom E.N (P E E.N)) (h0 : ∀ m, Mem E m (E.comp π E.zN) → False)
    (hs : ∀ n m, Mem E m (E.comp π (E.comp E.sN n)) ↔ Mem E m (E.comp π n) ∨ m = n) : WFG E (omG E π) := by
  intro S ⟨y0, hy0⟩
  refine (K.lem (∃ y, Mem E y S ∧ ∀ z, Edge E (omG E π) z y → Mem E z S → False)).elim (fun h => h) (fun hno => ?_)
  match comprE E K (Γ := []) (A := E.N) (.all E.N (.imp (memT E (.var .z) (.ap π (.var (.s .z))))
      (.imp (memT E (.var .z) (.cst S)) .bot))) () with
  | ⟨T, hT⟩ =>
  have tm : ∀ n, Mem E n T ↔ ∀ m, Mem E m (E.comp π n) → Mem E m S → False := fun n => hT n
  have all := nno_ind E K T ((tm _).2 (fun m hm _ => h0 m hm)) (fun n hn => (tm _).2 (fun m hm hmS =>
    ((hs n m).1 hm).elim (fun h => (tm n).1 hn m h hmS)
      (fun e => hno ⟨n, by rw [← e]; exact hmS, fun z hz hzS => (tm n).1 hn z ((omG_edge E π z n).1 hz) hzS⟩)))
  exact ((tm _).1 (all (E.comp E.sN y0)) y0 ((hs y0 y0).2 (.inr rfl)) hy0).elim

theorem infinity (K : CP.Classical') : ∃ w : Nd E,
    ((∃ e, MemN E e w ∧ ∀ d, MemN E d e → False) ∧
    ∀ y, MemN E y w → ∃ z, MemN E z w ∧ ∀ d, MemN E d z ↔ MemN E d y ∨ Eqv E d y) ∧ WFG E w.G := by
  match pred_map E K with
  | ⟨π, h0, hs⟩ =>
  match comprE E K (Γ := []) (A := E.N) (.eq (.var .z) (.var .z)) () with
  | ⟨S, hS⟩ =>
  match collect E K (omG E π) S with
  | ⟨w, hw, ww⟩ =>
  have inw : ∀ n, MemN E ⟨omG E π, n⟩ w := fun n => (hw _).2 ⟨n, (hS n).2 rfl, eqv_refl E K _ n⟩
  refine ⟨w, ⟨⟨⟨omG E π, E.zN⟩, inw _, fun d ⟨m, hm, _⟩ => h0 m ((omG_edge E π m _).1 hm)⟩, fun y hy => ?_⟩,
    ww (omG_wf E K π h0 hs)⟩
  match (hw y).1 hy with
  | ⟨n, _, ey⟩ =>
  refine ⟨⟨omG E π, E.comp E.sN n⟩, inw _, fun d => ⟨fun ⟨m, hm, ed⟩ => ?_, fun h => ?_⟩⟩
  · match (hs n m).1 ((omG_edge E π m _).1 hm) with
    | .inl hmn => exact .inl (memN_r E K (eqv_symm E K ey) ⟨m, (omG_edge E π m n).2 hmn, ed⟩)
    | .inr e => exact .inr (eqv_trans E K ed (by rw [e]; exact eqv_symm E K ey))
  · match h with
    | .inl hd => match memN_r E K ey hd with
      | ⟨m, hm, ed⟩ => exact ⟨m, (omG_edge E π m _).2 ((hs n m).2 (.inl ((omG_edge E π m n).1 hm))), ed⟩
    | .inr hd => exact ⟨n, (omG_edge E π n _).2 ((hs n n).2 (.inr rfl)), eqv_trans E K hd ey⟩

end ETCS

end ETB

end Found

#print axioms Found.ETB.ETCS.pred_map
#print axioms Found.ETB.ETCS.omG_edge
#print axioms Found.ETB.ETCS.nno_ind
#print axioms Found.ETB.ETCS.omG_wf
#print axioms Found.ETB.ETCS.infinity

/-
  ym/CandPoly — T45C-CL1-G-e step (e5): the candidate of a monomial.  The conjugation average R f
  (ym/Reyn.reyn) of any polynomial f, as produced by the first-link partial integral, is already a polynomial in the
  coordinates of one matrix: after f(X V X*) is integrated over X only variables of V remain, and the shift moves them
  to the first matrix.  So cand m = R(m) is a valid candidate for the Gram–Schmidt run, its value at a point σ is the
  average at the one-link configuration [σ], and the hypotheses hc, hcand of ym/ClassRep.class_rep hold for every m.
    ble_le, isX_lt    v < 2 N² puts v in the first matrix
    evP_on            values agree when the valuations agree on the variables below 2 N²
    evC_one           evC p [σ] = evP σ p for a polynomial in the first matrix
    only_shift        shifting variables of the second matrix down gives variables of the first
    vars_partH        the kept variables of the partial integral are old variables outside the first matrix
    cm_conjM          the entries of X V X* have variables below 4 N²
    only_reyn         **R f is a polynomial in one matrix**
    cand, only_cand, ev_cand   the candidate and the two hypotheses of class_rep
    class_rep_cand    class_rep with the candidates R(m): no hypothesis on cand is left
  Lean 4 core only, no axioms.
-/
import ym.ClassRep
import ym.LatVars

namespace CandPoly

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI HaarGenJ
  GSRun GSRep ThetaDep LatVars

theorem ble_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => ble_le a b (Nat.le_of_succ_le_succ h)

theorem isX_lt (N v : Nat) (h : v < 2 * N * N) : isX N v = true := ble_le (v + 1) (2 * N * N) h

/-! ## values at a one-link configuration -/

theorem evMono_on (B : Nat) (f g : Nat → Q) (e : ∀ v, Nat.blt v B = true → f v = g v) :
    ∀ m : List Nat, (∀ v, v ∈ m → Nat.blt v B = true) → evMono f m = evMono g m
  | [], _ => rfl
  | v :: m, h => by
    show mulQ (f v) (evMono f m) = mulQ (g v) (evMono g m)
    rw [e v (h v (List.Mem.head _)), evMono_on B f g e m (fun w hw => h w (List.Mem.tail _ hw))]

theorem evP_on (B : Nat) (f g : Nat → Q) (e : ∀ v, Nat.blt v B = true → f v = g v) :
    ∀ F : MP, (∀ t, t ∈ F → ∀ v, v ∈ t.2 → Nat.blt v B = true) → evP f F = evP g F
  | [], _ => rfl
  | (c, m) :: r, h => by
    show addQ (mulQ c (evMono f m)) (evP f r) = addQ (mulQ c (evMono g m)) (evP g r)
    rw [evMono_on B f g e m (h (c, m) (List.Mem.head _)), evP_on B f g e r (fun t ht => h t (List.Mem.tail _ ht))]

/-- the value at the configuration σ :: c of a polynomial in the first matrix is its value at σ -/
theorem evC_one (N : Nat) (p : MP) (hp : OnlyX N p) (σ : Nat → Q) (c : List (Nat → Q)) :
    evC N p (σ :: c) = evP σ p :=
  evP_on (2 * N * N) _ σ (fun v hv => by
    show cond (Nat.blt v (2 * N * N)) (σ v) _ = σ v
    rw [hv]
    rfl) p hp

/-! ## the variables of the partial integral -/

/-- the variables of the second matrix -/
def Snd (N v : Nat) : Prop := isX N v = false ∧ v < 2 * N * N + 2 * N * N

theorem isX_shift (N v : Nat) (h : Snd N v) : isX N (v - 2 * N * N) = true := by
  cases Nat.lt_or_ge v (2 * N * N) with
  | inl hl => exact Bool.noConfusion ((isX_lt N v hl).symm.trans h.1)
  | inr hg =>
    obtain ⟨c, ec⟩ := LibNatSub.le_ex hg
    have h2 := h.2
    rw [ec] at h2
    rw [ec, LibNatSub.add_sub_l]
    cases Nat.lt_or_ge c (2 * N * N) with
    | inl hc => exact isX_lt N c hc
    | inr hc => exact absurd (Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left hc _)) (Nat.lt_irrefl _)

theorem only_shift (N : Nat) : ∀ F : MP, VarsIn (Snd N) F → OnlyX N (shiftP (2 * N * N) F)
  | [], _ => fun _ h => nomatch h
  | t :: F, h => fun t' ht' => by
    change t' ∈ (t.1, t.2.map (fun v => v - 2 * N * N)) :: shiftP (2 * N * N) F at ht'
    cases ht' with
    | head =>
      intro u hu
      obtain ⟨u0, hu0, e⟩ := TorusRefl.mem_map_inv (fun v => v - 2 * N * N) u t.2 hu
      rw [e]
      exact isX_shift N u0 (h t (List.Mem.head _) u0 hu0)
    | tail _ h' => exact only_shift N F (fun t2 h2 => h t2 (List.Mem.tail _ h2)) t' h'

theorem vars_partH (N : Nat) (h : MP → Q) :
    ∀ F : MP, VarsIn (fun v => v < 2 * N * N + 2 * N * N) F → VarsIn (Snd N) (partH N h F)
  | [], _ => fun _ ht => nomatch ht
  | (c, m) :: r, hF => by
    refine vars_app (Snd N) (partMono N h c m) (partH N h r) (fun t ht => ?_)
      (vars_partH N h r (fun t ht => hF t (List.Mem.tail _ ht)))
    change t ∈ [(mulQ c (h [(oneQ, m.filter (isX N))]), m.filter (fun v => !isX N v))] at ht
    cases ht with
    | head =>
      intro v hv
      have hv' : v ∈ m.filter (fun v => !isX N v) := hv
      have h1 : (!isX N v) = true := BlkDep.mem_filter_p (fun v => !isX N v) m v hv'
      refine ⟨?_, hF (c, m) (List.Mem.head _) v (BlkDep.mem_filter_m (fun v => !isX N v) m v hv')⟩
      cases e : isX N v with
      | false => rfl
      | true => rw [e] at h1; exact Bool.noConfusion h1
    | tail _ h' => exact nomatch h'

/-- the entries of X V X* have variables in the first two matrices -/
theorem cm_conjM (N : Nat) : CMOK (fun v => v < 2 * N * N + 2 * N * N) N (Reyn.conjM N) := by
  have hX : CMOK (fun v => v < 2 * N * N + 2 * N * N) N (cmVar N 0) := by
    have k := cm_var (fun v => v < 2 * N * N + 2 * N * N) N 0 (fun r hr => by
      show 0 * (2 * N * N) + r < _
      rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _))
    rw [Nat.zero_mul] at k
    exact k
  have hV : CMOK (fun v => v < 2 * N * N + 2 * N * N) N (cmVar N (2 * N * N)) := by
    have k := cm_var (fun v => v < 2 * N * N + 2 * N * N) N 1 (fun r hr => by
      show 1 * (2 * N * N) + r < _
      rw [Nat.one_mul]
      exact Nat.add_lt_add_left hr _)
    rw [Nat.one_mul] at k
    exact k
  exact cm_mul _ N _ _ (cm_mul _ N _ _ hX hV) (cm_star _ N _ hX)

theorem vars_atM (N k : Nat) (A : CM) (hA : CMOK (fun v => v < k) N A) (f : MP) :
    VarsIn (fun v => v < k) (atM N A f) :=
  vars_subst _ _ f (fun _ _ v _ => HaarStar.vl_look N A k hA v (pairs N) (fun q hq => SMatLook.mem_pairs_lt N q hq))

section
variable (G : GG) (h : MP → Q)

/-- **the conjugation average of a polynomial is a polynomial in the coordinates of one matrix** -/
theorem only_reyn (f : MP) : OnlyX G.N (Reyn.reyn G h f) :=
  only_shift G.N _ (vars_partH G.N h _ (vars_atM G.N _ _ (cm_conjM G.N) f))

/-- the candidate of the monomial m -/
def cand (m : List Nat) : MP := Reyn.reyn G h [(oneQ, m)]

theorem only_cand (m : List Nat) : OnlyX G.N (cand G h m) := only_reyn G h _

theorem ev_cand (m : List Nat) (σ : Nat → Q) : evC G.N (Reyn.reyn G h [(oneQ, m)]) [σ] = evP σ (cand G h m) :=
  evC_one G.N _ (only_cand G h m) σ []

/-- **a class polynomial is represented by the orthogonal family after the run over the averages R(m) of its
    monomials** (ym/ClassRep.class_rep with no hypothesis left on the candidates) -/
theorem class_rep_cand (hh : HaarOK G h) (f : MP) (hf : OnlyX G.N f) (gs : List (Nat × MP × MP))
    (hgs : ∀ g, g ∈ gs → g.1 = 0 ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1)
    (hcls : ∀ c', evC G.N (atM G.N (Reyn.conjM G.N) f) c' = evC G.N (mpAdd (shiftB G 1 f) (idealP G gs)) c')
    (cs : List (MP × Bool)) (s : St) (hs : Inv G h s) (hcs : ∀ c, c ∈ cs → OnlyX G.N c.1) (hg : Good2 h s cs)
    (hin : ∀ t, t ∈ f → ∃ k : Bool, (cand G h t.2, k) ∈ cs) :
    Rep G h (run h s cs) f :=
  ClassRep.class_rep G h hh f hf gs hgs hcls (cand G h) (only_cand G h) (ev_cand G h) cs s hs hcs hg hin

end

end CandPoly

#print axioms CandPoly.ble_le
#print axioms CandPoly.isX_lt
#print axioms CandPoly.evMono_on
#print axioms CandPoly.evP_on
#print axioms CandPoly.evC_one
#print axioms CandPoly.isX_shift
#print axioms CandPoly.only_shift
#print axioms CandPoly.vars_partH
#print axioms CandPoly.cm_conjM
#print axioms CandPoly.vars_atM
#print axioms CandPoly.only_reyn
#print axioms CandPoly.only_cand
#print axioms CandPoly.ev_cand
#print axioms CandPoly.class_rep_cand

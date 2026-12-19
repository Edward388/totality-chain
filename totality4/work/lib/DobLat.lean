/-
  lib/DobLat.lean — T46 shared library: exponential decay of correlations at strong coupling for finite-group gauge theory on
  any finite set of plaquettes of the cubic lattice, in any dimension (lib/DobGauge, lib/LatBox).
    code n d y σ   the number of the link (y, σ) when the coordinates are below n
    Vd n d p       p is a plaquette in dimension d with all its corners used by links in the box of side n
    ps             any list of such plaquettes without repetitions
    nf_le          a link lies in at most 2 (d - 1) plaquettes of ps
    mm_le          two different links lie in at most one
    mm_col         a link shares plaquettes with at most 6 (d - 1) others
    lat_decay      q^R |Z Σ π g f - (Σ π g)(Σ π f)| ≤ Z (Σ π g) U Σ κ, with D = 6 (d - 1) in the conditions on the coupling
  No hypothesis on the lattice is left and no constant depends on the size of the box or on ps.  Free boundary, finite group,
  strong coupling.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LatBox
import lib.ModN

namespace LibDobLat
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobGibbs LibDobScan LibKernelProd LibDobPair LibDobFac LibDobGauge LibPlqCount LibLatBox

/-! ## Numbers of links -/

def encs (n : Nat) : List Nat → Nat
  | [] => 0
  | a :: x => n * encs n x + a

def Bx (n : Nat) : List Nat → Prop
  | [] => True
  | a :: x => a < n ∧ Bx n x

theorem encs_inj (n : Nat) : ∀ x y : List Nat, x.length = y.length → Bx n x → Bx n y → encs n x = encs n y → x = y
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => nomatch h
  | _ :: _, [], h, _, _, _ => nomatch h
  | a :: x, b :: y, h, p, q, e => by
    have u := LibMod.div_unique (encs n x) (encs n y) a b p.1 q.1 e
    rw [u.2, encs_inj n x y (Nat.succ.inj h) p.2 q.2 u.1]

def code (n d : Nat) (y : List Nat) (σ : Nat) : Nat := d * encs n y + σ

theorem code_inj (n d : Nat) (y z : List Nat) (σ τ : Nat) (hy : y.length = d) (hz : z.length = d) (py : Bx n y) (pz : Bx n z) (hσ : σ < d) (hτ : τ < d)
    (e : code n d y σ = code n d z τ) : y = z ∧ σ = τ := by
  have u := LibMod.div_unique (encs n y) (encs n z) σ τ hσ hτ e
  exact ⟨encs_inj n y z (hy.trans hz.symm) py pz u.1, u.2⟩

/-- The links of a plaquette with their orientations. -/
def ori (n d : Nat) (p : List Nat × Nat × Nat) : List (Nat × Bool) :=
  [(code n d p.1 p.2.1, true), (code n d (inc p.2.1 p.1) p.2.2, true), (code n d (inc p.2.2 p.1) p.2.1, false), (code n d p.1 p.2.2, false)]

/-- Plaquettes of the box. -/
def Vd (n d : Nat) (p : List Nat × Nat × Nat) : Prop := Pl d p ∧ Bx n p.1 ∧ Bx n (inc p.2.1 p.1) ∧ Bx n (inc p.2.2 p.1)

/-- i is the number of the link (y, σ) of the box. -/
def IsC (n d i : Nat) (y : List Nat) (σ : Nat) : Prop := i = code n d y σ ∧ y.length = d ∧ Bx n y ∧ σ < d

theorem mem_on (n d : Nat) (p : List Nat × Nat × Nat) (h : Vd n d p) (i : Nat) (hi : i ∈ lks (ori n d p)) : ∃ y σ, IsC n d i y σ ∧ On y σ p := by
  obtain ⟨⟨h1, h2, h3⟩, b0, b1, b2⟩ := h
  have hμ := Nat.lt_trans h2 h3
  cases hi with
  | head => exact ⟨p.1, p.2.1, ⟨rfl, h1, b0, hμ⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  | tail _ hi => cases hi with
    | head => exact ⟨inc p.2.1 p.1, p.2.2, ⟨rfl, (inc_len _ _).trans h1, b1, h3⟩, Or.inr ⟨rfl, Or.inr rfl⟩⟩
    | tail _ hi => cases hi with
      | head => exact ⟨inc p.2.2 p.1, p.2.1, ⟨rfl, (inc_len _ _).trans h1, b2, hμ⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      | tail _ hi => cases hi with
        | head => exact ⟨p.1, p.2.2, ⟨rfl, h1, b0, h3⟩, Or.inr ⟨rfl, Or.inl rfl⟩⟩
        | tail _ hi => exact nomatch hi

theorem nd4 (a b c e : Nat) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ e) (h4 : b ≠ c) (h5 : b ≠ e) (h6 : c ≠ e) : ND [a, b, c, e] := by
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_, (fun m => nomatch m), trivial⟩
  · cases m with
    | head => exact h1 rfl
    | tail _ m => cases m with
      | head => exact h2 rfl
      | tail _ m => cases m with
        | head => exact h3 rfl
        | tail _ m => exact nomatch m
  · cases m with
    | head => exact h4 rfl
    | tail _ m => cases m with
      | head => exact h5 rfl
      | tail _ m => exact nomatch m
  · cases m with
    | head => exact h6 rfl
    | tail _ m => exact nomatch m

theorem nd_ori (n d : Nat) (p : List Nat × Nat × Nat) (h : Vd n d p) : ND (lks (ori n d p)) := by
  obtain ⟨⟨h1, h2, h3⟩, b0, b1, b2⟩ := h
  have hμ := Nat.lt_trans h2 h3
  have l1 := (inc_len p.1 p.2.1).trans h1
  have l2 := (inc_len p.1 p.2.2).trans h1
  have ne := lt_ne h2
  exact nd4 _ _ _ _
    (fun e => ne (code_inj n d _ _ _ _ h1 l1 b0 b1 hμ h3 e).2)
    (fun e => inc_ne p.1 p.2.2 (by rw [h1]; exact h3) (code_inj n d _ _ _ _ h1 l2 b0 b2 hμ hμ e).1)
    (fun e => ne (code_inj n d _ _ _ _ h1 h1 b0 b0 hμ h3 e).2)
    (fun e => ne (code_inj n d _ _ _ _ l1 l2 b1 b2 h3 hμ e).2.symm)
    (fun e => inc_ne p.1 p.2.1 (by rw [h1]; exact hμ) (code_inj n d _ _ _ _ l1 h1 b1 b0 h3 h3 e).1.symm)
    (fun e => ne (code_inj n d _ _ _ _ l2 h1 b2 b0 hμ h3 e).2)

/-! ## The counts for a list of plaquettes -/

/-- 1 if the plaquette p contains the link i. -/
def has (n d i : Nat) (p : List Nat × Nat × Nat) : Nat := match cnt i (lks (ori n d p)) with
  | 0 => 0
  | _ + 1 => 1

theorem has_le (n d i : Nat) (p : List Nat × Nat × Nat) : has n d i p ≤ 1 := by
  cases h : cnt i (lks (ori n d p)) with
  | zero => simp only [has, h]; exact Nat.zero_le 1
  | succ k => simp only [has, h]; exact Nat.le_refl 1

theorem has_mem (n d i : Nat) (p : List Nat × Nat × Nat) (h : has n d i p ≠ 0) : i ∈ lks (ori n d p) := by
  refine cnt_mem i _ (fun z => h ?_)
  unfold has; rw [z]

variable {X : Type} (x0 : X) (mul : X → X → X) (one : X) (inv : X → X) (φ : X → Nat)

/-- The plaquettes with their links. -/
def oris (n d : Nat) : List (List Nat × Nat × Nat) → List (List (Nat × Bool))
  | [] => []
  | p :: ps => ori n d p :: oris n d ps

theorem nf_sc (n d i : Nat) : ∀ ps, nf i (plq x0 mul one inv φ (oris n d ps)) = sc (has n d i) ps
  | [] => rfl
  | p :: ps => by
    have ih := nf_sc n d i ps
    show _ = has n d i p + sc (has n d i) ps
    cases h : cnt i (lks (ori n d p)) with
    | zero => simp only [oris, plq, LibDobFac.nf, has, h]; rw [ih, Nat.zero_add]
    | succ k => simp only [oris, plq, LibDobFac.nf, has, h]; rw [ih, Nat.add_comm]

theorem sh_sc (n d j i : Nat) : ∀ ps, sh j i (plq x0 mul one inv φ (oris n d ps)) = sc (fun p => cnt i (lks (ori n d p)) * cnt j (lks (ori n d p))) ps
  | [] => rfl
  | p :: ps => congrArg (cnt i (lks (ori n d p)) * cnt j (lks (ori n d p)) + ·) (sh_sc n d j i ps)

variable (n d : Nat) (ps : List (List Nat × Nat × Nat)) (hv : ∀ p, p ∈ ps → Vd n d p) (nd : ND ps)

include hv nd in
/-- **A link lies in at most 2 (d - 1) plaquettes.** -/
theorem nf_le (d' : Nat) (hd : d = d' + 1) (i : Nat) : nf i (plq x0 mul one inv φ (oris n d ps)) ≤ 2 * d' := by
  rw [nf_sc]
  cases sc_or (has n d i) ps with
  | inl z => rw [z]; exact Nat.zero_le _
  | inr w =>
    obtain ⟨p, hp, hc⟩ := w
    obtain ⟨y, σ, ⟨e, ly, by', hσ⟩, _⟩ := mem_on n d p (hv p hp) i (has_mem n d i p hc)
    obtain ⟨m, hm⟩ := Nat.le.dest hσ
    have hm' : σ + 1 + m = d := hm
    refine Nat.le_trans (sc_le (has n d i) (has_le n d i) ps (Qs y σ m) nd (fun q hq hcq => ?_)) (Nat.le_of_eq ?_)
    · obtain ⟨y', σ', ⟨e', ly', by'', hσ'⟩, on⟩ := mem_on n d q (hv q hq) i (has_mem n d i q hcq)
      have u := code_inj n d y y' σ σ' ly ly' by' by'' hσ hσ' (e.symm.trans e')
      rw [← u.1, ← u.2] at on
      exact star y σ m q (by rw [hm']; exact (hv q hq).1) on
    · rw [Qs_len]
      have k : σ + m = d' := Nat.succ.inj ((show σ + m + 1 = σ + 1 + m by lib_nat).trans (hm'.trans hd))
      rw [k]

theorem mul_ne {x y : Nat} (h : x * y ≠ 0) : x ≠ 0 ∧ y ≠ 0 :=
  ⟨fun z => h (by rw [z]; exact Nat.zero_mul y), fun z => h (by rw [z]; exact Nat.mul_zero x)⟩

include hv nd in
/-- **Two different links lie in at most one common plaquette.** -/
theorem mm_le (j i : Nat) : mm (plq x0 mul one inv φ (oris n d ps)) j i ≤ 1 := by
  show (1 - dl j i) * sh j i _ ≤ 1
  cases dl_or j i with
  | inr q => rw [q]; exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le 1)
  | inl q =>
    rw [q, sh_sc]
    refine Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) (sc_one _ ps nd (fun p hp => ?_) (fun p p' hp hp' hc hc' => ?_))
    · exact Nat.mul_le_mul (cnt_nd i _ (nd_ori n d p (hv p hp))) (cnt_nd j _ (nd_ori n d p (hv p hp)))
    · have c := mul_ne hc
      have c' := mul_ne hc'
      obtain ⟨y, σ, ⟨e, ly, b, s⟩, on⟩ := mem_on n d p (hv p hp) i (cnt_mem i _ c.1)
      obtain ⟨z, τ, ⟨f, lz, k, t⟩, om⟩ := mem_on n d p (hv p hp) j (cnt_mem j _ c.2)
      obtain ⟨y', σ', ⟨e', ly', b', s'⟩, on'⟩ := mem_on n d p' (hv p' hp') i (cnt_mem i _ c'.1)
      obtain ⟨z', τ', ⟨f', lz', k', t'⟩, om'⟩ := mem_on n d p' (hv p' hp') j (cnt_mem j _ c'.2)
      have u := code_inj n d y y' σ σ' ly ly' b b' s s' (e.symm.trans e')
      have v := code_inj n d z z' τ τ' lz lz' k k' t t' (f.symm.trans f')
      rw [← u.1, ← u.2] at on'
      rw [← v.1, ← v.2] at om'
      refine uniq d p p' (hv p hp).1 (hv p' hp').1 y z σ τ (fun w => ?_) on om on' om'
      have ij : i = j := e.trans ((by rw [w.1, w.2] : code n d y σ = code n d z τ).trans f.symm)
      rw [ij, dl_self] at q
      exact nomatch q

theorem sm_oris (i : Nat) : ∀ ps, (∀ p, p ∈ ps → Vd n d p) → Sm i 3 (plq x0 mul one inv φ (oris n d ps))
  | [], _ => trivial
  | p :: ps, h => ⟨cnt_nd i _ (nd_ori n d p (h p (List.Mem.head _))), Nat.le_refl 4, sm_oris i ps (fun q m => h q (List.Mem.tail _ m))⟩

include hv nd in
/-- **A link shares plaquettes with at most 6 (d - 1) others.** -/
theorem mm_col (d' : Nat) (hd : d = d' + 1) (L i : Nat) : sg (fun j => mm (plq x0 mul one inv φ (oris n d ps)) j i) L ≤ 6 * d' :=
  Nat.le_trans (col_nf i 3 L _ (sm_oris x0 mul one inv φ n d i ps hv))
    (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 3) (nf_le x0 mul one inv φ n d ps hv nd d' hd i)) (Nat.le_of_eq (by lib_nat)))

/-- A function that changes by at most one inside each plaquette. -/
theorem r_step (r : Nat → Nat) (hr : ∀ p, p ∈ ps → ∀ i j, i ∈ lks (ori n d p) → j ∈ lks (ori n d p) → r i ≤ r j + 1) (j i : Nat) :
    mm (plq x0 mul one inv φ (oris n d ps)) j i = 0 ∨ r i ≤ r j + 1 := by
  have e : mm (plq x0 mul one inv φ (oris n d ps)) j i = (1 - dl j i) * sh j i (plq x0 mul one inv φ (oris n d ps)) := rfl
  rw [e, sh_sc]
  cases sc_or (fun p => cnt i (lks (ori n d p)) * cnt j (lks (ori n d p))) ps with
  | inl z => rw [z]; exact Or.inl (Nat.mul_zero _)
  | inr w =>
    obtain ⟨p, hp, hc⟩ := w
    have c := mul_ne hc
    exact Or.inr (hr p hp i j (cnt_mem i _ c.1) (cnt_mem j _ c.2))

section Main
variable (l : List X) (F a e : Nat) (h1 : ∀ x, 1 ≤ φ x) (hF : ∀ x, φ x ≤ F) (hφ : ∀ x y, a * φ x ≤ (a + e) * φ y)
  (hl : 0 < l.length) (ha : 0 < a) (N : Nat) (hN : 0 < N) (d' : Nat) (hd' : d = d' + 1)
  (f g : List X → Nat) (o κ r : Nat → Nat) (R q U G : Nat) (hf : ∀ j s s', Df j s s' → f s ≤ f s' + o j) (hq : 1 ≤ q)
  (hr : ∀ p, p ∈ ps → ∀ i j, i ∈ lks (ori n d p) → j ∈ lks (ori n d p) → r i ≤ r j + 1) (ho : ∀ j, o j = 0 ∨ (o j ≤ G ∧ r j = R))
  (hg : ∀ i, κ i = 0 → ∀ s b, g (upd s i b) = g s) (hκ : ∀ i, κ i = 0 ∨ r i = 0)
  (hw : 6 * d' * (e * (2 * a + e)) < (a + e) * (a + e))
  (hU : (a + e) * (a + e) * G + 6 * d' * (e * (2 * a + e)) * q * U ≤ (a + e) * (a + e) * U)

include hv nd h1 hF hφ hl ha hN hd' hf hq hr ho hg hκ hw hU in
/-- **Strong coupling in any dimension: exponential decay of correlations, uniformly in the volume.** -/
theorem lat_decay :
    q ^ R * (sum natS (fun t => wt x0 mul one inv φ t (oris n d ps)) (cfg l (N + 1)) * sum natS (fun t => wt x0 mul one inv φ t (oris n d ps) * g t * f t) (cfg l (N + 1)))
      ≤ q ^ R * (sum natS (fun t => wt x0 mul one inv φ t (oris n d ps) * g t) (cfg l (N + 1)) * sum natS (fun t => wt x0 mul one inv φ t (oris n d ps) * f t) (cfg l (N + 1)))
        + sum natS (fun t => wt x0 mul one inv φ t (oris n d ps)) (cfg l (N + 1))
          * (sum natS (fun t => wt x0 mul one inv φ t (oris n d ps) * g t) (cfg l (N + 1)) * (U * sg κ (N + 1))) ∧
    q ^ R * (sum natS (fun t => wt x0 mul one inv φ t (oris n d ps) * g t) (cfg l (N + 1)) * sum natS (fun t => wt x0 mul one inv φ t (oris n d ps) * f t) (cfg l (N + 1)))
      ≤ q ^ R * (sum natS (fun t => wt x0 mul one inv φ t (oris n d ps)) (cfg l (N + 1)) * sum natS (fun t => wt x0 mul one inv φ t (oris n d ps) * g t * f t) (cfg l (N + 1)))
        + sum natS (fun t => wt x0 mul one inv φ t (oris n d ps)) (cfg l (N + 1))
          * (sum natS (fun t => wt x0 mul one inv φ t (oris n d ps) * g t) (cfg l (N + 1)) * (U * sg κ (N + 1))) :=
  gauge_decay l x0 mul one inv φ F a e h1 hF hφ (oris n d ps) (2 * d') (6 * d') N hl ha hN
    (nf_le x0 mul one inv φ n d ps hv nd d' hd') (mm_le x0 mul one inv φ n d ps hv nd) (mm_col x0 mul one inv φ n d ps hv nd d' hd' (N + 1))
    f g o κ r R q U G hf hq (r_step x0 mul one inv φ n d ps r hr) ho hg hκ hw hU

end Main

end LibDobLat

#print axioms LibDobLat.encs_inj
#print axioms LibDobLat.code_inj
#print axioms LibDobLat.mem_on
#print axioms LibDobLat.nd4
#print axioms LibDobLat.nd_ori
#print axioms LibDobLat.has_le
#print axioms LibDobLat.has_mem
#print axioms LibDobLat.nf_sc
#print axioms LibDobLat.sh_sc
#print axioms LibDobLat.nf_le
#print axioms LibDobLat.mul_ne
#print axioms LibDobLat.mm_le
#print axioms LibDobLat.sm_oris
#print axioms LibDobLat.mm_col
#print axioms LibDobLat.r_step
#print axioms LibDobLat.lat_decay

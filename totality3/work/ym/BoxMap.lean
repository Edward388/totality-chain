/-
  ym/BoxMap — T45C-g5 step g5-9c, second piece: the links of the periodic box of half size H inside the box of half
  size H + d.  A coordinate c ∈ [0, 2H) goes to c if c < H and to c + 2d if c ≥ H: the box is cut opposite to the
  origin and the cut is widened.  The map is injective and commutes with the periodic successor except at the cut
  c = H − 1, so a plaquette that does not cross the cut in any coordinate goes to a plaquette.  On link numbers it is
  phi (the digits are computed by structural recursion, no division), on variables phiV; with ym/LinkEmb the Haar
  integral of a polynomial over the links of the small box is the integral of its image over the large box.
    emb, emb_lt, emb_inj, emb_nxt   the coordinate map
    dm, dm_spec, dm_eq              quotient and remainder by recursion
    phi_idx, phi_lt, phi_inj        the link map on link numbers
    phiV_mv                         the variable map moves blocks
    box_integ                       **∫ over the large box of the image = ∫ over the small box**
  Lean 4 core only, no axioms.
-/
import ym.LinkEmb
import ym.MirrorNd
import ym.LatSides
import ym.LatPlaq

namespace BoxMap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP TorusRefl LinkEmb

/-! ## coordinates -/

def emb (H d c : Nat) : Nat := cond (Nat.blt c H) c (c + (d + d))

theorem emb_lo (H d c : Nat) (h : c < H) : emb H d c = c := by
  unfold emb
  rw [HaarSwap.blt_t h]
  rfl

theorem emb_hi (H d c : Nat) (h : H ≤ c) : emb H d c = c + (d + d) := by
  unfold emb
  rw [HaarSwap.blt_f h]
  rfl

theorem two_add (H d : Nat) : 2 * (H + d) = 2 * H + (d + d) := by lib_nat

theorem emb_lt (H d c : Nat) (h : c < 2 * H) : emb H d c < 2 * (H + d) := by
  rw [two_add]
  cases Nat.lt_or_ge c H with
  | inl hl => rw [emb_lo H d c hl]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  | inr hg => rw [emb_hi H d c hg]; exact Nat.add_lt_add_right h _

theorem emb_inj (H d a b : Nat) (e : emb H d a = emb H d b) : a = b := by
  cases Nat.lt_or_ge a H with
  | inl ha =>
    cases Nat.lt_or_ge b H with
    | inl hb => rw [emb_lo H d a ha, emb_lo H d b hb] at e; exact e
    | inr hb =>
      rw [emb_lo H d a ha, emb_hi H d b hb] at e
      rw [e] at ha
      exact absurd (Nat.lt_of_lt_of_le ha (Nat.le_trans hb (Nat.le_add_right _ _))) (Nat.lt_irrefl _)
  | inr ha =>
    cases Nat.lt_or_ge b H with
    | inl hb =>
      rw [emb_hi H d a ha, emb_lo H d b hb] at e
      rw [← e] at hb
      exact absurd (Nat.lt_of_lt_of_le hb (Nat.le_trans ha (Nat.le_add_right _ _))) (Nat.lt_irrefl _)
    | inr hb =>
      rw [emb_hi H d a ha, emb_hi H d b hb] at e
      exact TorusIdx.add_right_cancel' _ e

/-- **the map commutes with the periodic successor away from the cut** -/
theorem emb_nxt (H d c : Nat) (h : c < 2 * H) (hc : c + 1 ≠ H) :
    TorusSh.nxt (H + d) (emb H d c) = emb H d (TorusSh.nxt H c) := by
  cases Nat.lt_or_ge c H with
  | inl hl =>
    have h1 : c + 1 < H := by
      cases GSIter.lt_succ_cases (c + 1) H (Nat.succ_lt_succ hl) with
      | inl e => exact absurd e hc
      | inr k => exact k
    have h2 : c + 1 < 2 * H := Nat.lt_of_lt_of_le h1 (by rw [Nat.two_mul]; exact Nat.le_add_right H H)
    have h3 : c + 1 < 2 * (H + d) := by rw [two_add]; exact Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)
    rw [emb_lo H d c hl, LatPlaq.nxt_succ H c h2, LatPlaq.nxt_succ (H + d) c h3, emb_lo H d (c + 1) h1]
  | inr hg =>
    cases GSIter.lt_succ_cases (c + 1) (2 * H) (Nat.succ_lt_succ h) with
    | inl e =>
      have hH : 0 < H := by
        cases H with
        | zero => exact absurd h (Nat.not_lt_zero c)
        | succ n => exact Nat.succ_pos n
      have e2 : c + (d + d) + 1 = 2 * (H + d) := by
        rw [two_add, ← e]
        lib_nat
      rw [emb_hi H d c hg, LatPlaq.nxt_zero H c e, LatPlaq.nxt_zero (H + d) _ e2, emb_lo H d 0 hH]
    | inr k =>
      have e2 : c + (d + d) + 1 = (c + 1) + (d + d) := by lib_nat
      have k2 : c + (d + d) + 1 < 2 * (H + d) := by
        rw [two_add, e2]
        exact Nat.add_lt_add_right k _
      rw [emb_hi H d c hg, LatPlaq.nxt_succ H c k, LatPlaq.nxt_succ (H + d) _ k2,
        emb_hi H d (c + 1) (Nat.le_trans hg (Nat.le_succ c)), e2]

/-! ## digits -/

/-- (quotient, remainder) of k by n, by recursion on k -/
def dm (n : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 => cond (Nat.beq ((dm n k).2 + 1) n) ((dm n k).1 + 1, 0) ((dm n k).1, (dm n k).2 + 1)

theorem dm_spec (n : Nat) (hn : 0 < n) : ∀ k : Nat, (dm n k).2 < n ∧ k = (dm n k).1 * n + (dm n k).2
  | 0 => ⟨hn, by show 0 = 0 * n + 0; lib_nat⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := dm_spec n hn k
    cases e : Nat.beq ((dm n k).2 + 1) n with
    | true =>
      have e1 := SMatLook.beq_t e
      have ed : dm n (k + 1) = ((dm n k).1 + 1, 0) := by
        show cond (Nat.beq ((dm n k).2 + 1) n) _ _ = _
        rw [e]
        rfl
      rw [ed]
      refine ⟨hn, ?_⟩
      show k + 1 = ((dm n k).1 + 1) * n + 0
      have e2 : k + 1 = (dm n k).1 * n + ((dm n k).2 + 1) := congrArg Nat.succ h2
      rw [e2, e1]
      lib_nat
    | false =>
      have ed : dm n (k + 1) = ((dm n k).1, (dm n k).2 + 1) := by
        show cond (Nat.beq ((dm n k).2 + 1) n) _ _ = _
        rw [e]
        rfl
      rw [ed]
      refine ⟨?_, congrArg Nat.succ h2⟩
      cases GSIter.lt_succ_cases ((dm n k).2 + 1) n (Nat.succ_lt_succ h1) with
      | inl e1 => rw [e1, RevBlock.beq_rfl] at e; exact Bool.noConfusion e
      | inr hl => exact hl

theorem dm_eq (n q r : Nat) (hr : r < n) : dm n (q * n + r) = (q, r) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  obtain ⟨h1, h2⟩ := dm_spec n hn (q * n + r)
  obtain ⟨e1, e2⟩ := TorusIdx.radix_inj n hr h1 _ _ h2
  generalize dm n (q * n + r) = p at e1 e2 ⊢
  cases p with
  | mk a b =>
    have e1' : q = a := e1
    have e2' : r = b := e2
    rw [e1', e2']

/-! ## links -/

/-- the link map on link numbers -/
def phi (H d k : Nat) : Nat :=
  idxL (H + d) (emb H d (dm (2 * H) (dm (2 * H) (dm (2 * H) (dm 4 k).1).1).1).1)
    (emb H d (dm (2 * H) (dm (2 * H) (dm (2 * H) (dm 4 k).1).1).1).2)
    (emb H d (dm (2 * H) (dm (2 * H) (dm 4 k).1).1).2) (emb H d (dm (2 * H) (dm 4 k).1).2) (dm 4 k).2

/-- **the link (t, c, μ) goes to the link with mapped coordinates** -/
theorem phi_idx (H d t c1 c2 c3 μ : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (hμ : μ < 4) :
    phi H d (idxL H t c1 c2 c3 μ) = idxL (H + d) (emb H d t) (emb H d c1) (emb H d c2) (emb H d c3) μ := by
  unfold phi
  rw [show idxL H t c1 c2 c3 μ = (((t * (2 * H) + c1) * (2 * H) + c2) * (2 * H) + c3) * 4 + μ from rfl, dm_eq 4 _ μ hμ]
  show idxL (H + d) (emb H d (dm (2 * H) (dm (2 * H) (dm (2 * H) (((t * (2 * H) + c1) * (2 * H) + c2) * (2 * H) + c3)).1).1).1)
    (emb H d (dm (2 * H) (dm (2 * H) (dm (2 * H) (((t * (2 * H) + c1) * (2 * H) + c2) * (2 * H) + c3)).1).1).2)
    (emb H d (dm (2 * H) (dm (2 * H) (((t * (2 * H) + c1) * (2 * H) + c2) * (2 * H) + c3)).1).2)
    (emb H d (dm (2 * H) (((t * (2 * H) + c1) * (2 * H) + c2) * (2 * H) + c3)).2) μ = _
  rw [dm_eq (2 * H) _ c3 h3]
  show idxL (H + d) (emb H d (dm (2 * H) (dm (2 * H) ((t * (2 * H) + c1) * (2 * H) + c2)).1).1)
    (emb H d (dm (2 * H) (dm (2 * H) ((t * (2 * H) + c1) * (2 * H) + c2)).1).2)
    (emb H d (dm (2 * H) ((t * (2 * H) + c1) * (2 * H) + c2)).2) (emb H d c3) μ = _
  rw [dm_eq (2 * H) _ c2 h2]
  show idxL (H + d) (emb H d (dm (2 * H) (t * (2 * H) + c1)).1) (emb H d (dm (2 * H) (t * (2 * H) + c1)).2)
    (emb H d c2) (emb H d c3) μ = _
  rw [dm_eq (2 * H) _ c1 h1]

/-- every link number of the box has coordinates in the box -/
theorem link_ex (H k : Nat) (hk : k < nLinks H) : ∃ t c1 c2 c3 μ, t < 2 * H ∧ c1 < 2 * H ∧ c2 < 2 * H ∧ c3 < 2 * H ∧
    μ < 4 ∧ k = idxL H t c1 c2 c3 μ := by
  rw [LatSides.nLinks_eq] at hk
  have hH := LatSides.two_pos H (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
  have en : LatSides.nL H = (2 * H) * (2 * H) * (2 * H) * (2 * H) * 4 := by
    unfold LatSides.nL
    generalize 2 * H = s
    lib_nat
  rw [en] at hk
  obtain ⟨m0, e0⟩ := dm_spec 4 (Nat.succ_pos 3) k
  have l0 := LatSides.quot_lt e0 hk
  obtain ⟨m1, e1⟩ := dm_spec (2 * H) hH (dm 4 k).1
  have l1 := LatSides.quot_lt e1 l0
  obtain ⟨m2, e2⟩ := dm_spec (2 * H) hH (dm (2 * H) (dm 4 k).1).1
  have l2 := LatSides.quot_lt e2 l1
  obtain ⟨m3, e3⟩ := dm_spec (2 * H) hH (dm (2 * H) (dm (2 * H) (dm 4 k).1).1).1
  have l3 := LatSides.quot_lt e3 l2
  refine ⟨_, _, _, _, _, l3, m3, m2, m1, m0, ?_⟩
  show k = (((_ * (2 * H) + _) * (2 * H) + _) * (2 * H) + _) * 4 + _
  rw [← e3, ← e2, ← e1]
  exact e0

theorem phi_lt (H d k : Nat) (hk : k < nLinks H) : phi H d k < nLinks (H + d) := by
  obtain ⟨t, c1, c2, c3, μ, h0, h1, h2, h3, hμ, e⟩ := link_ex H k hk
  rw [e, phi_idx H d t c1 c2 c3 μ h1 h2 h3 hμ, LatSides.nLinks_eq]
  exact idx_lt_n (H + d) _ _ _ _ μ (emb_lt H d t h0) (emb_lt H d c1 h1) (emb_lt H d c2 h2) (emb_lt H d c3 h3) hμ

theorem phi_inj (H d k k' : Nat) (hk : k < nLinks H) (hk' : k' < nLinks H) (e : phi H d k = phi H d k') : k = k' := by
  obtain ⟨t, c1, c2, c3, μ, h0, h1, h2, h3, hμ, ek⟩ := link_ex H k hk
  obtain ⟨t', c1', c2', c3', μ', h0', h1', h2', h3', hμ', ek'⟩ := link_ex H k' hk'
  rw [ek, ek', phi_idx H d t c1 c2 c3 μ h1 h2 h3 hμ, phi_idx H d t' c1' c2' c3' μ' h1' h2' h3' hμ'] at e
  obtain ⟨a0, a1, a2, a3, a4⟩ := MirrorNd.idxL_inj (H + d) _ _ _ _ μ _ _ _ _ μ' (emb_lt H d c1 h1) (emb_lt H d c2 h2)
    (emb_lt H d c3 h3) hμ (emb_lt H d c1' h1') (emb_lt H d c2' h2') (emb_lt H d c3' h3') hμ' e
  rw [ek, ek', emb_inj H d _ _ a0, emb_inj H d _ _ a1, emb_inj H d _ _ a2, emb_inj H d _ _ a3, a4]

/-! ## variables and the integral -/

/-- the variable map: block c to block phi c, the coordinate inside the block is kept -/
def phiV (B H d v : Nat) : Nat := phi H d (dm B v).1 * B + (dm B v).2

theorem phiV_mv (B H d n : Nat) : Moves B n (phi H d) (phiV B H d) := fun c r _ hr => by
  unfold phiV
  rw [dm_eq B c r hr]

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the integral over the small box is the integral of the image over the large box** -/
theorem box_integ (H d : Nat) (F : MP) (hF : ∀ t, t ∈ F → InBlk (2 * G.N * G.N) (nLinks H) t.2) :
    integG G h (H + d) (embP (phiV (2 * G.N * G.N) H d) F) = integG G h H F := by
  rw [integG_eq, integG_eq]
  exact integ_emb G h hh (nLinks H) (nLinks (H + d)) (phi H d) (phiV (2 * G.N * G.N) H d)
    (phiV_mv (2 * G.N * G.N) H d (nLinks H)) (fun c hc => phi_lt H d c hc)
    (fun c c' hc hc' e => phi_inj H d c c' hc hc' e) F hF

end

end BoxMap

#print axioms BoxMap.emb_inj
#print axioms BoxMap.emb_nxt
#print axioms BoxMap.dm_spec
#print axioms BoxMap.dm_eq
#print axioms BoxMap.phi_idx
#print axioms BoxMap.link_ex
#print axioms BoxMap.phi_lt
#print axioms BoxMap.phi_inj
#print axioms BoxMap.box_integ

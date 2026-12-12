/-
  ym/DupGenM — T45C-g1 step 24 (polynomial model of the duplicated system, part 3): for every Haar integral h of a
  gauge group G (stmt/clay/GaugeGrp.HaarOK), the duplicated system of the polynomial model (ym/HaarGenE.haarGen) is a
  duplicated code-indexed Haar structure (ym/DupHE.DupHaarE).  The two copies of the link b sit on the links 2b and
  2b+1 of a box of 2L links (ym/DupGenR); codes on one copy are relabelled polynomials.
    pairUp, ilv_pairUp   every configuration of 2L links is interleaved (and every configuration agrees with one)
    integN_lf/_ls        integrating a polynomial on one copy over the 2L links = integrating it over the L links
    factorP              ∫ (lf φ)(ls ψ) = ∫ φ · ∫ ψ   (independence of the even and odd links)
    swapP                ∫ sw Φ = ∫ Φ                  (Fubini on each pair, ym/DupGenS.fubini2)
    cert_lf/_ls          certificates (squares + ideal of the box) lift to either copy
    dupGen               the structure
  Lean 4 core only, no axioms.
-/
import ym.HaarGenE
import ym.DupHE
import ym.DupGenS

namespace DupGenM

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI
  Open.YangMillsC.RatORing
  HaarGenJ HaarGenE DupGenR DupGenS Indep Seeds

/-! ## configurations -/

/-- pair consecutive links (an odd last link is paired with the constant 1) -/
def pairUp : List (Nat → Q) → List ((Nat → Q) × (Nat → Q))
  | [] => []
  | [a] => [(a, fun _ => oneQ)]
  | a :: b :: c => (a, b) :: pairUp c

theorem valOf_pairUp (B : Nat) : ∀ (c : List (Nat → Q)) (v : Nat), valOf B (ilv (pairUp c)) v = valOf B c v
  | [], _ => rfl
  | [a], v => by
    show valOf B (a :: (fun _ => oneQ) :: []) v = valOf B [a] v
    cases e : Nat.blt v B with
    | true => rw [val_low B _ _ v e, val_low B _ _ v e]
    | false =>
      rw [val_high B _ _ v e, val_high B _ _ v e]
      show cond (Nat.blt (v - B) B) oneQ oneQ = oneQ
      cases Nat.blt (v - B) B <;> rfl
  | a :: b :: c, v => by
    show valOf B (a :: b :: ilv (pairUp c)) v = valOf B (a :: b :: c) v
    cases e : Nat.blt v B with
    | true => rw [val_low B _ _ v e, val_low B _ _ v e]
    | false =>
      rw [val_high B _ _ v e, val_high B _ _ v e]
      cases e2 : Nat.blt (v - B) B with
      | true => rw [val_low B _ _ _ e2, val_low B _ _ _ e2]
      | false => rw [val_high B _ _ _ e2, val_high B _ _ _ e2]; exact valOf_pairUp B c (v - B - B)

theorem ilv_pairUp : ∀ (L : Nat) (c : List (Nat → Q)), c.length = 2 * L → ilv (pairUp c) = c
  | 0, [], _ => rfl
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | _ + 1, [_], h => Nat.noConfusion (Nat.succ.inj h)
  | L + 1, a :: b :: c, h => by
    show a :: b :: ilv (pairUp c) = a :: b :: c
    rw [ilv_pairUp L c (Nat.succ.inj (Nat.succ.inj h))]

theorem hsurj (L : Nat) : ∀ c : List (Nat → Q), c.length = 2 * L → ∃ y, ilv y = c :=
  fun c hc => ⟨pairUp c, ilv_pairUp L c hc⟩

theorem valOf_zeroB : ∀ (c : List (Nat → Q)) (v : Nat), valOf 0 c v = oneQ
  | [], _ => rfl
  | σ :: c, v => by
    show cond (Nat.blt v 0) (σ v) (valOf 0 c (v - 0)) = oneQ
    exact valOf_zeroB c v

/-! ## masks -/

def dblB : List Bool → List Bool
  | [] => []
  | b :: S => b :: b :: dblB S

theorem len_dbl : ∀ S : List Bool, (dblB S).length = 2 * S.length
  | [] => rfl
  | _ :: S => by
    show (dblB S).length + 1 + 1 = 2 * S.length + 1 + 1
    rw [len_dbl S]

theorem disj_dbl : ∀ S T : List Bool, Factor.disjM S T → Factor.disjM (dblB S) (dblB T)
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | s :: S, t :: T, h => by
    have h' : ¬(s = true ∧ t = true) ∧ Factor.disjM S T := h
    exact ⟨h'.1, h'.1, disj_dbl S T h'.2⟩

theorem getO_ilv0 : ∀ (y : List ((Nat → Q) × (Nat → Q))) (l : Nat), getO (ilv y) (2 * l) = (getO y l).map Prod.fst
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: y, l + 1 => getO_ilv0 y l

theorem getO_ilv1 : ∀ (y : List ((Nat → Q) × (Nat → Q))) (l : Nat), getO (ilv y) (2 * l + 1) = (getO y l).map Prod.snd
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: y, l + 1 => getO_ilv1 y l

theorem nthB_dbl0 : ∀ (S : List Bool) (l : Nat), nthB (dblB S) (2 * l) = nthB S l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: S, l + 1 => nthB_dbl0 S l

theorem nthB_dbl1 : ∀ (S : List Bool) (l : Nat), nthB (dblB S) (2 * l + 1) = nthB S l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: S, l + 1 => nthB_dbl1 S l

theorem none_ne_some {α : Type} (x : α) (h : (none : Option α) = some x) : False := by cases h

theorem some_ne_none {α : Type} (x : α) (h : some x = (none : Option α)) : False := by cases h

theorem opt_eq {a b : Option ((Nat → Q) × (Nat → Q))} (e0 : a.map Prod.fst = b.map Prod.fst)
    (e1 : a.map Prod.snd = b.map Prod.snd) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => exact False.elim (none_ne_some _ e0)
  | some p =>
    cases b with
    | none => exact False.elim (some_ne_none _ e0)
    | some q =>
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      have h0 : p1 = q1 := Option.some.inj e0
      have h1 : p2 = q2 := Option.some.inj e1
      rw [h0, h1]

theorem agree_half (S : List Bool) (y y' : List ((Nat → Q) × (Nat → Q))) (a : agree (dblB S) (ilv y) (ilv y')) :
    agree S y y' := fun l hl =>
  opt_eq (by rw [← getO_ilv0, ← getO_ilv0]; exact a (2 * l) (by rw [nthB_dbl0]; exact hl))
    (by rw [← getO_ilv1, ← getO_ilv1]; exact a (2 * l + 1) (by rw [nthB_dbl1]; exact hl))

/-- dependence of the duplicated system on S becomes dependence of the 2L links on the doubled mask -/
theorem htr (N L : Nat) : ∀ (S : List Bool) (F : MP), depOn S (fun y => evC N F (ilv y)) →
    depOnN (2 * L) (dblB S) (evC N F) := fun S F hF c c' hc hc' a => by
  rw [← ilv_pairUp L c hc, ← ilv_pairUp L c' hc'] at a ⊢
  exact hF _ _ (agree_half S _ _ a)

/-! ## relabelled polynomials -/

def renP (g : Nat → Nat) (X : MP) : MP := X.map (fun t => (t.1, t.2.map g))
/-- on the first copy -/
def lfP (N : Nat) : MP → MP := renP (fun v => rl (2 * N * N) 0 (v + 1) v)
/-- on the second copy -/
def lsP (N : Nat) : MP → MP := renP (fun v => rl (2 * N * N) (2 * N * N) (v + 1) v)
/-- the two copies exchanged -/
def swP (N : Nat) : MP → MP := renP (fun v => DupGenR.sw (2 * N * N) (v + 1) v)

theorem ev_renP (N : Nat) (g : Nat → Nat) (X : MP) (c : List (Nat → Q)) :
    evC N (renP g X) c = evP (fun v => valOf (2 * N * N) c (g v)) X := DupGenS.evP_map _ g X

theorem ev_lfP (N : Nat) (X : MP) (y : List ((Nat → Q) × (Nat → Q))) : evC N (lfP N X) (ilv y) = evC N X (fstC y) := by
  show evC N (renP _ X) (ilv y) = _
  rw [ev_renP]
  refine evP_ext (fun v => ?_) X
  show valOf (2 * N * N) (ilv y) (rl (2 * N * N) 0 (v + 1) v) = valOf (2 * N * N) (fstC y) v
  cases Nat.eq_zero_or_pos (2 * N * N) with
  | inl h0 => rw [h0, valOf_zeroB, valOf_zeroB]
  | inr hp => exact ev_rl0 (2 * N * N) hp (v + 1) v y (Nat.lt_succ_self v)

theorem ev_lsP (N : Nat) (X : MP) (y : List ((Nat → Q) × (Nat → Q))) : evC N (lsP N X) (ilv y) = evC N X (sndC y) := by
  show evC N (renP _ X) (ilv y) = _
  rw [ev_renP]
  refine evP_ext (fun v => ?_) X
  show valOf (2 * N * N) (ilv y) (rl (2 * N * N) (2 * N * N) (v + 1) v) = valOf (2 * N * N) (sndC y) v
  cases Nat.eq_zero_or_pos (2 * N * N) with
  | inl h0 => rw [h0, valOf_zeroB, valOf_zeroB]
  | inr hp => exact ev_rl1 (2 * N * N) hp (v + 1) v y (Nat.lt_succ_self v)

theorem ev_swP (N : Nat) (X : MP) (y : List ((Nat → Q) × (Nat → Q))) :
    evC N (swP N X) (ilv y) = evC N X (ilv (swC y)) := by
  show evC N (renP _ X) (ilv y) = _
  rw [ev_renP]
  refine evP_ext (fun v => ?_) X
  show valOf (2 * N * N) (ilv y) (DupGenR.sw (2 * N * N) (v + 1) v) = valOf (2 * N * N) (ilv (swC y)) v
  cases Nat.eq_zero_or_pos (2 * N * N) with
  | inl h0 => rw [h0, valOf_zeroB, valOf_zeroB]
  | inr hp => exact DupGenR.ev_sw (2 * N * N) hp (v + 1) v y (Nat.lt_succ_self v)

theorem ev_lfP_all (N : Nat) (X : MP) (c : List (Nat → Q)) : evC N (lfP N X) c = evC N X (fstC (pairUp c)) := by
  have e : evC N (lfP N X) c = evC N (lfP N X) (ilv (pairUp c)) :=
    evP_ext (fun v => (valOf_pairUp (2 * N * N) c v).symm) _
  rw [e, ev_lfP]

theorem ev_lsP_all (N : Nat) (X : MP) (c : List (Nat → Q)) : evC N (lsP N X) c = evC N X (sndC (pairUp c)) := by
  have e : evC N (lsP N X) c = evC N (lsP N X) (ilv (pairUp c)) :=
    evP_ext (fun v => (valOf_pairUp (2 * N * N) c v).symm) _
  rw [e, ev_lsP]

/-! ## the ideal of the box on either copy -/

theorem add3 (v X B : Nat) : v + (X + B + B) = v + X + B + B := by
  rw [← Nat.add_assoc, ← Nat.add_assoc]

theorem val_even (B : Nat) : ∀ (y : List ((Nat → Q) × (Nat → Q))) (b v : Nat), Nat.blt v B = true →
    valOf B (ilv y) (v + 2 * b * B) = valOf B (fstC y) (v + b * B)
  | [], _, _, _ => rfl
  | p :: y, 0, v, hv => by
    show valOf B (p.1 :: p.2 :: ilv y) (v + 0 * B) = valOf B (p.1 :: fstC y) (v + 0 * B)
    rw [Nat.zero_mul, Nat.add_zero, val_low B _ _ v hv, val_low B _ _ v hv]
  | p :: y, b + 1, v, hv => by
    show valOf B (p.1 :: p.2 :: ilv y) (v + (2 * b + 1 + 1) * B) = valOf B (p.1 :: fstC y) (v + (b + 1) * B)
    rw [succ_mul' (2 * b + 1) B, succ_mul' (2 * b) B, succ_mul' b B, add3, ← Nat.add_assoc v (b * B) B,
      val_skip B, val_skip B, val_skip B]
    exact val_even B y b v hv

theorem val_odd (B : Nat) : ∀ (y : List ((Nat → Q) × (Nat → Q))) (b v : Nat), Nat.blt v B = true →
    valOf B (ilv y) (v + (2 * b + 1) * B) = valOf B (sndC y) (v + b * B)
  | [], _, _, _ => rfl
  | p :: y, 0, v, hv => by
    show valOf B (p.1 :: p.2 :: ilv y) (v + (0 + 1) * B) = valOf B (p.2 :: sndC y) (v + 0 * B)
    rw [succ_mul' 0 B, Nat.zero_mul, Nat.zero_add, Nat.add_zero, val_skip B, val_low B _ _ v hv, val_low B _ _ v hv]
  | p :: y, b + 1, v, hv => by
    show valOf B (p.1 :: p.2 :: ilv y) (v + (2 * b + 1 + 1 + 1) * B) = valOf B (p.2 :: sndC y) (v + (b + 1) * B)
    rw [succ_mul' (2 * b + 1 + 1) B, succ_mul' (2 * b + 1) B, succ_mul' b B, add3, ← Nat.add_assoc v (b * B) B,
      val_skip B, val_skip B, val_skip B]
    exact val_odd B y b v hv

theorem evMono_only (N : Nat) (ρ ρ' : Nat → Q) (e : ∀ v, isX N v = true → ρ v = ρ' v) :
    ∀ m : List Nat, (∀ v, v ∈ m → isX N v = true) → evMono ρ m = evMono ρ' m
  | [], _ => rfl
  | v :: m, hm => by
    show mulQ (ρ v) (evMono ρ m) = mulQ (ρ' v) (evMono ρ' m)
    rw [e v (hm v (List.Mem.head _)), evMono_only N ρ ρ' e m (fun w hw => hm w (List.Mem.tail _ hw))]

theorem evP_only (N : Nat) (ρ ρ' : Nat → Q) (e : ∀ v, isX N v = true → ρ v = ρ' v) :
    ∀ F : MP, OnlyX N F → evP ρ F = evP ρ' F
  | [], _ => rfl
  | (c, m) :: r, hF => by
    show addQ (mulQ c (evMono ρ m)) (evP ρ r) = addQ (mulQ c (evMono ρ' m)) (evP ρ' r)
    rw [evMono_only N ρ ρ' e m (fun v hv => hF (c, m) (List.Mem.head _) v hv),
      evP_only N ρ ρ' e r (fun t ht => hF t (List.Mem.tail _ ht))]

theorem mem_map' {α β : Type} (f : α → β) : ∀ (l : List α) (b : β), b ∈ l.map f → ∃ a, a ∈ l ∧ f a = b
  | [], _, hb => nomatch hb
  | a :: l, b, hb => by
    have hb' : b ∈ f a :: l.map f := hb
    cases hb' with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨a', ha', e⟩ := mem_map' f l b h'
      exact ⟨a', List.Mem.tail _ ha', e⟩

theorem lt_dbl1 : ∀ (L b : Nat), b < L → 2 * b + 1 < 2 * L
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, 0, _ => by
    show 0 + 1 < 2 * L + 1 + 1
    exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
  | L + 1, b + 1, h => by
    show 2 * b + 1 + 1 + 1 < 2 * L + 1 + 1
    exact Nat.succ_lt_succ (Nat.succ_lt_succ (lt_dbl1 L b (Nat.lt_of_succ_lt_succ h)))

theorem lt_dbl0 (L b : Nat) (h : b < L) : 2 * b < 2 * L := Nat.lt_of_succ_lt (lt_dbl1 L b h)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem ev_shiftB_even (b : Nat) (f : MP) (hf : OnlyX G.N f) (c : List (Nat → Q)) :
    evC G.N (shiftB G (2 * b) f) c = evC G.N (shiftB G b f) (fstC (pairUp c)) := by
  show evP _ (shiftUp _ f) = evP _ (shiftUp _ f)
  rw [evP_up, evP_up]
  exact evP_only G.N _ _ (fun v hv => by
    rw [← valOf_pairUp (2 * G.N * G.N) c (v + 2 * b * (2 * G.N * G.N))]
    exact val_even _ (pairUp c) b v hv) f hf

theorem ev_shiftB_odd (b : Nat) (f : MP) (hf : OnlyX G.N f) (c : List (Nat → Q)) :
    evC G.N (shiftB G (2 * b + 1) f) c = evC G.N (shiftB G b f) (sndC (pairUp c)) := by
  show evP _ (shiftUp _ f) = evP _ (shiftUp _ f)
  rw [evP_up, evP_up]
  exact evP_only G.N _ _ (fun v hv => by
    rw [← valOf_pairUp (2 * G.N * G.N) c (v + (2 * b + 1) * (2 * G.N * G.N))]
    exact val_odd _ (pairUp c) b v hv) f hf

def gsF (gs : List (Nat × MP × MP)) : List (Nat × MP × MP) := gs.map (fun g => (2 * g.1, g.2.1, lfP G.N g.2.2))
def gsS (gs : List (Nat × MP × MP)) : List (Nat × MP × MP) := gs.map (fun g => (2 * g.1 + 1, g.2.1, lsP G.N g.2.2))

theorem idealP_lf : ∀ gs : List (Nat × MP × MP), (∀ g, g ∈ gs → OnlyX G.N g.2.1) → ∀ c : List (Nat → Q),
    evC G.N (idealP G (gsF G gs)) c = evC G.N (idealP G gs) (fstC (pairUp c))
  | [], _, _ => rfl
  | g :: gs, hg, c => by
    show evC G.N (mpAdd (mpMul (shiftB G (2 * g.1) g.2.1) (lfP G.N g.2.2)) (idealP G (gsF G gs))) c =
      evC G.N (mpAdd (mpMul (shiftB G g.1 g.2.1) g.2.2) (idealP G gs)) (fstC (pairUp c))
    rw [evC_add, evC_add, evC_mul, evC_mul, ev_shiftB_even G g.1 g.2.1 (hg g (List.Mem.head _)), ev_lfP_all,
      idealP_lf gs (fun g' h' => hg g' (List.Mem.tail _ h')) c]

theorem idealP_ls : ∀ gs : List (Nat × MP × MP), (∀ g, g ∈ gs → OnlyX G.N g.2.1) → ∀ c : List (Nat → Q),
    evC G.N (idealP G (gsS G gs)) c = evC G.N (idealP G gs) (sndC (pairUp c))
  | [], _, _ => rfl
  | g :: gs, hg, c => by
    show evC G.N (mpAdd (mpMul (shiftB G (2 * g.1 + 1) g.2.1) (lsP G.N g.2.2)) (idealP G (gsS G gs))) c =
      evC G.N (mpAdd (mpMul (shiftB G g.1 g.2.1) g.2.2) (idealP G gs)) (sndC (pairUp c))
    rw [evC_add, evC_add, evC_mul, evC_mul, ev_shiftB_odd G g.1 g.2.1 (hg g (List.Mem.head _)), ev_lsP_all,
      idealP_ls gs (fun g' h' => hg g' (List.Mem.tail _ h')) c]

theorem ideal_lf (L : Nat) (J : MP) (hJ : IdealE G L J) : IdealE G (2 * L) (lfP G.N J) := by
  obtain ⟨gs, hg, e⟩ := hJ
  refine ⟨gsF G gs, fun g hgm => ?_, fun c => ?_⟩
  · obtain ⟨g0, hg0, rfl⟩ := mem_map' _ gs g hgm
    have k := hg g0 hg0
    exact ⟨lt_dbl0 L g0.1 k.1, k.2.1, k.2.2⟩
  · rw [ev_lfP_all, e, idealP_lf G gs (fun g hgm => (hg g hgm).2.2) c]

theorem ideal_ls (L : Nat) (J : MP) (hJ : IdealE G L J) : IdealE G (2 * L) (lsP G.N J) := by
  obtain ⟨gs, hg, e⟩ := hJ
  refine ⟨gsS G gs, fun g hgm => ?_, fun c => ?_⟩
  · obtain ⟨g0, hg0, rfl⟩ := mem_map' _ gs g hgm
    have k := hg g0 hg0
    exact ⟨lt_dbl1 L g0.1 k.1, k.2.1, k.2.2⟩
  · rw [ev_lsP_all, e, idealP_ls G gs (fun g hgm => (hg g hgm).2.2) c]

/-! ## certificates on either copy -/

theorem ev_sosL_ren (ℓ : MP → MP) (c c' : List (Nat → Q)) (hl : ∀ P, evC G.N (ℓ P) c = evC G.N P c') :
    ∀ D : List (Q × MP), evC G.N (sosL (D.map (fun e => (e.1, ℓ e.2)))) c = evC G.N (sosL D) c'
  | [] => rfl
  | e :: D => by
    show evC G.N (mpAdd (mpScale e.1 [] (mpMul (ℓ e.2) (ℓ e.2))) (sosL (D.map (fun e => (e.1, ℓ e.2))))) c =
      evC G.N (mpAdd (mpScale e.1 [] (mpMul e.2 e.2)) (sosL D)) c'
    rw [evC_add, evC_add, evC_scale0, evC_scale0, evC_mul, evC_mul, hl, ev_sosL_ren ℓ c c' hl D]

theorem nn_map (ℓ : MP → MP) (D : List (Q × MP)) (n0 : ∀ e, e ∈ D → ratO.le ratR.zero e.1) :
    ∀ e, e ∈ D.map (fun e => (e.1, ℓ e.2)) → ratO.le ratR.zero e.1 := fun e he => by
  obtain ⟨a, ha, rfl⟩ := mem_map' _ D e he
  exact n0 a ha

theorem cert_lf (L : Nat) (φ : MP) (hφ : CertP G (fun c => c) L φ) : CertP G ilv (2 * L) (lfP G.N φ) := by
  obtain ⟨D, J, n0, i, e⟩ := hφ
  refine ⟨D.map (fun e => (e.1, lfP G.N e.2)), lfP G.N J, nn_map (lfP G.N) D n0, ideal_lf G L J i, fun y => ?_⟩
  rw [ev_lfP, ev_sosL_ren G (lfP G.N) (ilv y) (fstC y) (fun P => ev_lfP G.N P y) D, ev_lfP]
  exact e (fstC y)

theorem cert_ls (L : Nat) (φ : MP) (hφ : CertP G (fun c => c) L φ) : CertP G ilv (2 * L) (lsP G.N φ) := by
  obtain ⟨D, J, n0, i, e⟩ := hφ
  refine ⟨D.map (fun e => (e.1, lsP G.N e.2)), lsP G.N J, nn_map (lsP G.N) D n0, ideal_ls G L J i, fun y => ?_⟩
  rw [ev_lsP, ev_sosL_ren G (lsP G.N) (ilv y) (sndC y) (fun P => ev_lsP G.N P y) D, ev_lsP]
  exact e (sndC y)

/-! ## the integral of the duplicated system -/

include hh in
/-- **a polynomial on the first copy: the 2L-link integral is the L-link integral** -/
theorem integN_lf : ∀ (L : Nat) (φ : MP), integN G h (2 * L) (lfP G.N φ) = integN G h L φ
  | 0, φ => by
    show integN G h 0 (lfP G.N φ) = integN G h 0 φ
    rw [integN_zeroC, integN_zeroC]
    exact ev_lfP G.N φ []
  | L + 1, φ => by
    show integN G h (2 * L + 1 + 1) (lfP G.N φ) = integN G h (L + 1) φ
    rw [integN_two, integN_succ]
    have e := integN_ext G h hh (2 * L) (pp G h (lfP G.N φ)) (lfP G.N (partC G h φ)) (fun c hc => by
      rw [← ilv_pairUp L c hc]
      generalize pairUp c = y
      show evC G.N (partC G h (partC G h (lfP G.N φ))) (ilv y) = _
      rw [ev_lfP]
      refine partC_const G h hh _ (ilv y) (evC G.N (partC G h φ) (fstC y)) (fun σ => ?_)
      rw [ev_partC G h hh, ev_partC G h hh]
      exact hh.congr _ _ (specH_only _ _ _) (specH_only _ _ _) (fun τ => by
        rw [spec_ev, spec_ev]; exact ev_lfP G.N φ ((τ, σ) :: y)))
    rw [e]
    exact integN_lf L (partC G h φ)

include hh in
/-- **a polynomial on the second copy: the 2L-link integral is the L-link integral** -/
theorem integN_ls : ∀ (L : Nat) (ψ : MP), integN G h (2 * L) (lsP G.N ψ) = integN G h L ψ
  | 0, ψ => by
    show integN G h 0 (lsP G.N ψ) = integN G h 0 ψ
    rw [integN_zeroC, integN_zeroC]
    exact ev_lsP G.N ψ []
  | L + 1, ψ => by
    show integN G h (2 * L + 1 + 1) (lsP G.N ψ) = integN G h (L + 1) ψ
    rw [integN_two, integN_succ]
    have e := integN_ext G h hh (2 * L) (pp G h (lsP G.N ψ)) (lsP G.N (partC G h ψ)) (fun c hc => by
      rw [← ilv_pairUp L c hc]
      generalize pairUp c = y
      show evC G.N (partC G h (partC G h (lsP G.N ψ))) (ilv y) = _
      rw [ev_lsP, ev_partC G h hh, ev_partC G h hh]
      exact hh.congr _ _ (specH_only _ _ _) (specH_only _ _ _) (fun σ => by
        rw [spec_ev, spec_ev]
        exact partC_const G h hh _ _ _ (fun τ => ev_lsP G.N ψ ((τ, σ) :: y))))
    rw [e]
    exact integN_ls L (partC G h ψ)

/-! ## independence of the two copies -/

def evM : Nat → List Bool
  | 0 => []
  | L + 1 => true :: false :: evM L

def odM : Nat → List Bool
  | 0 => []
  | L + 1 => false :: true :: odM L

theorem len_evM : ∀ L : Nat, (evM L).length = 2 * L
  | 0 => rfl
  | L + 1 => by
    show (evM L).length + 1 + 1 = 2 * L + 1 + 1
    rw [len_evM L]

theorem len_odM : ∀ L : Nat, (odM L).length = 2 * L
  | 0 => rfl
  | L + 1 => by
    show (odM L).length + 1 + 1 = 2 * L + 1 + 1
    rw [len_odM L]

theorem disj_eo : ∀ L : Nat, Factor.disjM (evM L) (odM L)
  | 0 => trivial
  | L + 1 => ⟨fun h => Bool.noConfusion h.2, fun h => Bool.noConfusion h.1, disj_eo L⟩

theorem nth_evM : ∀ (L l : Nat), l < L → nthB (evM L) (2 * l) = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | L + 1, l + 1, h => nth_evM L l (Nat.lt_of_succ_lt_succ h)

theorem nth_odM : ∀ (L l : Nat), l < L → nthB (odM L) (2 * l + 1) = true
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | L + 1, l + 1, h => nth_odM L l (Nat.lt_of_succ_lt_succ h)

theorem getO_map {α β : Type} (f : α → β) : ∀ (y : List α) (l : Nat), getO (y.map f) l = (getO y l).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: y, l + 1 => getO_map f y l

theorem getO_ge {α : Type} : ∀ (c : List α) (k : Nat), c.length ≤ k → getO c k = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: c, k + 1, h => getO_ge c k (Nat.le_of_succ_le_succ h)

theorem list_ext {α : Type} : ∀ (a b : List α), (∀ l, getO a l = getO b l) → a = b
  | [], [], _ => rfl
  | [], _ :: _, e => False.elim (none_ne_some _ (e 0))
  | _ :: _, [], e => False.elim (some_ne_none _ (e 0))
  | x :: a, y :: b, e => by
    have h0 : x = y := Option.some.inj (e 0)
    rw [h0, list_ext a b (fun l => e (l + 1))]

theorem le_dbl : ∀ (l L : Nat), L ≤ l → 2 * L ≤ 2 * l
  | _, 0, _ => Nat.zero_le _
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | l + 1, L + 1, h => Nat.succ_le_succ (Nat.succ_le_succ (le_dbl l L (Nat.le_of_succ_le_succ h)))

theorem dep_lf (L : Nat) (φ : MP) : depOnN (2 * L) (evM L) (evC G.N (lfP G.N φ)) := fun c c' hc hc' a => by
  have key : ∀ l, getO c (2 * l) = getO c' (2 * l) := fun l => by
    cases Nat.lt_or_ge l L with
    | inl hl => exact a (2 * l) (nth_evM L l hl)
    | inr hl =>
      rw [getO_ge c (2 * l) (by rw [hc]; exact le_dbl l L hl), getO_ge c' (2 * l) (by rw [hc']; exact le_dbl l L hl)]
  rw [← ilv_pairUp L c hc, ← ilv_pairUp L c' hc'] at key
  rw [← ilv_pairUp L c hc, ← ilv_pairUp L c' hc', ev_lfP, ev_lfP]
  exact congrArg (evC G.N φ) (list_ext _ _ (fun l => by
    show getO ((pairUp c).map Prod.fst) l = getO ((pairUp c').map Prod.fst) l
    rw [getO_map, getO_map, ← getO_ilv0, ← getO_ilv0]; exact key l))

theorem dep_ls (L : Nat) (ψ : MP) : depOnN (2 * L) (odM L) (evC G.N (lsP G.N ψ)) := fun c c' hc hc' a => by
  have key : ∀ l, getO c (2 * l + 1) = getO c' (2 * l + 1) := fun l => by
    cases Nat.lt_or_ge l L with
    | inl hl => exact a (2 * l + 1) (nth_odM L l hl)
    | inr hl =>
      rw [getO_ge c (2 * l + 1) (by rw [hc]; exact Nat.le_succ_of_le (le_dbl l L hl)),
        getO_ge c' (2 * l + 1) (by rw [hc']; exact Nat.le_succ_of_le (le_dbl l L hl))]
  rw [← ilv_pairUp L c hc, ← ilv_pairUp L c' hc'] at key
  rw [← ilv_pairUp L c hc, ← ilv_pairUp L c' hc', ev_lsP, ev_lsP]
  exact congrArg (evC G.N ψ) (list_ext _ _ (fun l => by
    show getO ((pairUp c).map Prod.snd) l = getO ((pairUp c').map Prod.snd) l
    rw [getO_map, getO_map, ← getO_ilv1, ← getO_ilv1]; exact key l))

include hh in
/-- **factorisation: ∫ (lf φ)(ls ψ) over the 2L links = ∫ φ · ∫ ψ over the L links** -/
theorem factorP (L : Nat) (φ ψ : MP) :
    integN G h (2 * L) (mpMul (lfP G.N φ) (lsP G.N ψ)) = mulQ (integN G h L φ) (integN G h L ψ) := by
  rw [integN_indep G h hh (2 * L) (evM L) (odM L) _ _ (len_evM L) (len_odM L) (disj_eo L) (dep_lf G L φ) (dep_ls G L ψ),
    integN_lf G h hh, integN_ls G h hh]

include hh in
/-- **exchange of the copies: ∫ sw Φ = ∫ Φ** -/
theorem swapP : ∀ (L : Nat) (Φ : MP), integN G h (2 * L) (swP G.N Φ) = integN G h (2 * L) Φ
  | 0, Φ => by
    show integN G h 0 (swP G.N Φ) = integN G h 0 Φ
    rw [integN_zeroC, integN_zeroC]
    exact ev_swP G.N Φ []
  | L + 1, Φ => by
    show integN G h (2 * L + 1 + 1) (swP G.N Φ) = integN G h (2 * L + 1 + 1) Φ
    rw [integN_two, integN_two]
    have e := integN_ext G h hh (2 * L) (pp G h (swP G.N Φ)) (swP G.N (pp G h Φ)) (fun c hc => by
      rw [← ilv_pairUp L c hc]
      generalize pairUp c = y
      rw [ev_swP, pp_congr G h hh (swP G.N Φ) (swX G.N Φ) (ilv y) (ilv (swC y)) (fun τ σ => by
        rw [ev_swX]; exact ev_swP G.N Φ ((τ, σ) :: y)), fubini2])
    rw [e]
    exact swapP L (pp G h Φ)

include hh in
/-- **the duplicated polynomial model** -/
def dupGen (L : Nat) : DupHE.DupHaarE ratR ratO (HaarGenE.haarGen G h hh L) where
  H2 := HaarGenE.haarGenD G h hh ilv L (2 * L) (hsurj L) dblB (fun S hS => by rw [len_dbl, hS]) disj_dbl (htr G.N L)
  lf := lfP G.N
  ls := lsP G.N
  ev_lf := fun a y => ev_lfP G.N a y
  ev_ls := fun a y => ev_lsP G.N a y
  factor := fun φ ψ => factorP G h hh L φ ψ
  sw := swP G.N
  ev_sw := fun Φ y => ev_swP G.N Φ y
  swap := fun Φ => swapP G h hh L Φ
  lift_cert_fst := fun φ hφ => cert_lf G L φ hφ
  lift_cert_snd := fun φ hφ => cert_ls G L φ hφ

end

end DupGenM

#print axioms DupGenM.ilv_pairUp
#print axioms DupGenM.htr
#print axioms DupGenM.ev_lfP
#print axioms DupGenM.ev_lsP
#print axioms DupGenM.ev_swP
#print axioms DupGenM.ideal_lf
#print axioms DupGenM.ideal_ls
#print axioms DupGenM.cert_lf
#print axioms DupGenM.cert_ls
#print axioms DupGenM.integN_lf
#print axioms DupGenM.integN_ls
#print axioms DupGenM.factorP
#print axioms DupGenM.swapP
#print axioms DupGenM.dupGen

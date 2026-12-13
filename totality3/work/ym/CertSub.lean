/-
  ym/CertSub — T45C-g5 step g5-8 (bounds of moved observables): the certificates of the polynomial model
  (ym/HaarGenE.CertP: squares plus the ideal of the group equations on the n links of the box) are closed under every
  substitution that moves the links of the box among themselves, each link plainly or conjugated (LinkMap), and fixes
  the variables beyond the box.  The conjugated case uses the inverse law of the gauge group (IsGroup.inv: the
  equations at U* lie in the ideal of the equations at U).  Consequently a certified bound |x| ≤ A survives the time
  translation and the reflection of the lattice (instances in ym/CertSubL), so the time-indexed family observables of
  ym/FamObs inherit |O t| ≤ 1 from F₀.
    blocks, val_blocks   a valuation that is 1 beyond M blocks is the valuation of the configuration of its blocks
    val_beyond           a configuration of length L is 1 beyond L blocks
    LinkMap              the hypothesis on the substitution s
    ev_subst             the value of subst s F at c is the value of F at the configuration cfg c
    ideal_shift          InId (G.at 0) p ⇒ the copy of p on a link e < n is in the ideal of the box
    ideal_gen, ideal_subst   the ideal of the box is mapped into itself
    cert_subst           CertP F ⇒ CertP (subst s F)
    bd_subst             Bd A x ⇒ Bd A (subst s x)
  Lean 4 core only, no axioms.
-/
import ym.DupGenM
import ym.VarDec
import ym.BoundE

namespace CertSub

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI HaarGenJ
  HaarGenE

/-! ## valuations and configurations -/

/-- the first M blocks of a valuation, as a configuration -/
def blocks (B : Nat) : Nat → (Nat → Q) → List (Nat → Q)
  | 0, _ => []
  | M + 1, ρ => ρ :: blocks B M (fun u => ρ (u + B))

theorem ble_false_lt : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | a + 1, 0, _ => Nat.succ_pos a
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_false_lt a b h)

theorem blt_false_le (v B : Nat) (h : Nat.blt v B = false) : B ≤ v :=
  Nat.le_of_lt_succ (ble_false_lt (v + 1) B h)

theorem ble_lt_false : ∀ a b : Nat, b < a → Nat.ble a b = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => ble_lt_false a b (Nat.lt_of_succ_lt_succ h)

theorem blt_le_false (v B : Nat) (h : B ≤ v) : Nat.blt v B = false :=
  ble_lt_false (v + 1) B (Nat.lt_succ_of_le h)

theorem lt_of_isX {N v : Nat} (h : isX N v = true) : v < 2 * N * N := Nat.le_of_ble_eq_true h

theorem val_blocks (B : Nat) : ∀ (M : Nat) (ρ : Nat → Q), (∀ v, M * B ≤ v → ρ v = oneQ) →
    ∀ v, valOf B (blocks B M ρ) v = ρ v
  | 0, ρ, h1, v => (h1 v (by rw [Nat.zero_mul]; exact Nat.zero_le v)).symm
  | M + 1, ρ, h1, v => by
    show cond (Nat.blt v B) (ρ v) (valOf B (blocks B M (fun u => ρ (u + B))) (v - B)) = ρ v
    cases e : Nat.blt v B with
    | true => rfl
    | false =>
      have h2 : ∀ u, M * B ≤ u → ρ (u + B) = oneQ := fun u hu =>
        h1 (u + B) (by rw [HaarGenP.succ_mul']; exact Nat.add_le_add_right hu B)
      show valOf B (blocks B M (fun u => ρ (u + B))) (v - B) = ρ v
      rw [val_blocks B M (fun u => ρ (u + B)) h2 (v - B)]
      show ρ (v - B + B) = ρ v
      rw [LibNatSub.sub_add (blt_false_le v B e)]

theorem val_beyond (B : Nat) : ∀ (c : List (Nat → Q)) (v : Nat), c.length * B ≤ v → valOf B c v = oneQ
  | [], _, _ => rfl
  | σ :: c, v, hv => by
    have hv' : c.length * B + B ≤ v := by
      have e : (σ :: c).length * B = c.length * B + B := HaarGenP.succ_mul' c.length B
      rw [← e]; exact hv
    have hBv : B ≤ v := Nat.le_trans (Nat.le_add_left B (c.length * B)) hv'
    show cond (Nat.blt v B) (σ v) (valOf B c (v - B)) = oneQ
    rw [blt_le_false v B hBv]
    exact val_beyond B c (v - B) (LibNatSub.le_sub_of_add_le hv')

/-! ## the substitution -/

/-- **a substitution that moves the n links of the box among themselves**, each one plainly or conjugated, and
    fixes the variables beyond the box -/
structure LinkMap (G : GG) (n : Nat) (s : Nat → MP) : Prop where
  out : ∀ (ρ : Nat → Q) (v : Nat), n * (2 * G.N * G.N) ≤ v → evP ρ (s v) = ρ v
  lnk : ∀ d, d < n → ∃ e, e < n ∧
    ((∀ (ρ : Nat → Q) (u : Nat), u < 2 * G.N * G.N →
        evP ρ (s (u + d * (2 * G.N * G.N))) = ρ (u + e * (2 * G.N * G.N))) ∨
     (∀ (ρ : Nat → Q) (u : Nat), u < 2 * G.N * G.N →
        evP ρ (s (u + d * (2 * G.N * G.N))) =
          evP (fun w => ρ (w + e * (2 * G.N * G.N))) (sMat G.N (cmStar (cmVar G.N 0)) u)))

/-- the valuation after the substitution -/
def ρs (G : GG) (s : Nat → MP) (c : List (Nat → Q)) : Nat → Q := fun v => evP (valOf (2 * G.N * G.N) c) (s v)

/-- the configuration carrying that valuation -/
def cfg (G : GG) (n : Nat) (s : Nat → MP) (c : List (Nat → Q)) : List (Nat → Q) :=
  blocks (2 * G.N * G.N) (n + c.length) (ρs G s c)

section
variable (G : GG)

theorem ρs_one (n : Nat) (s : Nat → MP) (hs : LinkMap G n s) (c : List (Nat → Q)) :
    ∀ v, (n + c.length) * (2 * G.N * G.N) ≤ v → ρs G s c v = oneQ := fun v hv => by
  show evP _ (s v) = oneQ
  rw [hs.out _ v (Nat.le_trans (Nat.mul_le_mul (Nat.le_add_right n c.length) (Nat.le_refl _)) hv)]
  exact val_beyond _ c v (Nat.le_trans (Nat.mul_le_mul (Nat.le_add_left c.length n) (Nat.le_refl _)) hv)

theorem val_cfg (n : Nat) (s : Nat → MP) (hs : LinkMap G n s) (c : List (Nat → Q)) (v : Nat) :
    valOf (2 * G.N * G.N) (cfg G n s c) v = ρs G s c v :=
  val_blocks _ _ _ (ρs_one G n s hs c) v

/-- **the value of subst s F at c is the value of F at cfg c** -/
theorem ev_subst (n : Nat) (s : Nat → MP) (hs : LinkMap G n s) (F : MP) (c : List (Nat → Q)) :
    evC G.N (subst s F) c = evC G.N F (cfg G n s c) := by
  show evP _ (subst s F) = evP _ F
  rw [evP_subst]
  exact HaarGenI.evP_ext (fun v => (val_cfg G n s hs c v).symm) F

theorem ev_atVar (ρ : Nat → Q) (f : MP) (hf : OnlyX G.N f) : evP ρ (atM G.N (cmVar G.N 0) f) = evP ρ f := by
  show evP ρ (subst (sMat G.N (cmVar G.N 0)) f) = _
  rw [evP_subst]
  exact DupGenM.evP_only G.N (fun v => evP ρ (sMat G.N (cmVar G.N 0) v)) ρ (fun v hv => by
    show evP ρ (sMat G.N (cmVar G.N 0) v) = ρ v
    rw [VarDec.ev_sMatVar G.N 0 ρ v (lt_of_isX hv), Nat.zero_add]) f hf

/-! ## the ideal -/

/-- **an element of the ideal of the equations at one matrix, copied to the link e of the box** -/
theorem ideal_shift (n e : Nat) (he : e < n) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) :
    ∀ p, InId (G.at 0) p → IdealE G n (shiftB G e p) := by
  intro p hp
  induction hp with
  | zero => exact ⟨[], ⟨(fun g hg => nomatch hg), fun c => rfl⟩⟩
  | gen g q hg =>
    obtain ⟨f, hf, rfl⟩ := DupGenM.mem_map' (atM G.N (cmVar G.N 0)) G.all g hg
    refine ⟨[(e, f, shiftB G e q)], ⟨fun g' hg' => ?_, fun c => ?_⟩⟩
    · cases hg' with
      | head => exact ⟨he, hf, hOX f hf⟩
      | tail _ h' => exact nomatch h'
    · show evP (valOf (2 * G.N * G.N) c) (shiftUp (e * (2 * G.N * G.N)) (mpMul q (atM G.N (cmVar G.N 0) f))) =
        evP (valOf (2 * G.N * G.N) c)
          (mpAdd (mpMul (shiftUp (e * (2 * G.N * G.N)) f) (shiftUp (e * (2 * G.N * G.N)) q)) [])
      rw [evP_up, evP_mul, evP_add, evP_mul, evP_up, evP_up, ev_atVar G _ f (hOX f hf)]
      show _ = addQ _ zeroQ
      generalize evP (fun v => valOf (2 * G.N * G.N) c (v + e * (2 * G.N * G.N))) f = x
      generalize evP (fun v => valOf (2 * G.N * G.N) c (v + e * (2 * G.N * G.N))) q = y
      q_ring
  | add p q _ _ ihp ihq =>
    refine ideal_ext G n _ _ (fun c => ?_) (ideal_app G n _ _ ihp ihq)
    show evP (valOf (2 * G.N * G.N) c) (mpAdd (shiftUp (e * (2 * G.N * G.N)) p) (shiftUp (e * (2 * G.N * G.N)) q)) =
      evP (valOf (2 * G.N * G.N) c) (shiftUp (e * (2 * G.N * G.N)) (mpAdd p q))
    rw [evP_add, evP_up, evP_up, evP_up, evP_add]
  | congr p q hpq _ ih =>
    refine ideal_ext G n _ _ (fun c => ?_) ih
    show evP (valOf (2 * G.N * G.N) c) (shiftUp (e * (2 * G.N * G.N)) p) =
      evP (valOf (2 * G.N * G.N) c) (shiftUp (e * (2 * G.N * G.N)) q)
    rw [evP_up, evP_up]
    exact hpq _

theorem ev_sub_shift (s : Nat → MP) (b : Nat) (f : MP) (c : List (Nat → Q)) :
    evC G.N (subst s (shiftB G b f)) c =
      evP (fun u => evP (valOf (2 * G.N * G.N) c) (s (u + b * (2 * G.N * G.N)))) f := by
  show evP _ (subst s (shiftUp _ f)) = _
  rw [evP_subst, evP_up]

/-- **one generator of the ideal is moved into the ideal** -/
theorem ideal_gen (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (n : Nat) (s : Nat → MP)
    (hs : LinkMap G n s) (b : Nat) (hb : b < n) (f : MP) (hf : f ∈ G.all) :
    IdealE G n (subst s (shiftB G b f)) := by
  obtain ⟨e, he, hk⟩ := hs.lnk b hb
  cases hk with
  | inl hp =>
    refine ⟨[(e, f, mpC oneQ)], ⟨fun g hg => ?_, fun c => ?_⟩⟩
    · cases hg with
      | head => exact ⟨he, hf, hOX f hf⟩
      | tail _ h' => exact nomatch h'
    · rw [ev_sub_shift G s b f c,
        DupGenM.evP_only G.N (fun u => evP (valOf (2 * G.N * G.N) c) (s (u + b * (2 * G.N * G.N))))
          (fun u => valOf (2 * G.N * G.N) c (u + e * (2 * G.N * G.N)))
          (fun u hu => hp _ u (lt_of_isX hu)) f (hOX f hf)]
      show _ = evP (valOf (2 * G.N * G.N) c) (mpAdd (mpMul (shiftUp (e * (2 * G.N * G.N)) f) (mpC oneQ)) [])
      rw [evP_add, evP_mul, evP_up, evP_C]
      show _ = addQ _ zeroQ
      generalize evP (fun u => valOf (2 * G.N * G.N) c (u + e * (2 * G.N * G.N))) f = x
      q_ring
  | inr hp =>
    refine ideal_ext G n _ _ (fun c => ?_) (ideal_shift G n e he hOX _ (hgrp.inv f hf))
    rw [ev_sub_shift G s b f c,
      DupGenM.evP_only G.N (fun u => evP (valOf (2 * G.N * G.N) c) (s (u + b * (2 * G.N * G.N))))
        (fun u => evP (fun w => valOf (2 * G.N * G.N) c (w + e * (2 * G.N * G.N))) (sMat G.N (cmStar (cmVar G.N 0)) u))
        (fun u hu => hp _ u (lt_of_isX hu)) f (hOX f hf)]
    show evP (valOf (2 * G.N * G.N) c) (shiftUp (e * (2 * G.N * G.N)) (subst (sMat G.N (cmStar (cmVar G.N 0))) f)) = _
    rw [evP_up, evP_subst]

/-- **the ideal of the box is mapped into itself** -/
theorem ideal_subst (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (n : Nat) (s : Nat → MP)
    (hs : LinkMap G n s) : ∀ gs : List (Nat × MP × MP), (∀ g, g ∈ gs → g.1 < n ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1) →
    IdealE G n (subst s (idealP G gs))
  | [], _ => ⟨[], ⟨(fun g hg => nomatch hg), fun c => rfl⟩⟩
  | g :: gs, hg => by
    have h0 := hg g (List.Mem.head _)
    have r := ideal_app G n _ _ (ideal_mul G n _ (subst s g.2.2) (ideal_gen G hgrp hOX n s hs g.1 h0.1 g.2.1 h0.2.1))
      (ideal_subst hgrp hOX n s hs gs (fun g' h' => hg g' (List.Mem.tail _ h')))
    refine ideal_ext G n _ _ (fun c => ?_) r
    show evP (valOf (2 * G.N * G.N) c)
        (mpAdd (mpMul (subst s (shiftB G g.1 g.2.1)) (subst s g.2.2)) (subst s (idealP G gs))) =
      evP (valOf (2 * G.N * G.N) c) (subst s (mpAdd (mpMul (shiftB G g.1 g.2.1) g.2.2) (idealP G gs)))
    rw [evP_add, evP_mul]
    repeat rw [evP_subst]
    rw [evP_add, evP_mul]

theorem cert_ext' (n : Nat) (F F' : MP) (e : ∀ c, evC G.N F c = evC G.N F' c) (hF : CertP G (fun c => c) n F) :
    CertP G (fun c => c) n F' := by
  obtain ⟨D, J, n0, i, e'⟩ := hF
  exact ⟨D, J, n0, i, fun y => (e y).symm.trans (e' y)⟩

/-- **certificates are moved to certificates** -/
theorem cert_subst (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (n : Nat) (s : Nat → MP)
    (hs : LinkMap G n s) (F : MP) (hF : CertP G (fun c => c) n F) : CertP G (fun c => c) n (subst s F) := by
  obtain ⟨D, J, n0, i, e⟩ := hF
  obtain ⟨gs, hgs, eJ⟩ := i
  refine ⟨D.map (fun d => (d.1, subst s d.2)), subst s J, DupGenM.nn_map (subst s) D n0, ?_, fun y => ?_⟩
  · refine ideal_ext G n _ _ (fun c => ?_) (ideal_subst G hgrp hOX n s hs gs hgs)
    rw [ev_subst G n s hs _ c, ev_subst G n s hs J c, eJ]
  · show evC G.N (subst s F) y = ratR.add (evC G.N (sosL (D.map (fun d => (d.1, subst s d.2)))) y)
      (evC G.N (subst s J) y)
    rw [ev_subst G n s hs F y, ev_subst G n s hs J y,
      DupGenM.ev_sosL_ren G (subst s) y (cfg G n s y) (fun P => ev_subst G n s hs P y) D]
    exact e (cfg G n s y)

/-- **a certified bound survives the substitution** -/
theorem bd_subst (h : MP → Q) (hh : HaarOK G h) (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (n : Nat)
    (s : Nat → MP) (hs : LinkMap G n s) (A : Q) (x : MP)
    (hx : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) A x) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh n) A (subst s x) := by
  obtain ⟨h1, h2⟩ := hx
  have c1 : CertP G (fun c => c) n (mpAdd (mpC A) (mpNeg x)) := h1
  have c2 : CertP G (fun c => c) n (mpAdd (mpC A) x) := h2
  have d1 : CertP G (fun c => c) n (mpAdd (mpC A) (mpNeg (subst s x))) := by
    refine cert_ext' G n _ _ (fun c => ?_) (cert_subst G hgrp hOX n s hs _ c1)
    show evP (valOf (2 * G.N * G.N) c) (subst s (mpAdd (mpC A) (mpNeg x))) =
      evP (valOf (2 * G.N * G.N) c) (mpAdd (mpC A) (mpNeg (subst s x)))
    rw [evP_subst, evP_add, evP_add, evP_neg, evP_neg, evP_C, evP_C, evP_subst]
  have d2 : CertP G (fun c => c) n (mpAdd (mpC A) (subst s x)) := by
    refine cert_ext' G n _ _ (fun c => ?_) (cert_subst G hgrp hOX n s hs _ c2)
    show evP (valOf (2 * G.N * G.N) c) (subst s (mpAdd (mpC A) x)) =
      evP (valOf (2 * G.N * G.N) c) (mpAdd (mpC A) (subst s x))
    rw [evP_subst, evP_add, evP_add, evP_C, evP_C, evP_subst]
  exact ⟨d1, d2⟩

end

end CertSub

#print axioms CertSub.val_blocks
#print axioms CertSub.val_beyond
#print axioms CertSub.ev_subst
#print axioms CertSub.ideal_shift
#print axioms CertSub.ideal_gen
#print axioms CertSub.ideal_subst
#print axioms CertSub.cert_subst
#print axioms CertSub.bd_subst

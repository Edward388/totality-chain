/-
  ym/ObsSwap — T45, CL3, local observables, step 6: products of plaquettes under the exchange of two directions.
    qo                the insertion of the product of a list of plaquettes (z, p), z a site of the box, p one of the six planes
    qo01, qo12, qo23  **the insertion of a list is the insertion of the exchanged list in the exchanged box**
    qo_sg             the insertion depends on the signs in the box only
    OkM m l           the sites of l have all four coordinates at most m; the exchanges keep this
    k_o               the insertion of ym/ObsBox is that of the corresponding list
  So a bound for the doubling of the time side holds for each of the four sides.  Lean 4 core only, no axioms.
-/
import ym.ObsBox
import ym.InsSwap

namespace ObsSwap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer Recode BoxKer StepAct LimLe GSeq
open TwistGap UnitAct TrFlux
open TwistBox (St pls sg YL)
open GBox
open ExpRat (cfQ)
open SU2Char (cN)
open PlaqMean (re4_cg lk em ec)
open BoxDbl (b2)
open FluxSwap (s0)
open ClosedStep (F0 sd)
open InsSwap (act_sg)

/-! ## the insertion of a list -/

/-- a list of plaquettes of the box -/
abbrev Oz := List (St × (Nat × Nat))

/-- the plaquettes lie in the box -/
def OkS (s : St) (l : Oz) : Prop := ∀ e, e ∈ l → InS s e.1 ∧ e.2 ∈ pls

/-- all coordinates are at most m -/
abbrev OkM (m : Nat) (l : Oz) : Prop := OkS (m + 1, m + 1, m + 1, m + 1) l

theorem oks_tl (s : St) (e : St × (Nat × Nat)) (l : Oz) (h : OkS s (e :: l)) : OkS s l := fun a ha => h a (List.Mem.tail _ ha)

/-- the value of the product -/
def vP (s : St) (σ : St → Nat × Nat → Q) (u : St → Nat → H4 Q) : Oz → Q
  | [] => ratR.one
  | e :: l => ratR.mul (pt s σ ratR.one u e.1 e.2) (vP s σ u l)

/-- the product as a polynomial -/
def pP (s : St) (σ : St → Nat × Nat → Q) : Oz → MP
  | [] => mpC ratR.one
  | e :: l => mpMul (YL 2 ratR.one [lk s σ e.1 e.2]) (pP s σ l)

theorem pp_val (s : St) (σ : St → Nat × Nat → Q) (c : Cf) (hc : c.length = nG s) (uc : UC c) : ∀ l : Oz, OkS s l → evC SU2.N (pP s σ l) c = vP s σ (fun z μ => lq c (ix s z μ)) l
  | [], _ => ec _ _
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have v : evC SU2.N (YL 2 ratR.one [lk s σ e.1 e.2]) c = ss (tm ratR.one (lq c)) [lk s σ e.1 e.2] := yl_val ratR.one c uc _ (fun a ha => by
      rw [hc]
      cases ha with
      | head => exact ⟨ix_lt s _ _ h1.1 b.1, ix_lt s _ _ (nx_in s _ h1.1 _) b.2, ix_lt s _ _ (nx_in s _ h1.1 _) b.1, ix_lt s _ _ h1.1 b.2⟩
      | tail _ h' => exact nomatch h')
    show evC SU2.N (mpMul _ (pP s σ l)) c = ratR.mul _ _
    rw [em, v, ss_one, pp_val s σ c hc uc l (oks_tl s e l hl)]
    rfl

/-- the integrand -/
def qI (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) (l : Oz) : MP :=
  mpMul (mpC (ratR.mul (cfQ (od m)) (cN ratR (od m)))) (mpMul (pP s σ l) (Eh (YL 2 β (Lg s σ)) (2 * m + 1)))

/-- **the insertion of the product of the plaquettes** -/
def qo (s : St) (σ : St → Nat × Nat → Q) (β : Q) (l : Oz) : Sq := fun m => integN SU2 haarSU2 (nG s) (qI s σ β m l)

theorem qi_val (s : St) (σ : St → Nat × Nat → Q) (β : Q) (m : Nat) (l : Oz) (hl : OkS s l) (c : Cf) (hc : c.length = nG s) (uc : UC c) :
    evC SU2.N (qI s σ β m l) c = ratR.mul (ratR.mul (cfQ (od m)) (cN ratR (od m)))
      (ratR.mul (vP s σ (fun z μ => lq c (ix s z μ)) l) (PolyJensen.E ratR (Act s σ β (fun z μ => lq c (ix s z μ))) (2 * m + 1))) := by
  unfold qI
  rw [em, em, ec, zg_val s σ β _ c hc uc, pp_val s σ c hc uc l hl]

/-- the exchanged list -/
def xl (f : St → St) (h : Nat → Nat) : Oz → Oz
  | [] => []
  | e :: l => (f e.1, so (h e.2.1) (h e.2.2)) :: xl f h l

/-! ## the exchange 01 -/

theorem vx01 (s : St) (σ : St → Nat × Nat → Q) (u u' : St → Nat → H4 Q) (h : ∀ y μ, InS s y → μ < 4 → u' y μ = u (w01 y) (s01 μ)) : ∀ l : Oz, OkS s l →
    vP s (g01 σ) u' l = vP (w01 s) σ u (xl w01 s01 l)
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have a : pt s (g01 σ) ratR.one u' e.1 e.2 = pt (w01 s) σ ratR.one u (w01 e.1) (so (s01 e.2.1) (s01 e.2.2)) :=
      Eq.trans (congrArg (ratR.mul (ratR.mul ratR.one (g01 σ e.1 e.2))) (re4_cg (h e.1 e.2.1 h1.1 b.1) (h _ e.2.2 (nx_in s e.1 h1.1 e.2.1) b.2) (h _ e.2.1 (nx_in s e.1 h1.1 e.2.2) b.1) (h e.1 e.2.2 h1.1 b.2)))
        (pt01 s σ ratR.one u e.1 e.2 b.1 b.2)
    show ratR.mul _ (vP s (g01 σ) u' l) = ratR.mul _ (vP (w01 s) σ u (xl w01 s01 l))
    rw [a, vx01 s σ u u' h l (oks_tl s e l hl)]

theorem ok01 (s : St) : ∀ l : Oz, OkS s l → OkS (w01 s) (xl w01 s01 l)
  | [], _ => fun _ h => nomatch h
  | e :: l, hl => fun a ha => by
    cases ha with
    | head => exact ⟨w01_in' s e.1 (hl e (List.Mem.head _)).1, InsSwap.m01 e.2 (hl e (List.Mem.head _)).2⟩
    | tail _ h => exact ok01 s l (oks_tl s e l hl) a h

theorem om01 (m : Nat) (l : Oz) (h : OkM m l) : OkM m (xl w01 s01 l) := by
  have q := ok01 (m + 1, m + 1, m + 1, m + 1) l h
  exact q

/-- **the insertion in the exchanged box** -/
theorem qo01 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (l : Oz) (hl : OkS s l) (m : Nat) : qo s (g01 σ) β l m = qo (w01 s) σ β (xl w01 s01 l) m := by
  unfold qo
  rw [n01 s]
  refine (int_recode (C4 s) (c01 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix (w01 s) (w01 y) (s01 μ)) := fun y μ hy hμ => by
    refine lq_eq c c' _ _ ?_ ?_ (h (y, μ) ⟨hy, hμ⟩).symm
    · rw [hc]
      exact (c01 s).lt (y, μ) ⟨hy, hμ⟩
    · rw [hc']
      exact (C4 s).lt (y, μ) ⟨hy, hμ⟩
  have a1 : Act s (g01 σ) β (fun z μ => lq c' (ix s z μ)) = Act (w01 s) σ β (fun z μ => lq c (ix (w01 s) z μ)) :=
    (act_ext s (g01 σ) β _ (fun y μ => lq c (ix (w01 s) (w01 y) (s01 μ))) e).trans (act01 s σ β (fun z μ => lq c (ix (w01 s) z μ)))
  have a2 := vx01 s σ (fun z μ => lq c (ix (w01 s) z μ)) (fun z μ => lq c' (ix s z μ)) e l hl
  rw [qi_val (w01 s) σ β m _ (ok01 s l hl) c (hc.trans (n01 s).symm) uc, qi_val s (g01 σ) β m l hl c' hc' uc', a1, a2]

/-! ## the exchange 12 -/

theorem vx12 (s : St) (σ : St → Nat × Nat → Q) (u u' : St → Nat → H4 Q) (h : ∀ y μ, InS s y → μ < 4 → u' y μ = u (w12 y) (s12 μ)) : ∀ l : Oz, OkS s l →
    vP s (g12 σ) u' l = vP (w12 s) σ u (xl w12 s12 l)
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have a : pt s (g12 σ) ratR.one u' e.1 e.2 = pt (w12 s) σ ratR.one u (w12 e.1) (so (s12 e.2.1) (s12 e.2.2)) :=
      Eq.trans (congrArg (ratR.mul (ratR.mul ratR.one (g12 σ e.1 e.2))) (re4_cg (h e.1 e.2.1 h1.1 b.1) (h _ e.2.2 (nx_in s e.1 h1.1 e.2.1) b.2) (h _ e.2.1 (nx_in s e.1 h1.1 e.2.2) b.1) (h e.1 e.2.2 h1.1 b.2)))
        (pt12 s σ ratR.one u e.1 e.2 b.1 b.2)
    show ratR.mul _ (vP s (g12 σ) u' l) = ratR.mul _ (vP (w12 s) σ u (xl w12 s12 l))
    rw [a, vx12 s σ u u' h l (oks_tl s e l hl)]

theorem ok12 (s : St) : ∀ l : Oz, OkS s l → OkS (w12 s) (xl w12 s12 l)
  | [], _ => fun _ h => nomatch h
  | e :: l, hl => fun a ha => by
    cases ha with
    | head => exact ⟨w12_in' s e.1 (hl e (List.Mem.head _)).1, InsSwap.m12 e.2 (hl e (List.Mem.head _)).2⟩
    | tail _ h => exact ok12 s l (oks_tl s e l hl) a h

theorem om12 (m : Nat) (l : Oz) (h : OkM m l) : OkM m (xl w12 s12 l) := by
  have q := ok12 (m + 1, m + 1, m + 1, m + 1) l h
  exact q

/-- **the insertion in the exchanged box** -/
theorem qo12 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (l : Oz) (hl : OkS s l) (m : Nat) : qo s (g12 σ) β l m = qo (w12 s) σ β (xl w12 s12 l) m := by
  unfold qo
  rw [n12 s]
  refine (int_recode (C4 s) (c12 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix (w12 s) (w12 y) (s12 μ)) := fun y μ hy hμ => by
    refine lq_eq c c' _ _ ?_ ?_ (h (y, μ) ⟨hy, hμ⟩).symm
    · rw [hc]
      exact (c12 s).lt (y, μ) ⟨hy, hμ⟩
    · rw [hc']
      exact (C4 s).lt (y, μ) ⟨hy, hμ⟩
  have a1 : Act s (g12 σ) β (fun z μ => lq c' (ix s z μ)) = Act (w12 s) σ β (fun z μ => lq c (ix (w12 s) z μ)) :=
    (act_ext s (g12 σ) β _ (fun y μ => lq c (ix (w12 s) (w12 y) (s12 μ))) e).trans (act12 s σ β (fun z μ => lq c (ix (w12 s) z μ)))
  have a2 := vx12 s σ (fun z μ => lq c (ix (w12 s) z μ)) (fun z μ => lq c' (ix s z μ)) e l hl
  rw [qi_val (w12 s) σ β m _ (ok12 s l hl) c (hc.trans (n12 s).symm) uc, qi_val s (g12 σ) β m l hl c' hc' uc', a1, a2]

/-! ## the exchange 23 -/

theorem vx23 (s : St) (σ : St → Nat × Nat → Q) (u u' : St → Nat → H4 Q) (h : ∀ y μ, InS s y → μ < 4 → u' y μ = u (w23 y) (s23 μ)) : ∀ l : Oz, OkS s l →
    vP s (g23 σ) u' l = vP (w23 s) σ u (xl w23 s23 l)
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have b := TwistBox.pls_lt e.2 h1.2
    have a : pt s (g23 σ) ratR.one u' e.1 e.2 = pt (w23 s) σ ratR.one u (w23 e.1) (so (s23 e.2.1) (s23 e.2.2)) :=
      Eq.trans (congrArg (ratR.mul (ratR.mul ratR.one (g23 σ e.1 e.2))) (re4_cg (h e.1 e.2.1 h1.1 b.1) (h _ e.2.2 (nx_in s e.1 h1.1 e.2.1) b.2) (h _ e.2.1 (nx_in s e.1 h1.1 e.2.2) b.1) (h e.1 e.2.2 h1.1 b.2)))
        (pt23 s σ ratR.one u e.1 e.2 b.1 b.2)
    show ratR.mul _ (vP s (g23 σ) u' l) = ratR.mul _ (vP (w23 s) σ u (xl w23 s23 l))
    rw [a, vx23 s σ u u' h l (oks_tl s e l hl)]

theorem ok23 (s : St) : ∀ l : Oz, OkS s l → OkS (w23 s) (xl w23 s23 l)
  | [], _ => fun _ h => nomatch h
  | e :: l, hl => fun a ha => by
    cases ha with
    | head => exact ⟨w23_in' s e.1 (hl e (List.Mem.head _)).1, InsSwap.m23 e.2 (hl e (List.Mem.head _)).2⟩
    | tail _ h => exact ok23 s l (oks_tl s e l hl) a h

theorem om23 (m : Nat) (l : Oz) (h : OkM m l) : OkM m (xl w23 s23 l) := by
  have q := ok23 (m + 1, m + 1, m + 1, m + 1) l h
  exact q

/-- **the insertion in the exchanged box** -/
theorem qo23 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (l : Oz) (hl : OkS s l) (m : Nat) : qo s (g23 σ) β l m = qo (w23 s) σ β (xl w23 s23 l) m := by
  unfold qo
  rw [n23 s]
  refine (int_recode (C4 s) (c23 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix (w23 s) (w23 y) (s23 μ)) := fun y μ hy hμ => by
    refine lq_eq c c' _ _ ?_ ?_ (h (y, μ) ⟨hy, hμ⟩).symm
    · rw [hc]
      exact (c23 s).lt (y, μ) ⟨hy, hμ⟩
    · rw [hc']
      exact (C4 s).lt (y, μ) ⟨hy, hμ⟩
  have a1 : Act s (g23 σ) β (fun z μ => lq c' (ix s z μ)) = Act (w23 s) σ β (fun z μ => lq c (ix (w23 s) z μ)) :=
    (act_ext s (g23 σ) β _ (fun y μ => lq c (ix (w23 s) (w23 y) (s23 μ))) e).trans (act23 s σ β (fun z μ => lq c (ix (w23 s) z μ)))
  have a2 := vx23 s σ (fun z μ => lq c (ix (w23 s) z μ)) (fun z μ => lq c' (ix s z μ)) e l hl
  rw [qi_val (w23 s) σ β m _ (ok23 s l hl) c (hc.trans (n23 s).symm) uc, qi_val s (g23 σ) β m l hl c' hc' uc', a1, a2]

/-! ## the signs -/

theorem vp_sg (s : St) (σ τ : St → Nat × Nat → Q) (h : ∀ z, InS s z → ∀ p, p ∈ pls → σ z p = τ z p) (u : St → Nat → H4 Q) : ∀ l : Oz, OkS s l → vP s σ u l = vP s τ u l
  | [], _ => rfl
  | e :: l, hl => by
    have h1 := hl e (List.Mem.head _)
    have a : pt s σ ratR.one u e.1 e.2 = pt s τ ratR.one u e.1 e.2 := congrArg (fun t => ratR.mul (ratR.mul ratR.one t) (pl s u e.1 e.2.1 e.2.2)) (h e.1 h1.1 e.2 h1.2)
    show ratR.mul _ (vP s σ u l) = ratR.mul _ (vP s τ u l)
    rw [a, vp_sg s σ τ h u l (oks_tl s e l hl)]

theorem qo_sg (s : St) (σ τ : St → Nat × Nat → Q) (h : ∀ z, InS s z → ∀ p, p ∈ pls → σ z p = τ z p) (β : Q) (l : Oz) (hl : OkS s l) (m : Nat) :
    qo s σ β l m = qo s τ β l m := int_eq _ _ _ (fun c hc uc => by
  rw [qi_val s σ β m l hl c hc uc, qi_val s τ β m l hl c hc uc, act_sg s σ τ h, vp_sg s σ τ h _ l hl])

/-! ## the lists of ym/ObsBox -/

/-- the site of the slice, the time and the plane -/
def tO : Oz → ObsBox.Ob
  | [] => []
  | e :: l => ((e.1.1, e.1.2.1, e.1.2.2.1), e.1.2.2.2, e.2) :: tO l

theorem pl_of : ∀ p, p ∈ pls → ObsBox.Pl p := all6 _ (.inl InsSwap.j01) (.inl InsSwap.j02) (.inr ⟨0, Nat.succ_pos _, rfl⟩) (.inl InsSwap.j12)
  (.inr ⟨1, Nat.succ_lt_succ (Nat.succ_pos _), rfl⟩) (.inr ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)), rfl⟩)

theorem ok_tO (L : Tr) (m : Nat) (h0 : m < L.1) (h1 : m < L.2.1) (h2 : m < L.2.2) : ∀ l : Oz, OkM m l → ObsBox.Ok L m (tO l)
  | [], _ => fun _ h => nomatch h
  | e :: l, hl => fun a ha => by
    have q := hl e (List.Mem.head _)
    cases ha with
    | head => exact ⟨⟨Nat.lt_of_le_of_lt (Nat.le_of_lt_succ q.1.1) h0, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ q.1.2.1) h1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ q.1.2.2.1) h2⟩, Nat.le_of_lt_succ q.1.2.2.2, pl_of e.2 q.2⟩
    | tail _ h => exact ok_tO L m h0 h1 h2 l (oks_tl _ e l hl) a h

theorem ok_s (m : Nat) (s : St) (h0 : m < s.1) (h1 : m < s.2.1) (h2 : m < s.2.2.1) (h3 : m < s.2.2.2) (l : Oz) (h : OkM m l) : OkS s l := fun e he => by
  have q := h e he
  exact ⟨⟨Nat.lt_of_le_of_lt (Nat.le_of_lt_succ q.1.1) h0, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ q.1.2.1) h1, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ q.1.2.2.1) h2, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ q.1.2.2.2) h3⟩, q.2⟩

theorem op_eq (L : Tr) (σ : Tr → Nat × Nat → Q) (n : Nat) : ∀ l : Oz, ObsBox.Op L σ n (tO l) = pP (bx L n) (sg4 L σ (fun _ => no)) l
  | [] => rfl
  | e :: l => congrArg (mpMul (YL 2 ratR.one [lk (bx L n) (sg4 L σ (fun _ => no)) e.1 e.2])) (op_eq L σ n l)

/-- **the insertion of ym/ObsBox** -/
theorem k_o (g : Q) (L : Tr) (t : Nat) (l : Oz) (hl : OkS (bx L t) l) (m : Nat) : ObsBox.oq L g s0 t (tO l) m = qo (bx L t) (sg F0) (b2 g) l m := by
  have a : ObsBox.oq L g s0 t (tO l) m = qo (bx L t) (sg4 L s0 (fun _ => no)) (b2 g) l m := by
    unfold ObsBox.oq ObsBox.oI qo qI
    rw [op_eq]
  exact a.trans (qo_sg (bx L t) _ _ (fun z _ => all6 (fun p => sg4 L s0 (fun _ => no) z p = sg [] z p) rfl rfl rfl rfl rfl rfl) (b2 g) l hl m)

end ObsSwap

#print axioms ObsSwap.qo01
#print axioms ObsSwap.qo12
#print axioms ObsSwap.qo23
#print axioms ObsSwap.om01
#print axioms ObsSwap.qo_sg
#print axioms ObsSwap.ok_tO
#print axioms ObsSwap.k_o

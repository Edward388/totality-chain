/-
  ym/CertSubL — T45C-g5 step g5-8 (bounds of moved observables, instances): the time translation S (ym/ZShift.sS)
  and the reflection θ (ym/LatLim.sθL) of the periodic box move the links of the box among themselves (θ conjugating
  the reflected time-like links), so they satisfy ym/CertSub.LinkMap, and certified bounds survive them.  Hence the
  time-indexed observable O t = S^t F₀ / θ S^(2K+1−t) F₀ of ym/FamObs satisfies |O t| ≤ 1 at every t as soon as
  |F₀| ≤ 1, and the Cauchy–Schwarz chain of ym/FamObs holds with that single hypothesis on F₀.
    tauL_lt, tauL_ge     exchanges of links below M keep links below M and fix links at or above M
    link_sS, link_sθ     the two LinkMap instances
    bd_sPow              |x| ≤ A ⇒ |S^k x| ≤ A
    bd_O                 |F₀| ≤ 1 ⇒ |O t| ≤ 1 for every t
    fam_chainB           the chain of ym/FamObs.fam_chain from |F₀| ≤ 1
  Lean 4 core only, no axioms.
-/
import ym.CertSub
import ym.FamObs

namespace CertSubL

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenJ CertSub SwapPair SwapBlk
  ThetaDep ThetaEv ThetaVal TransW LatEv ThetaShift

theorem tau_lt (M a b c : Nat) (ha : a < M) (hb : b < M) (hc : c < M) : tau a b c < M := by
  unfold tau
  cases Nat.beq a c with
  | true => exact hb
  | false =>
    cases Nat.beq b c with
    | true => exact ha
    | false => exact hc

theorem tauL_lt (M : Nat) : ∀ ps : List (Nat × Nat), (∀ p, p ∈ ps → p.1 < M ∧ p.2 < M) → ∀ d, d < M → tauL ps d < M
  | [], _, _, hd => hd
  | p :: ps, h, d, hd =>
    tau_lt M p.1 p.2 _ (h p (List.Mem.head _)).1 (h p (List.Mem.head _)).2
      (tauL_lt M ps (fun q hq => h q (List.Mem.tail _ hq)) d hd)

theorem tauL_ge (M : Nat) (ps : List (Nat × Nat)) (h : ∀ p, p ∈ ps → p.1 < M ∧ p.2 < M) (d : Nat) (hd : M ≤ d) :
    tauL ps d = d :=
  tauL_out d ps (fun p hp => ⟨TimeShift.ne_of_lt' (Nat.lt_of_lt_of_le (h p hp).1 hd),
    TimeShift.ne_of_lt' (Nat.lt_of_lt_of_le (h p hp).2 hd)⟩)

theorem mem_or (d : Nat) : ∀ l : List Nat, d ∈ l ∨ (∀ b, b ∈ l → b ≠ d)
  | [] => Or.inr (fun _ hb => nomatch hb)
  | x :: l => by
    cases Nat.decEq x d with
    | isTrue e => exact Or.inl (by rw [← e]; exact List.Mem.head l)
    | isFalse ne =>
      cases mem_or d l with
      | inl h => exact Or.inl (List.Mem.tail x h)
      | inr h =>
        exact Or.inr (fun b hb => by
          cases hb with
          | head => exact ne
          | tail _ h' => exact h b h')

/-- a variable at or above n blocks lies in a block at or above n -/
theorem blk_ge (B n d r v : Nat) (hr : r < B) (e : v = d * B + r) (hv : n * B ≤ v) : n ≤ d := by
  cases Nat.lt_or_ge d n with
  | inl hl =>
    have h1 : d * B + r < n * B := TimeShift.mul_lt_mul_r B hl r hr
    have h2 : n * B ≤ d * B + r := by rw [← e]; exact hv
    exact absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl _)
  | inr hg => exact hg

theorem pos_B (N : Nat) (hN : 0 < N) : 0 < 2 * N * N :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ 1) hN) hN

/-! ## the time translation -/

theorem cyc_bd (K : Nat) : ∀ p, p ∈ TimeShift.cyc (MirrorLink.SL (K + 1)) (2 * K + 1) →
    p.1 < nLinks (K + 1) ∧ p.2 < nLinks (K + 1) := fun p hp => by
  have k := TimeShift.cyc_ok (MirrorLink.SL (K + 1)) (2 * K + 1) (2 * K + 1) (Nat.le_refl _) p hp
  rw [ZShift.nl_cyc K]
  exact ⟨Nat.lt_trans k.1 k.2, k.2⟩

/-- **the time translation moves the links of the box among themselves** -/
theorem link_sS (G : GG) (hN : 0 < G.N) (K : Nat) : LinkMap G (nLinks (K + 1)) (ZShift.sS G.N K) := by
  refine ⟨fun ρ v hv => ?_, fun d hd => ⟨tauL (TimeShift.cyc (MirrorLink.SL (K + 1)) (2 * K + 1)) d,
    tauL_lt _ _ (cyc_bd K) d hd, Or.inl (fun ρ u hu => ?_)⟩⟩
  · obtain ⟨d, r, hr, e⟩ := dec_ex _ (pos_B G.N hN) v
    have hd := blk_ge _ _ d r v hr e hv
    show ρS G.N K ρ v = ρ v
    rw [e, sS_var G.N K d r hr ρ, tauL_ge _ _ (cyc_bd K) d hd]
  · show ρS G.N K ρ (u + d * (2 * G.N * G.N)) = _
    rw [Nat.add_comm u, Nat.add_comm u, sS_var G.N K d u hu ρ]

/-! ## the reflection -/

theorem mir_bd (H : Nat) : ∀ p, p ∈ TorusRefl.mirrorPairs H → p.1 < nLinks H ∧ p.2 < nLinks H := fun p hp => by
  have k := TorusRefl.pairs_ok H p hp
  rw [LatSides.nLinks_eq]
  exact ⟨Nat.lt_trans k.1 k.2, k.2⟩

/-- **the reflection moves the links of the box among themselves, conjugating the reflected time-like links** -/
theorem link_sθ (G : GG) (hN : 0 < G.N) (H : Nat) : LinkMap G (nLinks H) (LatLim.sθL G.N H) := by
  refine ⟨fun ρ v hv => ?_, fun d hd => ⟨tauL (TorusRefl.mirrorPairs H) d, tauL_lt _ _ (mir_bd H) d hd, ?_⟩⟩
  · obtain ⟨d, r, hr, e⟩ := dec_ex _ (pos_B G.N hN) v
    have hd := blk_ge _ _ d r v hr e hv
    show ρθ G.N (TorusRefl.mirrorPairs H) (MirrorBs.bsT H) ρ v = ρ v
    rw [e, ρθ_eq G.N _ _ (ps_ne H) ρ d r hr, tauL_ge _ _ (mir_bd H) d hd,
      sL_ev_out G.N d r hr (MirrorBs.bsT H) (fun b hb => TimeShift.ne_of_lt'
        (Nat.lt_of_lt_of_le (by rw [LatSides.nLinks_eq]; exact LatSides.bsT_lt H b hb) hd)) ρ]
  · cases mem_or (tauL (TorusRefl.mirrorPairs H) d) (MirrorBs.bsT H) with
    | inl hm =>
      refine Or.inr (fun ρ u hu => ?_)
      show ρθ G.N (TorusRefl.mirrorPairs H) (MirrorBs.bsT H) ρ (u + d * (2 * G.N * G.N)) = _
      rw [Nat.add_comm u, ρθ_eq G.N _ _ (ps_ne H) ρ d u hu, ev_star G.N H _ u hu hm ρ]
      unfold stD
      rw [RevBlock.inB_dec (2 * G.N * G.N) _ _ u hu, RevBlock.beq_rfl]
      show evP ρ (shiftUp (tauL (TorusRefl.mirrorPairs H) d * (2 * G.N * G.N))
        (sMat G.N (cmStar (cmVar G.N 0)) (tauL (TorusRefl.mirrorPairs H) d * (2 * G.N * G.N) + u -
          tauL (TorusRefl.mirrorPairs H) d * (2 * G.N * G.N)))) = _
      rw [LibNatSub.add_sub_l, evP_up]
    | inr hm =>
      refine Or.inl (fun ρ u hu => ?_)
      show ρθ G.N (TorusRefl.mirrorPairs H) (MirrorBs.bsT H) ρ (u + d * (2 * G.N * G.N)) = _
      rw [Nat.add_comm u, Nat.add_comm u, ρθ_eq G.N _ _ (ps_ne H) ρ d u hu, sL_ev_out G.N _ u hu (MirrorBs.bsT H) hm ρ]

/-! ## bounds of the family observable -/

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- **|x| ≤ A ⇒ |S^k x| ≤ A** -/
theorem bd_sPow (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (A : Q) :
    ∀ (k : Nat) (x : MP), BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) A x →
      BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) A (ThetaShiftP.sPow G.N K k x)
  | 0, _, hx => hx
  | k + 1, x, hx => bd_subst G h hh hgrp hOX _ _ (link_sS G hN K) A _ (bd_sPow hgrp hOX hN K A k x hx)

/-- **|F₀| ≤ 1 ⇒ |O t| ≤ 1 for every t** -/
theorem bd_O (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (F0 : MP)
    (hF0 : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one F0) (t : Nat) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one (FamObs.O G.N K F0 t) := by
  unfold FamObs.O
  cases Nat.blt t (K + 1) with
  | true => exact bd_sPow G h hh hgrp hOX hN K _ t F0 hF0
  | false =>
    exact bd_subst G h hh hgrp hOX _ _ (link_sθ G hN (K + 1)) _ _
      (bd_sPow G h hh hgrp hOX hN K _ (2 * K + 1 - t) F0 hF0)

include hh in
/-- **the Cauchy–Schwarz chain of the time-indexed observable of F₀, from |F₀| ≤ 1** -/
theorem fam_chainB (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (K : Nat) (β : Q)
    (hβ : ratPos.nn β) (N m0 : Nat) (F0 : MP) (hF : VarsIn (ThetaShiftP.LowV G.N (K + 1) m0) F0)
    (hF0 : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks (K + 1))) ratR.one F0)
    (a b : Nat) (eab : a + b + 1 = 2 * K + 2) (u : Nat → Nat) (h0 : u 0 + 1 = b)
    (n : Nat) (hu : ∀ j, j < n → u (j + 1) + (CSGap.ee j + 1) = u j)
    (E M : Q) (hE : ratPos.nn E) (hE0 : E ≠ ratR.zero) (hTE : ratO.le (LatLimU.TN (K + 1) β N) E)
    (hM : ∀ j, j < n → ratO.le (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K F0 a) (FamObs.O G.N K F0 (u j))) N) M)
    (j : Nat) (hjn : j < n) (hj : a + (CSGap.ee j + 1) + (CSGap.ee j + 1) + (m0 + 1) < K + 1) :
    ratO.le
      (ratR.mul (ratR.add (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K F0 a) (FamObs.O G.N K F0 (u j))) N) (ratR.add E E))
        (ratR.add (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K F0 a) (FamObs.O G.N K F0 (u j))) N) (ratR.add E E)))
      (ratR.add (ratR.mul (ratR.add (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K F0 a) (FamObs.O G.N K F0 b)) N) (ratR.add E E))
          (ratR.add (ZNG G h (K + 1) β (mpMul (FamObs.O G.N K F0 a) (FamObs.O G.N K F0 (u (j + 1)))) N) (ratR.add E E)))
        (ratR.add (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) M) (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) E))) :=
  FamObs.fam_chain G h hh hgrp hOX hN K β hβ N m0 F0 hF (fun t _ => bd_O G h hh hgrp hOX hN K F0 hF0 t)
    a b eab u h0 n hu E M hE hE0 hTE hM j hjn hj

end

end CertSubL

#print axioms CertSubL.tauL_lt
#print axioms CertSubL.tauL_ge
#print axioms CertSubL.link_sS
#print axioms CertSubL.link_sθ
#print axioms CertSubL.bd_sPow
#print axioms CertSubL.bd_O
#print axioms CertSubL.fam_chainB

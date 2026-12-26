/-
  lib/acc/AccEch2.lean — T46 shared library, P vs NP cell 5' (round 585, Yu ladder Y4c). Building echelon lists:
  fnz finds the first nonzero coordinate below N; ins E w reduces w and, if the remainder r is nonzero at q, adds the
  normalized pivot (q, r / r q) and clears column q in the old entries (upd). ins keeps the echelon invariant (ins_ech)
  and span(ins E w) = span(w :: E) (ins_span1, ins_span2). ech L folds ins over a list: Ech (ech_ok), same span as L
  (ech_span1, ech_span2), at most |L| entries (ech_len), and its vectors are linearly independent (ech_indep).
    fnz, fnz_none, fnz_some, upd, mem_upd, ins, ins_ech, ins_span1, ins_span2, ech, ech_ok, ech_span1, ech_span2,
    ech_len, Indep, lcF_vanish, ech_indep
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEch
namespace LibAccEch2
set_option autoImplicit false
open DetChain
open LibAccVecSp (lcF lcF_inSp InSp inSp_lcF inSp_trans inSp_mono lcF_add lcF_smul lcF_zero)
open LibAccEch (DF vs red Ech red_split red_piv red_span)

variable {R : Type} (K : CRing R)

/-- First coordinate below M where dz is false. -/
def fnz (dz : R → Bool) (r : Nat → R) : Nat → Option Nat
  | 0 => none
  | M + 1 => match fnz dz r M with
    | some j => some j
    | none => cond (dz (r M)) none (some M)

theorem fnz_none (dz : R → Bool) (r : Nat → R) : ∀ M, fnz dz r M = none → ∀ j, j < M → dz (r j) = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | M + 1, h, j, hj => by
    cases hM : fnz dz r M with
    | some q =>
      have h' : fnz dz r (M + 1) = some q := by show (match fnz dz r M with | some j => some j | none => _) = _; rw [hM]
      rw [h'] at h; exact nomatch h
    | none =>
      have h' : fnz dz r (M + 1) = cond (dz (r M)) none (some M) := by
        show (match fnz dz r M with | some j => some j | none => cond (dz (r M)) none (some M)) = _; rw [hM]
      rw [h'] at h
      match Nat.le.dest (Nat.le_of_lt_succ hj) with
      | ⟨0, hk⟩ =>
        have e : j = M := hk
        rw [e]; revert h; cases dz (r M) <;> intro h
        · have h2 : some M = none := h
          exact nomatch h2
        · rfl
      | ⟨k + 1, hk⟩ => exact fnz_none dz r M hM j (Nat.le.intro ((Nat.succ_add j k).trans hk))

theorem fnz_some (dz : R → Bool) (r : Nat → R) : ∀ M q, fnz dz r M = some q → q < M ∧ dz (r q) = false
  | 0, _, h => nomatch h
  | M + 1, q, h => by
    cases hM : fnz dz r M with
    | some j =>
      have h' : fnz dz r (M + 1) = some j := by show (match fnz dz r M with | some j => some j | none => _) = _; rw [hM]
      rw [h'] at h
      have e : j = q := Option.some.inj h
      rw [← e]; obtain ⟨a, b⟩ := fnz_some dz r M j hM; exact ⟨Nat.lt_succ_of_lt a, b⟩
    | none =>
      have h' : fnz dz r (M + 1) = cond (dz (r M)) none (some M) := by
        show (match fnz dz r M with | some j => some j | none => cond (dz (r M)) none (some M)) = _; rw [hM]
      rw [h'] at h
      revert h; cases hd : dz (r M) <;> intro h
      · have e : M = q := Option.some.inj h
        rw [← e]; exact ⟨Nat.lt_succ_self M, hd⟩
      · have h2 : (none : Option Nat) = some q := h
        exact nomatch h2

/-- Clear column q in every entry using the new pivot vector v. -/
def upd (q : Nat) (v : Nat → R) : List (Nat × (Nat → R)) → List (Nat × (Nat → R))
  | [] => []
  | e :: E => (e.1, fun i => K.add (e.2 i) (K.neg (K.mul (e.2 q) (v i)))) :: upd q v E

theorem mem_upd (q : Nat) (v : Nat → R) : ∀ (E : List (Nat × (Nat → R))) f, f ∈ upd K q v E →
    ∃ g, g ∈ E ∧ f = (g.1, fun i => K.add (g.2 i) (K.neg (K.mul (g.2 q) (v i))))
  | [], _, h => nomatch h
  | e :: E, f, h => by
    cases h with
    | head => exact ⟨e, List.Mem.head E, rfl⟩
    | tail _ hm => obtain ⟨g, hg, he⟩ := mem_upd q v E f hm; exact ⟨g, List.Mem.tail e hg, he⟩

theorem upd_ech (N q : Nat) (v : Nat → R) (hv : v q = K.one) :
    ∀ (E : List (Nat × (Nat → R))), Ech K N E → (∀ g, g ∈ E → v g.1 = K.zero) → Ech K N (upd K q v E)
  | [], _, _ => trivial
  | e :: E, hE, hz => by
    obtain ⟨h0, h1, h2, h3⟩ := hE
    have hze : v e.1 = K.zero := hz e (List.Mem.head E)
    refine ⟨h0, ?_, ?_, upd_ech N q v hv E h3 (fun g hg => hz g (List.Mem.tail e hg))⟩
    · show K.add (e.2 e.1) (K.neg (K.mul (e.2 q) (v e.1))) = K.one
      rw [h1, hze]; lib_ring
    · intro f hf
      obtain ⟨g, hg, he⟩ := mem_upd K q v E f hf
      rw [he]
      have hzg : v g.1 = K.zero := hz g (List.Mem.tail e hg)
      refine ⟨?_, ?_⟩
      · show K.add (e.2 g.1) (K.neg (K.mul (e.2 q) (v g.1))) = K.zero
        rw [(h2 g hg).1, hzg]; lib_ring
      · show K.add (g.2 e.1) (K.neg (K.mul (g.2 q) (v e.1))) = K.zero
        rw [(h2 g hg).2, hze]; lib_ring

/-- Insert w into the echelon list E. -/
def ins (F : DF K) (N : Nat) (E : List (Nat × (Nat → R))) (w : Nat → R) : List (Nat × (Nat → R)) :=
  match fnz F.dz (red K E w) N with
  | none => E
  | some q => (q, fun i => K.mul (F.inv (red K E w q)) (red K E w i)) ::
      upd K q (fun i => K.mul (F.inv (red K E w q)) (red K E w i)) E

theorem ins_ech (F : DF K) (N : Nat) (E : List (Nat × (Nat → R))) (hE : Ech K N E) (w : Nat → R) : Ech K N (ins K F N E w) := by
  unfold ins
  cases hq : fnz F.dz (red K E w) N with
  | none => exact hE
  | some q =>
    obtain ⟨hqN, hqz⟩ := fnz_some F.dz _ N q hq
    let v : Nat → R := fun i => K.mul (F.inv (red K E w q)) (red K E w i)
    have hv : v q = K.one := F.hinv _ hqz
    have hvz : ∀ g, g ∈ E → v g.1 = K.zero := fun g hg => by
      show K.mul (F.inv (red K E w q)) (red K E w g.1) = K.zero
      rw [red_piv K N E hE w g hg]; lib_ring
    refine ⟨hqN, hv, ?_, upd_ech K N q v hv E hE hvz⟩
    intro f hf
    obtain ⟨g, hg, he⟩ := mem_upd K q v E f hf
    rw [he]
    refine ⟨hvz g hg, ?_⟩
    show K.add (g.2 q) (K.neg (K.mul (g.2 q) (v q))) = K.zero
    rw [hv]; lib_ring

theorem vs_mem (E : List (Nat × (Nat → R))) (u : Nat → R) (h : u ∈ vs E) : ∃ g, g ∈ E ∧ g.2 = u := by
  induction E with
  | nil => exact nomatch h
  | cons g G ih =>
    cases h with
    | head => exact ⟨g, List.Mem.head G, rfl⟩
    | tail _ hm => obtain ⟨f, hf, he⟩ := ih hm; exact ⟨f, List.Mem.tail g hf, he⟩

theorem mem_vs (E : List (Nat × (Nat → R))) (g : Nat × (Nat → R)) (h : g ∈ E) : g.2 ∈ vs E := by
  induction E with
  | nil => exact nomatch h
  | cons f G ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ hm => exact List.Mem.tail _ (ih hm)

/-- span(ins E w) is inside span(w :: E). -/
theorem ins_span1 (F : DF K) (N : Nat) (E : List (Nat × (Nat → R))) (w : Nat → R) :
    ∀ u, InSp K N (vs (ins K F N E w)) u → InSp K N (w :: vs E) u := by
  have hr : InSp K N (w :: vs E) (red K E w) := by
    obtain ⟨a, ha⟩ := red_split K E w
    have h1 : InSp K N (w :: vs E) w := InSp.gen w (List.Mem.head _)
    have h2 : InSp K N (w :: vs E) (lcF K (vs E) a) := inSp_mono K N _ _ (fun x hx => List.Mem.tail w hx) _ (lcF_inSp K N _ a)
    refine InSp.congr _ _ (InSp.add _ _ h1 (InSp.smul (K.neg K.one) _ h2)) (fun j _ => ?_)
    show K.add (w j) (K.mul (K.neg K.one) (lcF K (vs E) a j)) = red K E w j
    have e := ha j
    have r : red K E w j = K.add (K.add (red K E w j) (lcF K (vs E) a j)) (K.mul (K.neg K.one) (lcF K (vs E) a j)) := by lib_ring
    rw [r, ← e]
  apply inSp_trans K N
  intro m hm
  unfold ins at hm
  cases hq : fnz F.dz (red K E w) N with
  | none => rw [hq] at hm; exact InSp.gen m (List.Mem.tail w hm)
  | some q =>
    rw [hq] at hm
    let v : Nat → R := fun i => K.mul (F.inv (red K E w q)) (red K E w i)
    have hvs : InSp K N (w :: vs E) v := InSp.smul _ _ hr
    cases hm with
    | head => exact hvs
    | tail _ hm' =>
      obtain ⟨f, hf, hfe⟩ := vs_mem _ m hm'
      obtain ⟨g, hg, he⟩ := mem_upd K q v E f hf
      rw [← hfe, he]
      exact InSp.add _ _ (InSp.gen _ (List.Mem.tail w (mem_vs E g hg))) (InSp.smul _ _ (InSp.smul _ _ hvs))
        |> fun h => InSp.congr _ _ h (fun j _ => by
          show K.add (g.2 j) (K.mul (K.neg (g.2 q)) (K.mul K.one (v j))) = K.add (g.2 j) (K.neg (K.mul (g.2 q) (v j))); lib_ring)

theorem upd_mem (q : Nat) (v : Nat → R) : ∀ (E : List (Nat × (Nat → R))) g, g ∈ E →
    (g.1, fun i => K.add (g.2 i) (K.neg (K.mul (g.2 q) (v i)))) ∈ upd K q v E
  | [], _, h => nomatch h
  | e :: E, g, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ hm => exact List.Mem.tail _ (upd_mem q v E g hm)

/-- span(w :: E) is inside span(ins E w). -/
theorem ins_span2 (F : DF K) (N : Nat) (E : List (Nat × (Nat → R))) (w : Nat → R) :
    ∀ u, InSp K N (w :: vs E) u → InSp K N (vs (ins K F N E w)) u := by
  apply inSp_trans K N
  unfold ins
  cases hq : fnz F.dz (red K E w) N with
  | none =>
    intro m hm
    cases hm with
    | head =>
      obtain ⟨a, ha⟩ := red_split K E w
      refine InSp.congr _ _ (lcF_inSp K N (vs E) a) (fun j hj => ?_)
      rw [ha j, F.hz _ (fnz_none F.dz _ N hq j hj)]; lib_ring
    | tail _ hm' => exact InSp.gen m hm'
  | some q =>
    obtain ⟨_, hqz⟩ := fnz_some F.dz _ N q hq
    let v : Nat → R := fun i => K.mul (F.inv (red K E w q)) (red K E w i)
    let L := vs ((q, v) :: upd K q v E)
    have hvL : InSp K N L v := InSp.gen v (List.Mem.head _)
    have hold : ∀ u, u ∈ vs E → InSp K N L u := by
      intro u hu
      obtain ⟨g, hg, hge⟩ := vs_mem E u hu
      have hmem := upd_mem K q v E g hg
      have h1 : InSp K N L (fun i => K.add (g.2 i) (K.neg (K.mul (g.2 q) (v i)))) :=
        InSp.gen _ (List.Mem.tail v (mem_vs _ _ hmem))
      rw [← hge]
      exact InSp.congr _ _ (InSp.add _ _ h1 (InSp.smul (g.2 q) _ hvL)) (fun j _ => by
        show K.add (K.add (g.2 j) (K.neg (K.mul (g.2 q) (v j)))) (K.mul (g.2 q) (v j)) = g.2 j; lib_ring)
    intro m hm
    cases hm with
    | head =>
      obtain ⟨a, ha⟩ := red_split K E w
      have hlc : InSp K N L (lcF K (vs E) a) := inSp_trans K N L (vs E) hold _ (lcF_inSp K N _ a)
      have hrv : InSp K N L (red K E w) := InSp.congr _ _ (InSp.smul (red K E w q) _ hvL) (fun j _ => by
        show K.mul (red K E w q) (K.mul (F.inv (red K E w q)) (red K E w j)) = red K E w j
        have e : K.mul (red K E w q) (K.mul (F.inv (red K E w q)) (red K E w j))
            = K.mul (K.mul (F.inv (red K E w q)) (red K E w q)) (red K E w j) := by lib_ring
        rw [e, F.hinv _ hqz]; lib_ring)
      exact InSp.congr _ _ (InSp.add _ _ hrv hlc) (fun j _ => (ha j).symm)
    | tail _ hm' => exact hold m hm'

/-- Echelon form of a list. -/
def ech (F : DF K) (N : Nat) : List (Nat → R) → List (Nat × (Nat → R))
  | [] => []
  | w :: L => ins K F N (ech F N L) w

theorem ech_ok (F : DF K) (N : Nat) : ∀ L : List (Nat → R), Ech K N (ech K F N L)
  | [] => trivial
  | w :: L => ins_ech K F N _ (ech_ok F N L) w

theorem ech_span1 (F : DF K) (N : Nat) : ∀ (L : List (Nat → R)) u, InSp K N (vs (ech K F N L)) u → InSp K N L u
  | [], _, h => h
  | w :: L, u, h => by
    have h1 := ins_span1 K F N (ech K F N L) w u h
    refine inSp_trans K N (w :: L) (w :: vs (ech K F N L)) (fun m hm => ?_) u h1
    cases hm with
    | head => exact InSp.gen w (List.Mem.head L)
    | tail _ hm' => exact inSp_mono K N L (w :: L) (fun x hx => List.Mem.tail w hx) m (ech_span1 F N L m (InSp.gen m hm'))

theorem ech_span2 (F : DF K) (N : Nat) : ∀ (L : List (Nat → R)) u, InSp K N L u → InSp K N (vs (ech K F N L)) u
  | [], _, h => h
  | w :: L, u, h => by
    apply ins_span2 K F N (ech K F N L) w u
    refine inSp_trans K N (w :: vs (ech K F N L)) (w :: L) (fun m hm => ?_) u h
    cases hm with
    | head => exact InSp.gen w (List.Mem.head _)
    | tail _ hm' => exact inSp_mono K N _ _ (fun x hx => List.Mem.tail w hx) m (ech_span2 F N L m (InSp.gen m hm'))

theorem upd_len (q : Nat) (v : Nat → R) : ∀ E : List (Nat × (Nat → R)), (upd K q v E).length = E.length
  | [] => rfl
  | _ :: E => congrArg (· + 1) (upd_len q v E)

theorem ech_len (F : DF K) (N : Nat) : ∀ L : List (Nat → R), (ech K F N L).length ≤ L.length
  | [] => Nat.le_refl 0
  | w :: L => by
    show (ins K F N (ech K F N L) w).length ≤ L.length + 1
    unfold ins
    cases fnz F.dz (red K (ech K F N L) w) N with
    | none => exact Nat.le_succ_of_le (ech_len F N L)
    | some q =>
      show (upd K q _ (ech K F N L)).length + 1 ≤ L.length + 1
      rw [upd_len]; exact Nat.succ_le_succ (ech_len F N L)

/-- Linear independence on N coordinates. -/
def Indep (N : Nat) (L : List (Nat → R)) : Prop :=
  ∀ c : Nat → R, (∀ j, j < N → lcF K L c j = K.zero) → ∀ i, i < L.length → c i = K.zero

theorem lcF_vanish (q : Nat) : ∀ (L : List (Nat → R)) (c : Nat → R), (∀ v, v ∈ L → v q = K.zero) → lcF K L c q = K.zero
  | [], _, _ => rfl
  | v :: L, c, h => by
    show K.add (K.mul (c 0) (v q)) (lcF K L (fun i => c (i + 1)) q) = K.zero
    rw [h v (List.Mem.head L), lcF_vanish q L _ (fun u hu => h u (List.Mem.tail v hu))]; lib_ring

theorem vs_len : ∀ E : List (Nat × (Nat → R)), (vs E).length = E.length
  | [] => rfl
  | _ :: E => congrArg (· + 1) (vs_len E)

/-- **Echelon vectors are independent.** -/
theorem ech_indep (N : Nat) : ∀ E : List (Nat × (Nat → R)), Ech K N E → Indep K N (vs E)
  | [], _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | e :: E, hE, c, hc, i, hi => by
    obtain ⟨h0, h1, h2, h3⟩ := hE
    have hv : ∀ v, v ∈ vs E → v e.1 = K.zero := fun v hv => by
      obtain ⟨g, hg, he⟩ := vs_mem E v hv; rw [← he]; exact (h2 g hg).2
    have hp := hc e.1 h0
    have c0 : c 0 = K.zero := by
      have q : lcF K (vs (e :: E)) c e.1 = K.add (K.mul (c 0) (e.2 e.1)) (lcF K (vs E) (fun i => c (i + 1)) e.1) := rfl
      rw [q, h1, lcF_vanish K e.1 (vs E) _ hv] at hp
      have r : c 0 = K.add (K.mul (c 0) K.one) K.zero := by lib_ring
      rw [r, hp]
    have ht : ∀ j, j < N → lcF K (vs E) (fun i => c (i + 1)) j = K.zero := fun j hj => by
      have q := hc j hj
      have q' : lcF K (vs (e :: E)) c j = K.add (K.mul (c 0) (e.2 j)) (lcF K (vs E) (fun i => c (i + 1)) j) := rfl
      rw [q', c0] at q
      have r : lcF K (vs E) (fun i => c (i + 1)) j = K.add (K.add (K.mul K.zero (e.2 j)) (lcF K (vs E) (fun i => c (i + 1)) j)) K.zero := by lib_ring
      rw [r, q]; lib_ring
    match i, hi with
    | 0, _ => exact c0
    | i + 1, hi => exact ech_indep N E h3 (fun i => c (i + 1)) ht i (Nat.lt_of_succ_lt_succ hi)

end LibAccEch2

#print axioms LibAccEch2.fnz
#print axioms LibAccEch2.fnz_none
#print axioms LibAccEch2.fnz_some
#print axioms LibAccEch2.upd
#print axioms LibAccEch2.mem_upd
#print axioms LibAccEch2.upd_ech
#print axioms LibAccEch2.ins
#print axioms LibAccEch2.ins_ech
#print axioms LibAccEch2.vs_mem
#print axioms LibAccEch2.mem_vs
#print axioms LibAccEch2.ins_span1
#print axioms LibAccEch2.upd_mem
#print axioms LibAccEch2.ins_span2
#print axioms LibAccEch2.ech
#print axioms LibAccEch2.ech_ok
#print axioms LibAccEch2.ech_span1
#print axioms LibAccEch2.ech_span2
#print axioms LibAccEch2.upd_len
#print axioms LibAccEch2.ech_len
#print axioms LibAccEch2.Indep
#print axioms LibAccEch2.lcF_vanish
#print axioms LibAccEch2.vs_len
#print axioms LibAccEch2.ech_indep

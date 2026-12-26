/-
  lib/acc/AccAvoid.lean — T46 shared library, P vs NP cell 5' (round 594, Yu ladder Y5b). Avoiding finitely many
  subspaces, as in Lemma 6 of Yu ("U is not a finite union of proper subspaces"), constructively: a Boolean span test
  memB with its specification; a vector v + c z with distinct scalars c lies in a fixed span for at most one c when v or
  z is outside it (atmost1); so among |Gs| + 1 distinct scalars one avoids every span in Gs (avoid), and a vector of
  span(U) avoiding all of Gs exists once each span in Gs misses some vector of span(U) (avoid_all). The field only has
  to supply a sequence e of pairwise distinct elements (Gen).
    allZ, allZ_true, allZ_false, memB, memB_true, memB_false, Dist, flt, flt_len, flt_mem, flt_good, flt_dist, atmost1,
    avoid, Gen, csL, csL_len, csL_dist, avoid_all
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccElim
namespace LibAccAvoid
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld)
open LibAccVecSp (lcF InSp inSp_lcF inSp_trans lcF_inSp)
open LibAccEch (red red_split red_span)
open LibAccEch2 (Indep ech ech_ok ech_span1 ech_span2)
open LibAccElim (toDF)
open LibAccMS (dz_of_zero)

variable {R : Type} {K : CRing R}

def allZ (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | M + 1 => allZ p M && p M

theorem allZ_true (p : Nat → Bool) : ∀ M, allZ p M = true → ∀ j, j < M → p j = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | M + 1, h, j, hj => by
    have h' : (allZ p M && p M) = true := h
    cases e1 : allZ p M
    · rw [e1] at h'; exact Bool.noConfusion h'
    · cases e2 : p M
      · rw [e1, e2] at h'; exact Bool.noConfusion h'
      · match Nat.le.dest (Nat.le_of_lt_succ hj) with
        | ⟨0, hk⟩ => have e : j = M := hk; rw [e]; exact e2
        | ⟨k + 1, hk⟩ => exact allZ_true p M e1 j (Nat.le.intro ((Nat.succ_add j k).trans hk))

theorem allZ_false (p : Nat → Bool) : ∀ M, allZ p M = false → ∃ j, j < M ∧ p j = false
  | 0, h => Bool.noConfusion h
  | M + 1, h => by
    have h' : (allZ p M && p M) = false := h
    cases e1 : allZ p M
    · obtain ⟨j, hj, hp⟩ := allZ_false p M e1; exact ⟨j, Nat.lt_succ_of_lt hj, hp⟩
    · cases e2 : p M
      · exact ⟨M, Nat.lt_succ_self M, e2⟩
      · rw [e1, e2] at h'; exact Bool.noConfusion h'

/-- **Boolean span test.** -/
def memB (F : Fld K) (N : Nat) (L : List (Nat → R)) (w : Nat → R) : Bool :=
  allZ (fun j => F.dz (red K (ech K (toDF F) N L) w j)) N

theorem memB_true (F : Fld K) (N : Nat) (L : List (Nat → R)) (w : Nat → R) (h : memB F N L w = true) : InSp K N L w := by
  have hz := allZ_true _ N h
  apply ech_span1 K (toDF F) N L w
  obtain ⟨a, ha⟩ := red_split K (ech K (toDF F) N L) w
  refine InSp.congr _ _ (lcF_inSp K N _ a) (fun j hj => ?_)
  rw [ha j, F.hz _ (hz j hj)]; lib_ring

theorem memB_false (F : Fld K) (N : Nat) (L : List (Nat → R)) (w : Nat → R) (h : memB F N L w = false) : ¬ InSp K N L w := by
  intro hm
  obtain ⟨j, hj, hp⟩ := allZ_false _ N h
  exact F.hnz _ hp (red_span K N _ (ech_ok K (toDF F) N L) w (ech_span2 K (toDF F) N L w hm) j hj)

/-- Pairwise distinct scalars. -/
def Dist (F : Fld K) : List R → Prop
  | [] => True
  | c :: cs => (∀ d, d ∈ cs → F.dz (K.add c (K.neg d)) = false) ∧ Dist F cs

/-- Filter. -/
def flt (p : R → Bool) : List R → List R
  | [] => []
  | c :: cs => cond (p c) (c :: flt p cs) (flt p cs)

theorem flt_mem (p : R → Bool) : ∀ (cs : List R) c, c ∈ flt p cs → c ∈ cs ∧ p c = true
  | [], _, h => nomatch h
  | d :: cs, c, h => by
    cases e : p d
    · have q : flt p (d :: cs) = flt p cs := by show cond (p d) _ _ = _; rw [e]; rfl
      rw [q] at h
      obtain ⟨a, b⟩ := flt_mem p cs c h; exact ⟨List.Mem.tail d a, b⟩
    · have q : flt p (d :: cs) = d :: flt p cs := by show cond (p d) _ _ = _; rw [e]; rfl
      rw [q] at h
      cases h with
      | head => exact ⟨List.Mem.head cs, e⟩
      | tail _ h2 => obtain ⟨a, b⟩ := flt_mem p cs c h2; exact ⟨List.Mem.tail d a, b⟩

theorem flt_all (p : R → Bool) : ∀ (cs : List R), (∀ c, c ∈ cs → p c = true) → flt p cs = cs
  | [], _ => rfl
  | d :: cs, h => by
    show cond (p d) (d :: flt p cs) (flt p cs) = d :: cs
    rw [h d (List.Mem.head cs), flt_all p cs (fun c hc => h c (List.Mem.tail d hc))]; rfl

theorem flt_dist (F : Fld K) (p : R → Bool) : ∀ (cs : List R), Dist F cs → Dist F (flt p cs)
  | [], _ => trivial
  | d :: cs, h => by
    cases e : p d
    · have q : flt p (d :: cs) = flt p cs := by show cond (p d) _ _ = _; rw [e]; rfl
      rw [q]; exact flt_dist F p cs h.2
    · have q : flt p (d :: cs) = d :: flt p cs := by show cond (p d) _ _ = _; rw [e]; rfl
      rw [q]; exact ⟨fun c hc => h.1 c (flt_mem p cs c hc).1, flt_dist F p cs h.2⟩

/-- At most one element fails p ⇒ the filter loses at most one. -/
theorem flt_len (F : Fld K) (p : R → Bool)
    (h1 : ∀ c d, F.dz (K.add c (K.neg d)) = false → p c = false → p d = false → False) :
    ∀ (cs : List R), Dist F cs → cs.length ≤ (flt p cs).length + 1
  | [], _ => Nat.zero_le _
  | d :: cs, h => by
    cases e : p d
    · have q : flt p (d :: cs) = flt p cs := by show cond (p d) _ _ = _; rw [e]; rfl
      rw [q, flt_all p cs (fun c hc => by
        cases ec : p c
        · exact absurd (h1 d c (h.1 c hc) e ec) id
        · rfl)]
      exact Nat.le_refl _
    · have q : flt p (d :: cs) = d :: flt p cs := by show cond (p d) _ _ = _; rw [e]; rfl
      rw [q]; exact Nat.succ_le_succ (flt_len F p h1 cs h.2)

/-- **v + c z lies in span G for at most one c**, when v or z is outside span G. -/
theorem atmost1 (F : Fld K) (N : Nat) (G : List (Nat → R)) (v z : Nat → R) (hvz : ¬ InSp K N G v ∨ ¬ InSp K N G z)
    (c d : R) (hcd : F.dz (K.add c (K.neg d)) = false)
    (hc : InSp K N G (fun t => K.add (v t) (K.mul c (z t)))) (hd : InSp K N G (fun t => K.add (v t) (K.mul d (z t)))) : False := by
  let i := F.inv (K.add c (K.neg d))
  have hz : InSp K N G z := by
    refine InSp.congr _ _ (InSp.smul i _ (InSp.add _ _ hc (InSp.smul (K.neg K.one) _ hd))) (fun t _ => ?_)
    show K.mul i (K.add (K.add (v t) (K.mul c (z t))) (K.mul (K.neg K.one) (K.add (v t) (K.mul d (z t))))) = z t
    have e : K.mul i (K.add (K.add (v t) (K.mul c (z t))) (K.mul (K.neg K.one) (K.add (v t) (K.mul d (z t)))))
        = K.mul (K.mul i (K.add c (K.neg d))) (z t) := by lib_ring
    rw [e, show K.mul i (K.add c (K.neg d)) = K.one from F.hinv _ hcd]; lib_ring
  have hv : InSp K N G v := by
    refine InSp.congr _ _ (InSp.add _ _ hc (InSp.smul (K.neg c) _ hz)) (fun t _ => ?_)
    show K.add (K.add (v t) (K.mul c (z t))) (K.mul (K.neg c) (z t)) = v t; lib_ring
  cases hvz with
  | inl h => exact h hv
  | inr h => exact h hz

/-- **Avoiding a list of spans with |Gs| + 1 distinct scalars.** -/
theorem avoid (F : Fld K) (N : Nat) (v z : Nat → R) : ∀ (Gs : List (List (Nat → R))) (cs : List R), Dist F cs →
    Gs.length + 1 ≤ cs.length → (∀ G, G ∈ Gs → ¬ InSp K N G v ∨ ¬ InSp K N G z) →
    ∃ c, c ∈ cs ∧ ∀ G, G ∈ Gs → ¬ InSp K N G (fun t => K.add (v t) (K.mul c (z t)))
  | [], [], _, hl, _ => absurd hl (Nat.not_succ_le_zero 0)
  | [], c :: _, _, _, _ => ⟨c, List.Mem.head _, fun _ h => nomatch h⟩
  | G :: Gs, cs, hd, hl, hG => by
    let p : R → Bool := fun c => !memB F N G (fun t => K.add (v t) (K.mul c (z t)))
    have hp1 : ∀ c d, F.dz (K.add c (K.neg d)) = false → p c = false → p d = false → False := by
      intro c d hcd ec ed
      have ec' : memB F N G (fun t => K.add (v t) (K.mul c (z t))) = true := by
        cases q : memB F N G (fun t => K.add (v t) (K.mul c (z t)))
        · have : p c = true := by show (!memB F N G _) = true; rw [q]; rfl
          rw [ec] at this; exact Bool.noConfusion this
        · rfl
      have ed' : memB F N G (fun t => K.add (v t) (K.mul d (z t))) = true := by
        cases q : memB F N G (fun t => K.add (v t) (K.mul d (z t)))
        · have : p d = true := by show (!memB F N G _) = true; rw [q]; rfl
          rw [ed] at this; exact Bool.noConfusion this
        · rfl
      exact atmost1 F N G v z (hG G (List.Mem.head Gs)) c d hcd (memB_true F N G _ ec') (memB_true F N G _ ed')
    have hlen := flt_len F p hp1 cs hd
    obtain ⟨c, hc, hgood⟩ := avoid F N v z Gs (flt p cs) (flt_dist F p cs hd)
      (Nat.le_of_succ_le_succ (Nat.le_trans hl hlen)) (fun G' hG' => hG G' (List.Mem.tail G hG'))
    obtain ⟨hcs, hpc⟩ := flt_mem p cs c hc
    refine ⟨c, hcs, fun G' hG' => ?_⟩
    cases hG' with
    | head =>
      apply memB_false
      cases q : memB F N G (fun t => K.add (v t) (K.mul c (z t)))
      · rfl
      · have : p c = false := by show (!memB F N G _) = false; rw [q]; rfl
        rw [hpc] at this; exact Bool.noConfusion this
    | tail _ h => exact hgood G' h

/-- A sequence of pairwise distinct scalars. -/
def Gen (F : Fld K) (e : Nat → R) : Prop := ∀ i j, i ≠ j → F.dz (K.add (e i) (K.neg (e j))) = false

/-- [e (M-1), ..., e 0]. -/
def csL (e : Nat → R) : Nat → List R
  | 0 => []
  | M + 1 => e M :: csL e M

theorem csL_len (e : Nat → R) : ∀ M, (csL e M).length = M
  | 0 => rfl
  | M + 1 => congrArg (· + 1) (csL_len e M)

theorem csL_mem (e : Nat → R) : ∀ M d, d ∈ csL e M → ∃ j, j < M ∧ d = e j
  | 0, _, h => nomatch h
  | M + 1, d, h => by
    cases h with
    | head => exact ⟨M, Nat.lt_succ_self M, rfl⟩
    | tail _ h2 => obtain ⟨j, hj, he⟩ := csL_mem e M d h2; exact ⟨j, Nat.lt_succ_of_lt hj, he⟩

theorem csL_dist (F : Fld K) (e : Nat → R) (he : Gen F e) : ∀ M, Dist F (csL e M)
  | 0 => trivial
  | M + 1 => ⟨fun d hd => by
      obtain ⟨j, hj, hdj⟩ := csL_mem e M d hd
      rw [hdj]; exact he M j (fun q => by rw [q] at hj; exact Nat.lt_irrefl j hj), csL_dist F e he M⟩

/-- **A vector of span(U) outside every span in Gs.** -/
theorem avoid_all (F : Fld K) (N : Nat) (e : Nat → R) (he : Gen F e) (U : List (Nat → R)) :
    ∀ Gs : List (List (Nat → R)), (∀ G, G ∈ Gs → ∃ z, InSp K N U z ∧ ¬ InSp K N G z) →
      ∃ v, InSp K N U v ∧ ∀ G, G ∈ Gs → ¬ InSp K N G v
  | [], _ => ⟨fun _ => K.zero, InSp.zero, fun _ h => nomatch h⟩
  | G :: Gs, hw => by
    obtain ⟨v, hv, hav⟩ := avoid_all F N e he U Gs (fun G' h => hw G' (List.Mem.tail G h))
    obtain ⟨z, hz, hzG⟩ := hw G (List.Mem.head Gs)
    obtain ⟨c, _, hc⟩ := avoid F N v z (G :: Gs) (csL e (Gs.length + 2)) (csL_dist F e he _)
      (by rw [csL_len]; exact Nat.le_refl _) (fun G' h => by
        cases h with
        | head => exact Or.inr hzG
        | tail _ h2 => exact Or.inl (hav G' h2))
    exact ⟨_, InSp.add _ _ hv (InSp.smul c z hz), hc⟩

end LibAccAvoid

#print axioms LibAccAvoid.allZ
#print axioms LibAccAvoid.allZ_true
#print axioms LibAccAvoid.allZ_false
#print axioms LibAccAvoid.memB
#print axioms LibAccAvoid.memB_true
#print axioms LibAccAvoid.memB_false
#print axioms LibAccAvoid.Dist
#print axioms LibAccAvoid.flt
#print axioms LibAccAvoid.flt_mem
#print axioms LibAccAvoid.flt_all
#print axioms LibAccAvoid.flt_dist
#print axioms LibAccAvoid.flt_len
#print axioms LibAccAvoid.atmost1
#print axioms LibAccAvoid.avoid
#print axioms LibAccAvoid.Gen
#print axioms LibAccAvoid.csL
#print axioms LibAccAvoid.csL_len
#print axioms LibAccAvoid.csL_mem
#print axioms LibAccAvoid.csL_dist
#print axioms LibAccAvoid.avoid_all

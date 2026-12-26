/-
  lib/acc/AccElim.lean — T46 shared library, P vs NP cell 5' (round 593, Yu ladder Y5a). Exchange-type linear algebra
  over a constructive field, needed by Lemma 6 and Theorem 7 of Yu: membership in a span is decidable (memD); the head
  of an independent list is outside the span of the rest (not_in_of_indep); a vector outside the span of an
  independent list extends it (indep_cons); elimination of one vector (elim): an independent list inside
  span(l :: L) either lies in span(L) or has an independent list of one fewer vectors inside span(L) and its own span;
  hence the Steinitz bound (steinitz: independent W inside span L has |W| <= |L|) and a vector of a longer
  independent list outside a span (outside).
    toDF, memD, not_in_of_indep, indep_cons, subL, dotS, lcF_subL, subL_len, subL_indep, subL_span, elim, steinitz,
    outside
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBtoA
namespace LibAccElim
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld)
open LibAccVecSp (lcF InSp inSp_lcF inSp_trans lcF_inSp)
open LibAccEch (DF mem_dec)
open LibAccEch2 (Indep ech ech_ok ech_span1 ech_span2)
open LibAccBtoA (indep_tail)

variable {R : Type} {K : CRing R}

def toDF (F : Fld K) : DF K := ⟨F.dz, F.hz, F.hnz, F.inv, F.hinv⟩

/-- **Membership in a span is decidable.** -/
theorem memD (F : Fld K) (N : Nat) (L : List (Nat → R)) (w : Nat → R) : InSp K N L w ∨ ¬ InSp K N L w := by
  cases mem_dec K (toDF F) N (ech K (toDF F) N L) (ech_ok K (toDF F) N L) w with
  | inl h => exact Or.inl (ech_span1 K (toDF F) N L w h)
  | inr h =>
    obtain ⟨_, _, _, h⟩ := h
    exact Or.inr (fun h' => h (ech_span2 K (toDF F) N L w h'))

theorem one_ne (F : Fld K) (h1 : F.dz K.one = false) : K.one ≠ K.zero := F.hnz _ h1

theorem not_in_of_indep (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (w : Nat → R) (Ws : List (Nat → R))
    (hi : Indep K N (w :: Ws)) : ¬ InSp K N Ws w := by
  intro h
  obtain ⟨c, hc⟩ := inSp_lcF K N Ws w h
  have q := hi (fun i => Nat.casesOn (motive := fun _ => R) i (K.neg K.one) (fun i => c i)) (fun j hj => by
    show K.add (K.mul (K.neg K.one) (w j)) (lcF K Ws (fun i => c i) j) = K.zero
    have e : lcF K Ws (fun i => c i) j = w j := (hc j hj).symm
    rw [e]; lib_ring) 0 (Nat.zero_lt_succ _)
  have q' : K.neg K.one = K.zero := q
  apply one_ne F h1
  have e : K.one = K.neg (K.neg K.one) := by lib_ring
  rw [q'] at e; rw [e]; lib_ring

/-- **Extending an independent list.** -/
theorem indep_cons (F : Fld K) (N : Nat) (v : Nat → R) (L : List (Nat → R)) (hi : Indep K N L) (hv : ¬ InSp K N L v) :
    Indep K N (v :: L) := by
  intro c hc
  have c0 : c 0 = K.zero := by
    cases e : F.dz (c 0)
    · exfalso; apply hv
      refine InSp.congr _ _ (InSp.smul (K.neg (F.inv (c 0))) _ (lcF_inSp K N L (fun i => c (i + 1)))) (fun j hj => ?_)
      have q : K.add (K.mul (c 0) (v j)) (lcF K L (fun i => c (i + 1)) j) = K.zero := hc j hj
      have e2 : lcF K L (fun i => c (i + 1)) j
          = K.add (K.add (K.mul (c 0) (v j)) (lcF K L (fun i => c (i + 1)) j)) (K.neg (K.mul (c 0) (v j))) := by lib_ring
      rw [q] at e2
      show K.mul (K.neg (F.inv (c 0))) (lcF K L (fun i => c (i + 1)) j) = v j
      rw [e2]
      have e3 : K.mul (K.neg (F.inv (c 0))) (K.add K.zero (K.neg (K.mul (c 0) (v j))))
          = K.mul (K.mul (F.inv (c 0)) (c 0)) (v j) := by lib_ring
      rw [e3, F.hinv _ e]; lib_ring
    · exact F.hz _ e
  have rest : ∀ j, j < N → lcF K L (fun i => c (i + 1)) j = K.zero := fun j hj => by
    have q : K.add (K.mul (c 0) (v j)) (lcF K L (fun i => c (i + 1)) j) = K.zero := hc j hj
    have e : lcF K L (fun i => c (i + 1)) j = K.add (K.mul (c 0) (v j)) (lcF K L (fun i => c (i + 1)) j) := by
      rw [c0]; lib_ring
    exact e.trans q
  intro i hi'
  match i, hi' with
  | 0, _ => exact c0
  | i + 1, hi' => exact hi (fun i => c (i + 1)) rest i (Nat.lt_of_succ_lt_succ hi')

/-- Subtract multiples of w: u_j - bt_j w. -/
def subL (K : CRing R) (w : Nat → R) : (Nat → R) → List (Nat → R) → List (Nat → R)
  | _, [] => []
  | bt, u :: Us => (fun t => K.add (u t) (K.neg (K.mul (bt 0) (w t)))) :: subL K w (fun i => bt (i + 1)) Us

/-- sum_{i < n} d_i bt_i. -/
def dotS (K : CRing R) : (Nat → R) → (Nat → R) → Nat → R
  | _, _, 0 => K.zero
  | d, bt, n + 1 => K.add (K.mul (d 0) (bt 0)) (dotS K (fun i => d (i + 1)) (fun i => bt (i + 1)) n)

theorem lcF_subL (w : Nat → R) : ∀ (Us : List (Nat → R)) (bt d : Nat → R) j,
    lcF K (subL K w bt Us) d j = K.add (lcF K Us d j) (K.neg (K.mul (dotS K d bt Us.length) (w j)))
  | [], _, _, j => by show K.zero = K.add K.zero (K.neg (K.mul K.zero (w j))); lib_ring
  | u :: Us, bt, d, j => by
    show K.add (K.mul (d 0) (K.add (u j) (K.neg (K.mul (bt 0) (w j))))) (lcF K (subL K w (fun i => bt (i + 1)) Us) (fun i => d (i + 1)) j)
      = K.add (K.add (K.mul (d 0) (u j)) (lcF K Us (fun i => d (i + 1)) j))
          (K.neg (K.mul (K.add (K.mul (d 0) (bt 0)) (dotS K (fun i => d (i + 1)) (fun i => bt (i + 1)) Us.length)) (w j)))
    rw [lcF_subL w Us]; lib_ring

theorem subL_len (w : Nat → R) : ∀ (Us : List (Nat → R)) (bt : Nat → R), (subL K w bt Us).length = Us.length
  | [], _ => rfl
  | _ :: Us, bt => congrArg (· + 1) (subL_len w Us (fun i => bt (i + 1)))

theorem subL_indep (N : Nat) (w : Nat → R) (Ws : List (Nat → R)) (bt : Nat → R) (h : Indep K N (w :: Ws)) :
    Indep K N (subL K w bt Ws) := by
  intro d hd i hi
  rw [subL_len] at hi
  exact h (fun i => Nat.casesOn (motive := fun _ => R) i (K.neg (dotS K d bt Ws.length)) (fun i => d i)) (fun j hj => by
    have q := hd j hj
    rw [lcF_subL] at q
    show K.add (K.mul (K.neg (dotS K d bt Ws.length)) (w j)) (lcF K Ws (fun i => d i) j) = K.zero
    have e2 : lcF K Ws (fun i => d i) j = lcF K Ws d j := rfl
    rw [e2, ← q]; lib_ring) (i + 1) (Nat.succ_lt_succ hi)

theorem subL_span (N : Nat) (w : Nat → R) : ∀ (Ws : List (Nat → R)) (bt : Nat → R) v, v ∈ subL K w bt Ws → InSp K N (w :: Ws) v
  | [], _, _, h => nomatch h
  | u :: Us, bt, v, h => by
    cases h with
    | head =>
      refine InSp.congr _ _ (InSp.add _ _ (InSp.gen u (List.Mem.tail w (List.Mem.head Us)))
        (InSp.smul (K.neg (bt 0)) w (InSp.gen w (List.Mem.head _)))) (fun j _ => ?_)
      show K.add (u j) (K.mul (K.neg (bt 0)) (w j)) = K.add (u j) (K.neg (K.mul (bt 0) (w j))); lib_ring
    | tail _ hm =>
      exact inSp_trans K N (w :: u :: Us) (w :: Us) (fun m hm2 => by
        cases hm2 with
        | head => exact InSp.gen w (List.Mem.head _)
        | tail _ h3 => exact InSp.gen m (List.Mem.tail w (List.Mem.tail u h3))) v (subL_span N w Us _ v hm)

/-- **Elimination of one vector.** -/
theorem elim (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (l : Nat → R) (L : List (Nat → R)) :
    ∀ W : List (Nat → R), Indep K N W → (∀ w, w ∈ W → InSp K N (l :: L) w) →
      (∀ w, w ∈ W → InSp K N L w) ∨ ∃ W' : List (Nat → R), W'.length + 1 = W.length ∧ Indep K N W' ∧
        (∀ w, w ∈ W' → InSp K N L w) ∧ (∀ w, w ∈ W' → InSp K N W w)
  | [], _, _ => Or.inl (fun _ h => nomatch h)
  | w :: Ws, hi, hW => by
    cases memD F N L w with
    | inl hw =>
      cases elim F h1 N l L Ws (indep_tail N w Ws hi) (fun v hv => hW v (List.Mem.tail w hv)) with
      | inl hall =>
        left; intro v hv
        cases hv with
        | head => exact hw
        | tail _ h => exact hall v h
      | inr hex =>
        obtain ⟨W'', hl, hi'', hsp, hsw⟩ := hex
        right
        refine ⟨w :: W'', congrArg (· + 1) hl, indep_cons F N w W'' hi'' (fun h => ?_), ?_, ?_⟩
        · exact not_in_of_indep F h1 N w Ws hi (inSp_trans K N Ws W'' hsw w h)
        · intro v hv
          cases hv with
          | head => exact hw
          | tail _ h => exact hsp v h
        · intro v hv
          cases hv with
          | head => exact InSp.gen w (List.Mem.head Ws)
          | tail _ h => exact inSp_trans K N (w :: Ws) Ws (fun m hm => InSp.gen m (List.Mem.tail w hm)) v (hsw v h)
    | inr hw =>
      right
      have hl : InSp K N (w :: L) l := by
        obtain ⟨c, hc⟩ := inSp_lcF K N (l :: L) w (hW w (List.Mem.head Ws))
        cases e : F.dz (c 0)
        · refine InSp.congr _ _ (InSp.add _ _ (InSp.smul (F.inv (c 0)) w (InSp.gen w (List.Mem.head L)))
            (InSp.smul (K.neg (F.inv (c 0))) _ (inSp_trans K N (w :: L) L (fun m hm => InSp.gen m (List.Mem.tail w hm)) _
              (lcF_inSp K N L (fun i => c (i + 1)))))) (fun j hj => ?_)
          have q : w j = K.add (K.mul (c 0) (l j)) (lcF K L (fun i => c (i + 1)) j) := hc j hj
          show K.add (K.mul (F.inv (c 0)) (w j)) (K.mul (K.neg (F.inv (c 0))) (lcF K L (fun i => c (i + 1)) j)) = l j
          rw [q]
          have e3 : K.add (K.mul (F.inv (c 0)) (K.add (K.mul (c 0) (l j)) (lcF K L (fun i => c (i + 1)) j)))
              (K.mul (K.neg (F.inv (c 0))) (lcF K L (fun i => c (i + 1)) j)) = K.mul (K.mul (F.inv (c 0)) (c 0)) (l j) := by lib_ring
          rw [e3, F.hinv _ e]; lib_ring
        · exfalso; apply hw
          refine InSp.congr _ _ (lcF_inSp K N L (fun i => c (i + 1))) (fun j hj => ?_)
          have q : w j = K.add (K.mul (c 0) (l j)) (lcF K L (fun i => c (i + 1)) j) := hc j hj
          rw [q, F.hz _ e]; lib_ring
      have hrep : ∀ (Us : List (Nat → R)), (∀ u, u ∈ Us → InSp K N (w :: L) u) →
          ∃ bt : Nat → R, ∀ v, v ∈ subL K w bt Us → InSp K N L v := by
        intro Us
        induction Us with
        | nil => intro _; exact ⟨fun _ => K.zero, fun _ h => nomatch h⟩
        | cons u Us ih =>
          intro hU
          obtain ⟨bt, hbt⟩ := ih (fun v hv => hU v (List.Mem.tail u hv))
          obtain ⟨c, hc⟩ := inSp_lcF K N (w :: L) u (hU u (List.Mem.head Us))
          refine ⟨fun i => Nat.casesOn (motive := fun _ => R) i (c 0) (fun i => bt i), fun v hv => ?_⟩
          cases hv with
          | head =>
            refine InSp.congr _ _ (lcF_inSp K N L (fun i => c (i + 1))) (fun j hj => ?_)
            show lcF K L (fun i => c (i + 1)) j = K.add (u j) (K.neg (K.mul (c 0) (w j)))
            have q : u j = K.add (K.mul (c 0) (w j)) (lcF K L (fun i => c (i + 1)) j) := hc j hj
            rw [q]; lib_ring
          | tail _ h => exact hbt v h
      obtain ⟨bt, hbt⟩ := hrep Ws (fun u hu => inSp_trans K N (w :: L) (l :: L) (fun m hm => by
          cases hm with
          | head => exact hl
          | tail _ h => exact InSp.gen m (List.Mem.tail w h)) u (hW u (List.Mem.tail w hu)))
      exact ⟨subL K w bt Ws, by rw [subL_len]; rfl, subL_indep N w Ws bt hi, hbt, subL_span N w Ws bt⟩

/-- **Steinitz bound.** -/
theorem steinitz (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) :
    ∀ (L W : List (Nat → R)), Indep K N W → (∀ w, w ∈ W → InSp K N L w) → W.length ≤ L.length
  | [], [], _, _ => Nat.le_refl 0
  | [], w :: Ws, hi, hW => absurd (inSp_trans K N Ws [] (fun _ h => nomatch h) w (hW w (List.Mem.head Ws)))
      (not_in_of_indep F h1 N w Ws hi)
  | l :: L, W, hi, hW => by
    cases elim F h1 N l L W hi hW with
    | inl h => exact Nat.le_trans (steinitz F h1 N L W hi h) (Nat.le_succ _)
    | inr hex =>
      obtain ⟨W', hl, hi', hsp, _⟩ := hex
      rw [← hl]; exact Nat.succ_le_succ (steinitz F h1 N L W' hi' hsp)

/-- **A vector of a longer independent list lies outside a span.** -/
theorem outside (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (U V : List (Nat → R)) (hU : Indep K N U)
    (hlt : V.length < U.length) : ∃ u, u ∈ U ∧ ¬ InSp K N V u := by
  have key : ∀ Us : List (Nat → R), (∀ u, u ∈ Us → InSp K N V u) ∨ ∃ u, u ∈ Us ∧ ¬ InSp K N V u := by
    intro Us
    induction Us with
    | nil => exact Or.inl (fun _ h => nomatch h)
    | cons u Us ih =>
      cases memD F N V u with
      | inl hu =>
        cases ih with
        | inl h => exact Or.inl (fun v hv => by
            cases hv with
            | head => exact hu
            | tail _ h2 => exact h v h2)
        | inr h => obtain ⟨v, hv, hn⟩ := h; exact Or.inr ⟨v, List.Mem.tail u hv, hn⟩
      | inr hu => exact Or.inr ⟨u, List.Mem.head Us, hu⟩
  cases key U with
  | inl h => exact absurd (Nat.lt_of_lt_of_le hlt (steinitz F h1 N V U hU h)) (Nat.lt_irrefl _)
  | inr h => exact h

end LibAccElim

#print axioms LibAccElim.toDF
#print axioms LibAccElim.memD
#print axioms LibAccElim.one_ne
#print axioms LibAccElim.not_in_of_indep
#print axioms LibAccElim.indep_cons
#print axioms LibAccElim.subL
#print axioms LibAccElim.dotS
#print axioms LibAccElim.lcF_subL
#print axioms LibAccElim.subL_len
#print axioms LibAccElim.subL_indep
#print axioms LibAccElim.subL_span
#print axioms LibAccElim.elim
#print axioms LibAccElim.steinitz
#print axioms LibAccElim.outside

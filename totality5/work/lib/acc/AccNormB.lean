/-
  lib/acc/AccNormB.lean — T46 shared library, P vs NP cell 5' (round 589, Yu ladder Y4g). Normalizing a basis at a
  coordinate x, as at the start of each step of Yu's Theorem 7: from an independent list u :: Us and a coordinate x with
  u x != 0, put w0 = u / u(x) and w_i = u_i - u_i(x) w0 (clr). Then w0 x = 1, every w_i vanishes at x, the new list has
  the same span (nb_span1, nb_span2) and is independent (nb_indep). Also: the first vector of an independent list is
  nonzero somewhere (indep_head), found by fnz.
    clr, clr_len, lcF_clr, clr_at, nb_span1, nb_span2, nb_indep, indep_head, NB, norm_basis
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMS
namespace LibAccNormB
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld)
open LibAccVecSp (lcF InSp inSp_lcF inSp_trans lcF_inSp lcF_zero)
open LibAccEch2 (Indep fnz fnz_none fnz_some)

variable {R : Type} {K : CRing R}

/-- Clear coordinate x in every vector using w0. -/
def clr (K : CRing R) (x : Nat) (w0 : Nat → R) : List (Nat → R) → List (Nat → R)
  | [] => []
  | v :: Us => (fun j => K.add (v j) (K.neg (K.mul (v x) (w0 j)))) :: clr K x w0 Us

theorem clr_len (x : Nat) (w0 : Nat → R) : ∀ Us : List (Nat → R), (clr K x w0 Us).length = Us.length
  | [] => rfl
  | _ :: Us => congrArg (· + 1) (clr_len x w0 Us)

theorem lcF_clr (x : Nat) (w0 : Nat → R) : ∀ (Us : List (Nat → R)) (c : Nat → R) j,
    lcF K (clr K x w0 Us) c j = K.add (lcF K Us c j) (K.neg (K.mul (lcF K Us c x) (w0 j)))
  | [], _, _ => by show K.zero = K.add K.zero (K.neg (K.mul K.zero (w0 _))); lib_ring
  | v :: Us, c, j => by
    show K.add (K.mul (c 0) (K.add (v j) (K.neg (K.mul (v x) (w0 j))))) (lcF K (clr K x w0 Us) (fun i => c (i + 1)) j)
      = K.add (K.add (K.mul (c 0) (v j)) (lcF K Us (fun i => c (i + 1)) j))
          (K.neg (K.mul (K.add (K.mul (c 0) (v x)) (lcF K Us (fun i => c (i + 1)) x)) (w0 j)))
    rw [lcF_clr x w0 Us _ j]; lib_ring

theorem clr_at (x : Nat) (w0 : Nat → R) (hw : w0 x = K.one) : ∀ (Us : List (Nat → R)) v, v ∈ clr K x w0 Us → v x = K.zero
  | [], _, h => nomatch h
  | u :: Us, v, h => by
    cases h with
    | head => show K.add (u x) (K.neg (K.mul (u x) (w0 x))) = K.zero; rw [hw]; lib_ring
    | tail _ hm => exact clr_at x w0 hw Us v hm

theorem nb_span1 (N x : Nat) (u : Nat → R) (a : R) (Us : List (Nat → R)) :
    ∀ v, v ∈ (fun j => K.mul a (u j)) :: clr K x (fun j => K.mul a (u j)) Us → InSp K N (u :: Us) v := by
  have hw0 : InSp K N (u :: Us) (fun j => K.mul a (u j)) := InSp.smul a u (InSp.gen u (List.Mem.head Us))
  have key : ∀ (Vs : List (Nat → R)), (∀ v, v ∈ Vs → v ∈ Us) → ∀ v, v ∈ clr K x (fun j => K.mul a (u j)) Vs → InSp K N (u :: Us) v := by
    intro Vs
    induction Vs with
    | nil => intro _ v h; exact nomatch h
    | cons w Ws ih =>
      intro hs v h
      cases h with
      | head =>
        refine InSp.congr _ _ (InSp.add _ _ (InSp.gen w (List.Mem.tail u (hs w (List.Mem.head Ws)))) (InSp.smul (K.neg (w x)) _ hw0)) (fun j _ => ?_)
        show K.add (w j) (K.mul (K.neg (w x)) (K.mul a (u j))) = K.add (w j) (K.neg (K.mul (w x) (K.mul a (u j)))); lib_ring
      | tail _ hm => exact ih (fun v hv => hs v (List.Mem.tail w hv)) v hm
  intro v h
  cases h with
  | head => exact hw0
  | tail _ hm => exact key Us (fun v hv => hv) v hm

theorem nb_span2 (N x : Nat) (u : Nat → R) (a : R) (ha : K.mul (u x) a = K.one) (Us : List (Nat → R)) :
    ∀ v, v ∈ u :: Us → InSp K N ((fun j => K.mul a (u j)) :: clr K x (fun j => K.mul a (u j)) Us) v := by
  let w0 : Nat → R := fun j => K.mul a (u j)
  have hw0 : InSp K N (w0 :: clr K x w0 Us) w0 := InSp.gen w0 (List.Mem.head _)
  have key : ∀ (Vs : List (Nat → R)), (∀ v, v ∈ clr K x w0 Vs → v ∈ clr K x w0 Us) → ∀ v, v ∈ Vs → InSp K N (w0 :: clr K x w0 Us) v := by
    intro Vs
    induction Vs with
    | nil => intro _ v h; exact nomatch h
    | cons w Ws ih =>
      intro hs v h
      cases h with
      | head =>
        have g : InSp K N (w0 :: clr K x w0 Us) (fun j => K.add (w j) (K.neg (K.mul (w x) (w0 j)))) :=
          InSp.gen _ (List.Mem.tail w0 (hs _ (List.Mem.head _)))
        refine InSp.congr _ _ (InSp.add _ _ g (InSp.smul (w x) _ hw0)) (fun j _ => ?_)
        show K.add (K.add (w j) (K.neg (K.mul (w x) (w0 j)))) (K.mul (w x) (w0 j)) = w j; lib_ring
      | tail _ hm => exact ih (fun v hv => hs v (List.Mem.tail _ hv)) v hm
  intro v h
  cases h with
  | head =>
    refine InSp.congr _ _ (InSp.smul (u x) _ hw0) (fun j _ => ?_)
    show K.mul (u x) (K.mul a (u j)) = u j
    have e : K.mul (u x) (K.mul a (u j)) = K.mul (K.mul (u x) a) (u j) := by lib_ring
    rw [e, ha]; lib_ring
  | tail _ hm => exact key Us (fun v hv => hv) v hm

/-- **The normalized list is independent.** -/
theorem nb_indep (N x : Nat) (u : Nat → R) (a : R) (ha : K.mul a (u x) = K.one)
    (Us : List (Nat → R)) (hi : Indep K N (u :: Us)) :
    Indep K N ((fun j => K.mul a (u j)) :: clr K x (fun j => K.mul a (u j)) Us) := by
  intro c hc
  let w0 : Nat → R := fun j => K.mul a (u j)
  let d : Nat → R := fun i => Nat.casesOn (motive := fun _ => R) i
    (K.mul (K.add (c 0) (K.neg (lcF K Us (fun i => c (i + 1)) x))) a) (fun i => c (i + 1))
  have hd : ∀ j, j < N → lcF K (u :: Us) d j = K.zero := fun j hj => by
    have q := hc j hj
    have q' : lcF K (w0 :: clr K x w0 Us) c j = K.add (K.mul (c 0) (w0 j)) (lcF K (clr K x w0 Us) (fun i => c (i + 1)) j) := rfl
    rw [q', lcF_clr] at q
    show K.add (K.mul (K.mul (K.add (c 0) (K.neg (lcF K Us (fun i => c (i + 1)) x))) a) (u j)) (lcF K Us (fun i => c (i + 1)) j) = K.zero
    rw [← q]; show _ = K.add (K.mul (c 0) (K.mul a (u j))) (K.add (lcF K Us (fun i => c (i + 1)) j)
      (K.neg (K.mul (lcF K Us (fun i => c (i + 1)) x) (K.mul a (u j))))); lib_ring
  have hz := hi d hd
  have tail0 : ∀ i, i < Us.length → c (i + 1) = K.zero := fun i hi' => hz (i + 1) (Nat.succ_lt_succ hi')
  have hs : lcF K Us (fun i => c (i + 1)) x = K.zero := by
    have e : ∀ (Vs : List (Nat → R)) (b : Nat → R), (∀ i, i < Vs.length → b i = K.zero) → lcF K Vs b x = K.zero := by
      intro Vs
      induction Vs with
      | nil => intro _ _; rfl
      | cons v Vs ih =>
        intro b hb
        show K.add (K.mul (b 0) (v x)) (lcF K Vs (fun i => b (i + 1)) x) = K.zero
        rw [hb 0 (Nat.zero_lt_succ _), ih (fun i => b (i + 1)) (fun i hi' => hb (i + 1) (Nat.succ_lt_succ hi'))]; lib_ring
    exact e Us _ tail0
  have h0 : K.mul (K.add (c 0) (K.neg K.zero)) a = K.zero := by
    have q : K.mul (K.add (c 0) (K.neg (lcF K Us (fun i => c (i + 1)) x))) a = K.zero := hz 0 (Nat.zero_lt_succ _)
    rw [hs] at q; exact q
  intro i hi'
  match i, hi' with
  | 0, _ =>
    have e : c 0 = K.mul (K.mul (K.add (c 0) (K.neg K.zero)) a) (u x) := by
      have r : K.mul (K.mul (K.add (c 0) (K.neg K.zero)) a) (u x) = K.mul (c 0) (K.mul a (u x)) := by lib_ring
      rw [r, ha]; lib_ring
    rw [e, h0]; lib_ring
  | i + 1, hi' =>
    have q : i + 1 < (clr K x (fun j => K.mul a (u j)) Us).length + 1 := hi'
    rw [clr_len] at q
    exact tail0 i (Nat.lt_of_succ_lt_succ q)

/-- **The first vector of an independent list is nonzero somewhere** (when 1 != 0). -/
theorem indep_head (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (u : Nat → R) (Us : List (Nat → R))
    (hi : Indep K N (u :: Us)) : ∃ x, x < N ∧ F.dz (u x) = false := by
  cases hq : fnz F.dz u N with
  | some x => exact ⟨x, fnz_some F.dz u N x hq⟩
  | none =>
    have hz := fnz_none F.dz u N hq
    have := hi (fun i => cond (Nat.beq i 0) K.one K.zero) (fun j hj => by
      show K.add (K.mul K.one (u j)) (lcF K Us (fun i => cond (Nat.beq (i + 1) 0) K.one K.zero) j) = K.zero
      have e : lcF K Us (fun i => cond (Nat.beq (i + 1) 0) K.one K.zero) j = K.zero := lcF_zero K Us j
      rw [F.hz _ (hz j hj), e]; lib_ring) 0 (Nat.zero_lt_succ _)
    have e : F.dz K.one = true := by
      have q : (K.one : R) = K.zero := this
      rw [q]; exact LibAccMS.dz_of_zero F K.zero rfl
    rw [h1] at e; exact Bool.noConfusion e

/-- A list normalized at x: head is 1 at x, the rest vanish at x. -/
def NB (K : CRing R) (x : Nat) : List (Nat → R) → Prop
  | [] => False
  | u :: Us => u x = K.one ∧ ∀ v, v ∈ Us → v x = K.zero

/-- **Normalization.** -/
theorem norm_basis (F : Fld K) (h1 : F.dz K.one = false) (N : Nat) (U : List (Nat → R)) (hl : 1 ≤ U.length)
    (hi : Indep K N U) : ∃ x U', x < N ∧ U'.length = U.length ∧ NB K x U' ∧ Indep K N U' ∧
      (∀ v, v ∈ U' → InSp K N U v) ∧ (∀ v, v ∈ U → InSp K N U' v) := by
  match U, hl, hi with
  | [], hl, _ => exact absurd hl (Nat.not_succ_le_zero 0)
  | u :: Us, _, hi =>
    obtain ⟨x, hx, hux⟩ := indep_head F h1 N u Us hi
    let a := F.inv (u x)
    have ha : K.mul a (u x) = K.one := F.hinv _ hux
    have ha' : K.mul (u x) a = K.one := by rw [← ha]; lib_ring
    refine ⟨x, (fun j => K.mul a (u j)) :: clr K x (fun j => K.mul a (u j)) Us, hx, congrArg (· + 1) (clr_len x _ Us),
      ⟨ha, clr_at x _ ha Us⟩, nb_indep N x u a ha Us hi, nb_span1 N x u a Us, nb_span2 N x u a ha' Us⟩

end LibAccNormB

#print axioms LibAccNormB.clr
#print axioms LibAccNormB.clr_len
#print axioms LibAccNormB.lcF_clr
#print axioms LibAccNormB.clr_at
#print axioms LibAccNormB.nb_span1
#print axioms LibAccNormB.nb_span2
#print axioms LibAccNormB.nb_indep
#print axioms LibAccNormB.indep_head
#print axioms LibAccNormB.NB
#print axioms LibAccNormB.norm_basis

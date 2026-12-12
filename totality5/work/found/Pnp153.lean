/-
  T330 piece 153. found/Pnp153 -- every bad restriction has a hybrid restriction and a code
  (proof complexity ladder, step 3: bounded-depth Frege).

  For an injective restriction rho with l pairs (a sequence of allSeq (N + 1) (N + 1)), the
  universe below rho is PgU (free pigeons) and HlU (free holes). The terms of the restricted
  DNF lie in the universe (rmap_rng), so every branch of its canonical tree is a matching
  (br_mtU). hyb_code: if a branch has length at least s, there are k with s <= k + k, a
  sequence g of allSeq with l + k pairs (rho with the new pairs written in), and a code
  (at most s masks of length at most w with entries below 3, s answer indices below
  w + w + |FVof N g|) such that the decoder run on the pairs of g returns the pairs of rho.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp152

namespace Found.Pnp153

open Found.Pnp65 (anyI anyI_true anyI_false)
open Found.Pnp115 (Pw mem_cons_cases beq_eq beq_self anyL anyL_true)
open Found.Pnp116 (mem_app mem_app_l mem_app_r anyL_ex)
open Found.Pnp123 (Dist)
open Found.Pnp124 (allSeq rng mem_rng mem_rng_of rng_dist extF extF_at allSeq_rng)
open Found.Pnp125 (blt_of_lt lt_of_blt)
open Found.Pnp131 (anyI_none)
open Found.Pnp133 (Cons Compat Mt compat_mono)
open Found.Pnp136 (brs)
open Found.Pnp137 (br_mt)
open Found.Pnp139 (bsel)
open Found.Pnp141 (filt mem_filt filt_mem dist_filt not_not_used ct ct_wf consB)
open Found.Pnp142 (and_l)
open Found.Pnp143 (tp mem_tp tp_mem tp_mt)
open Found.Pnp144 (mB freeH inR injB_inj inR_ext exists_agree)
open Found.Pnp145 (extF_ne)
open Found.Pnp146 (diffP rmap mem_diffP matchedB dec)
open Found.Pnp149 (InU vx pair_eq free_of_cons consB_true SP HC)
open Found.Pnp150 (exists_code res_unfold do_unfold)
open Found.Pnp152 (upd upd_in tp_hyb_l tp_hyb_r tp_hyb_S FVof fv_cover)

def PgU (N : Nat) (rho : Nat -> Nat) : List Nat := filt (fun i => !(mB N rho i)) (rng (N + 1))
def HlU (N : Nat) (rho : Nat -> Nat) : List Nat := filt (freeH N rho) (rng N)

/-! Matched and free vertices of a restriction sequence. -/

theorem unm_pig (N : Nat) (rho : Nat -> Nat) (i : Nat) (h : matchedB (true, i) (tp N rho (N + 1)) = false)
    (hi : i < N + 1) : mB N rho i = false := by
  cases e : mB N rho i with
  | false => rfl
  | true =>
    have t : anyL (fun x : Nat × Nat => Nat.beq x.1 i) (tp N rho (N + 1)) = true :=
      anyL_true _ (i, rho i) (beq_self i) _ (tp_mem N rho i (lt_of_blt _ _ e) (N + 1) hi)
    have h' : anyL (fun x : Nat × Nat => Nat.beq x.1 i) (tp N rho (N + 1)) = false := h
    rw [t] at h'
    exact Bool.noConfusion h'

theorem unm_hole (N : Nat) (rho : Nat -> Nat) (j : Nat) (h : matchedB (false, j) (tp N rho (N + 1)) = false) :
    freeH N rho j = true := by
  have hz : anyI (fun x => mB N rho x && Nat.beq (rho x) j) (N + 1) = false :=
    anyI_none _ (N + 1) (fun x hx => by
      show (Nat.blt (rho x) N && Nat.beq (rho x) j) = false
      cases e1 : Nat.blt (rho x) N with
      | false => rfl
      | true =>
        cases e2 : Nat.beq (rho x) j with
        | false => rfl
        | true =>
          have t : anyL (fun x : Nat × Nat => Nat.beq x.2 j) (tp N rho (N + 1)) = true :=
            anyL_true _ (x, rho x) e2 _ (tp_mem N rho x (lt_of_blt _ _ e1) (N + 1) hx)
          have h' : anyL (fun x : Nat × Nat => Nat.beq x.2 j) (tp N rho (N + 1)) = false := h
          rw [t] at h'
          exact Bool.noConfusion h')
  show (!(anyI (fun x => mB N rho x && Nat.beq (rho x) j) (N + 1))) = true
  rw [hz]
  try rfl

theorem pig_unm (N : Nat) (rho : Nat -> Nat) (i : Nat) (h : mB N rho i = false) :
    matchedB (true, i) (tp N rho (N + 1)) = false := by
  show anyL (fun x : Nat × Nat => Nat.beq x.1 i) (tp N rho (N + 1)) = false
  cases e : anyL (fun x : Nat × Nat => Nat.beq x.1 i) (tp N rho (N + 1)) with
  | false => rfl
  | true =>
    have ⟨x, hx⟩ := anyL_ex _ _ e
    have xi : x.1 = i := beq_eq _ _ hx.2
    have m := mem_tp N rho x (N + 1) hx.1
    have t : Nat.blt (rho x.1) N = true := blt_of_lt _ _ m.2.1
    rw [xi] at t
    have h' : Nat.blt (rho i) N = false := h
    rw [t] at h'
    exact Bool.noConfusion h'

theorem hole_unm (N : Nat) (rho : Nat -> Nat) (j : Nat) (h : freeH N rho j = true) :
    matchedB (false, j) (tp N rho (N + 1)) = false := by
  show anyL (fun x : Nat × Nat => Nat.beq x.2 j) (tp N rho (N + 1)) = false
  cases e : anyL (fun x : Nat × Nat => Nat.beq x.2 j) (tp N rho (N + 1)) with
  | false => rfl
  | true =>
    have ⟨x, hx⟩ := anyL_ex _ _ e
    have xj : x.2 = j := beq_eq _ _ hx.2
    have m := mem_tp N rho x (N + 1) hx.1
    have t : anyI (fun y => mB N rho y && Nat.beq (rho y) j) (N + 1) = true :=
      anyI_true _ x.1 (by
        show (Nat.blt (rho x.1) N && Nat.beq (rho x.1) j) = true
        rw [blt_of_lt _ _ m.2.1, <- m.2.2, xj, beq_self]
        try rfl) (N + 1) m.1
    have h' : (!(anyI (fun y => mB N rho y && Nat.beq (rho y) j) (N + 1))) = true := h
    rw [t] at h'
    exact Bool.noConfusion h'

/-- The universe vertices are free in rho. -/
theorem hU (N : Nat) (rho : Nat -> Nat) (v : Bool × Nat) (hv : InU (PgU N rho) (HlU N rho) v) :
    matchedB v (tp N rho (N + 1)) = false := by
  cases v with
  | mk b i =>
    cases b with
    | true => exact pig_unm N rho i (not_not_used _ (mem_filt _ i _ (hv.1 rfl)).2)
    | false => exact hole_unm N rho i (mem_filt _ i _ (hv.2 rfl)).2

theorem inU_range (N : Nat) (rho : Nat -> Nat) (v : Bool × Nat) (hv : InU (PgU N rho) (HlU N rho) v) :
    (v.1 = true -> v.2 < N + 1) /\ (v.1 = false -> v.2 < N) :=
  And.intro (fun e => mem_rng _ _ (mem_filt _ _ _ (hv.1 e)).1) (fun e => mem_rng _ _ (mem_filt _ _ _ (hv.2 e)).1)

/-! The restricted DNF lies in the universe. -/

theorem mem_rmap (r tau : List (Nat × Nat)) : forall F : List (List (Nat × Nat)), tau ∈ rmap r F ->
    Exists fun t => t ∈ F /\ consB r t = true /\ tau = diffP t r
  | [], h => nomatch h
  | t :: F, h => by
    have h' : tau ∈ bsel (consB r t) (diffP t r :: rmap r F) (rmap r F) := h
    cases e : consB r t with
    | true =>
      rw [e] at h'
      cases mem_cons_cases h' with
      | inl q => exact Exists.intro t (And.intro (List.Mem.head F) (And.intro e q))
      | inr h2 =>
        have ⟨u, hu⟩ := mem_rmap r tau F h2
        exact Exists.intro u (And.intro (List.Mem.tail t hu.1) hu.2)
    | false =>
      rw [e] at h'
      have ⟨u, hu⟩ := mem_rmap r tau F h'
      exact Exists.intro u (And.intro (List.Mem.tail t hu.1) hu.2)

theorem rmap_rng (N : Nat) (rho : Nat -> Nat) (F : List (List (Nat × Nat)))
    (hFr : forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N) :
    forall tau, tau ∈ rmap (tp N rho (N + 1)) F -> forall a, a ∈ tau -> a.1 ∈ PgU N rho /\ a.2 ∈ HlU N rho := by
  intro tau ht a ha
  have ⟨t, htF, hc, he⟩ := mem_rmap (tp N rho (N + 1)) tau F ht
  rw [he] at ha
  have m := mem_diffP (tp N rho (N + 1)) a t ha
  have rg := hFr t htF a m.1
  have hcons : forall b, b ∈ tp N rho (N + 1) -> Cons a b := fun b hb => consB_true _ t hc a m.1 b hb
  have f1 := free_of_cons a (tp N rho (N + 1)) hcons m.2 (true, a.1) (List.Mem.head _)
  have f2 := free_of_cons a (tp N rho (N + 1)) hcons m.2 (false, a.2) (List.Mem.tail _ (List.Mem.head _))
  have nb : (!(mB N rho a.1)) = true := by
    rw [unm_pig N rho a.1 f1 rg.1]
    try rfl
  exact And.intro (filt_mem _ a.1 nb (rng (N + 1)) (mem_rng_of _ _ rg.1))
    (filt_mem _ a.2 (unm_hole N rho a.2 f2) (rng N) (mem_rng_of _ _ rg.2))

/-- Every branch of the canonical tree of the restricted DNF is a matching. -/
theorem br_mtU (N : Nat) (rho : Nat -> Nat) (F : List (List (Nat × Nat)))
    (hFr : forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N)
    (x : List (Nat × Nat) × Bool) (hx : x ∈ brs (ct (PgU N rho) (HlU N rho) (rmap (tp N rho (N + 1)) F) [])) :
    Mt (PgU N rho) (HlU N rho) (x.1 ++ []) :=
  br_mt (PgU N rho) (HlU N rho) _ []
    (ct_wf (PgU N rho) (HlU N rho) (dist_filt _ (rng (N + 1)) (rng_dist (N + 1))) (dist_filt _ (rng N) (rng_dist N))
      (rmap (tp N rho (N + 1)) F) (rmap_rng N rho F hFr) [])
    (Mt.mk (fun _ h => nomatch h) (fun _ h => nomatch h)) x hx

/-! The hybrid sequence. -/

theorem upd_lt (N : Nat) (g : Nat -> Nat) (hg : forall x, x < N + 1 -> g x < N + 1) :
    forall S : List (Nat × Nat), (forall d, d ∈ S -> d.2 < N + 1) -> forall x, x < N + 1 -> upd g S x < N + 1
  | [], _, x, hx => hg x hx
  | c :: S, h, x, hx => by
    show extF (upd g S) c.1 c.2 x < N + 1
    cases Nat.decEq x c.1 with
    | isTrue q =>
      rw [q, extF_at]
      exact h c (List.Mem.head S)
    | isFalse q =>
      rw [extF_ne (upd g S) c.1 c.2 x q]
      exact upd_lt N g hg S (fun d hd => h d (List.Mem.tail c hd)) x hx

theorem pw_holes : forall S : List (Nat × Nat), Compat S S -> Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) S ->
    Pw (fun a c : Nat × Nat => Not (a.2 = c.2)) S
  | [], _, _ => True.intro
  | c :: S, hc, hp =>
    And.intro (fun b hb e => hp.1 b hb ((hc c (List.Mem.head S) b (List.Mem.tail c hb)).2 e))
      (pw_holes S (fun a ha b hb => hc a (List.Mem.tail c ha) b (List.Mem.tail c hb)) hp.2)

/-- A bad restriction has a hybrid restriction and a code decoding back to it. -/
theorem hyb_code (N l w s : Nat) (F : List (List (Nat × Nat)))
    (hFt : forall t, t ∈ F -> Compat t t /\ Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) t /\ t.length <= w)
    (hFr : forall t, t ∈ F -> forall a, a ∈ t -> a.1 < N + 1 /\ a.2 < N)
    (rho : Nat -> Nat) (hA : rho ∈ allSeq (N + 1) (N + 1)) (hR : inR N l rho = true)
    (x : List (Nat × Nat) × Bool) (hx : x ∈ brs (ct (PgU N rho) (HlU N rho) (rmap (tp N rho (N + 1)) F) []))
    (hs : s <= x.1.length) :
    Exists fun k => Exists fun g => g ∈ allSeq (N + 1) (N + 1) /\ inR N (l + k) g = true /\ s <= k + k /\
      Exists fun masks : List (List Nat) => Exists fun ans : List Nat =>
        masks.length <= s /\ (forall mk, mk ∈ masks -> mk.length <= w /\ forall c, c ∈ mk -> c < 3) /\
        ans.length = s /\ (forall a, a ∈ ans -> a < w + w + (FVof N g).length) /\
        (forall c, c ∈ dec F (FVof N g) masks (tp N g (N + 1)) [] ans s -> c ∈ tp N rho (N + 1)) /\
        (forall c, c ∈ tp N rho (N + 1) -> c ∈ dec F (FVof N g) masks (tp N g (N + 1)) [] ans s) := by
  have inj := injB_inj N rho (and_l hR)
  have hr : Compat (tp N rho (N + 1)) (tp N rho (N + 1)) := (tp_mt N rho inj).cons
  have ⟨S, hSF, hSP, hall⟩ := res_unfold _ _ _ F w [] s
    (exists_code (PgU N rho) (HlU N rho) (tp N rho (N + 1)) F w hr (hU N rho) hFt x hx (br_mtU N rho F hFr x hx) s hs)
  -- the new pairs
  have hSr : forall c, c ∈ S -> c.1 < N + 1 /\ c.2 < N := fun c hc => by
    have ⟨t, ht⟩ := hSF c hc
    exact hFr t ht.1 c ht.2
  have hfree : forall c, c ∈ S -> mB N rho c.1 = false := fun c hc =>
    unm_pig N rho c.1 (hSP.1 c hc (true, c.1) (List.Mem.head _)).2 (hSr c hc).1
  have hfh : forall c, c ∈ S -> freeH N rho c.2 = true := fun c hc =>
    unm_hole N rho c.2 (hSP.1 c hc (false, c.2) (List.Mem.tail _ (List.Mem.head _))).2
  have hSS : Compat S S := compat_mono _ _ S S hSP.2.1 (fun c hc => mem_app_l c _ S hc) (fun c hc => mem_app_l c _ S hc)
  have hin := upd_in N l rho hR S (fun c hc => And.intro (hSr c hc).1 (And.intro (hSr c hc).2
    (And.intro (hfree c hc) (hfh c hc)))) hSP.2.2 (pw_holes S hSS hSP.2.2)
  have ⟨g, hgA, hag⟩ := exists_agree (N + 1) (upd rho S) (N + 1)
    (upd_lt N rho (fun y hy => allSeq_rng (N + 1) (N + 1) rho hA y hy) S
      (fun d hd => Nat.lt_succ_of_lt (hSr d hd).2))
  have hgR : inR N (l + S.length) g = true := (inR_ext N (l + S.length) g (upd rho S) hag).trans hin
  -- the hybrid satisfies HC with the free vertices of g
  have hHC : HC (PgU N rho) (HlU N rho) (tp N rho (N + 1)) [] S (FVof N g) (tp N g (N + 1)) := by
    refine And.intro ?_ (And.intro ?_ (And.intro (fun _ h => nomatch h) (And.intro ?_ ?_)))
    · intro c hc
      cases tp_hyb_l N rho g S hSP.2.2 hag c hc with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (Or.inr h2)
    · exact fun c hc => tp_hyb_r N rho g S hfree hag c hc
    · exact fun c hc => tp_hyb_S N rho g S hSP.2.2 hSr hag c hc
    · intro v hv hm
      exact fv_cover N g v (inU_range N rho v hv) hm
  have ⟨masks, ans, hl, hml, hbd, hab, hmk, hd1, hd2⟩ := do_unfold F _ _ w [] S s _ (hall _ _ hHC)
  exact Exists.intro S.length (Exists.intro g (And.intro hgA (And.intro hgR (And.intro hbd
    (Exists.intro masks (Exists.intro ans (And.intro hml (And.intro hmk (And.intro hl
      (And.intro hab (And.intro hd1 hd2)))))))))))

end Found.Pnp153

#print axioms Found.Pnp153.unm_pig
#print axioms Found.Pnp153.unm_hole
#print axioms Found.Pnp153.pig_unm
#print axioms Found.Pnp153.hole_unm
#print axioms Found.Pnp153.hU
#print axioms Found.Pnp153.inU_range
#print axioms Found.Pnp153.mem_rmap
#print axioms Found.Pnp153.rmap_rng
#print axioms Found.Pnp153.br_mtU
#print axioms Found.Pnp153.upd_lt
#print axioms Found.Pnp153.pw_holes
#print axioms Found.Pnp153.hyb_code

/-
  T330 piece 152. found/Pnp152 -- hybrids as restriction sequences for the matching switching
  lemma (proof complexity ladder, step 3: bounded-depth Frege).

  add_pair: adding a pair (i, j) with i a free pigeon and j a free hole to an injective
  restriction with l pairs gives one with l + 1 pairs. upd g S writes the pairs of S into g;
  upd_in: with the pigeons of S free in g, the holes free in g, and distinct pigeons and holes
  in S, upd g S is injective with l + |S| pairs. For a sequence g'' agreeing with upd g S on the
  pigeons, the pairs of g'' are the pairs of g together with S (tp_hyb_l, tp_hyb_r, tp_hyb_S).
  FVof N g lists the free pigeons and free holes of g; len_FVof bounds its length by
  M + 1 + M when g has L pairs and L + M = N; fv_cover: every vertex not matched by the pairs of
  g is listed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp151

namespace Found.Pnp152

open Found.Pnp65 (cntI anyI anyI_true anyI_false)
open Found.Pnp115 (Pw mem_cons_cases beq_eq beq_self anyL anyL_true)
open Found.Pnp116 (mem_app_l mem_app_r len_app anyL_ex)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp122 (anyL_false_all)
open Found.Pnp124 (rng mem_rng_of extF extF_at len_mapL)
open Found.Pnp125 (blt_of_lt lt_of_blt)
open Found.Pnp131 (anyI_none)
open Found.Pnp140 (beq_ne)
open Found.Pnp141 (filt filt_mem not_not_used)
open Found.Pnp142 (and_l and_r)
open Found.Pnp143 (tp mem_tp tp_mem)
open Found.Pnp144 (mB msz injB freeH inR injB_inj cntI_drop len_filt_rng free_pig free_hole_le)
open Found.Pnp145 (extF_ne injB_of)
open Found.Pnp146 (matchedB)
open Found.Pnp149 (pair_eq)

/-- Adding a pair (free pigeon, free hole). -/
theorem add_pair (N l : Nat) (g : Nat -> Nat) (hg : inR N l g = true) (i j : Nat) (hi : i < N + 1)
    (hm : mB N g i = false) (hj : j < N) (hh : freeH N g j = true) : inR N (l + 1) (extF g i j) = true := by
  have inj := injB_inj N g (and_l hg)
  have hs : msz N g = l := beq_eq _ _ (and_r hg)
  have nh : forall x, x < N + 1 -> g x < N -> Not (g x = j) := fun x hx hl e => by
    have t : anyI (fun x => mB N g x && Nat.beq (g x) j) (N + 1) = true :=
      anyI_true _ x (by
        show (Nat.blt (g x) N && Nat.beq (g x) j) = true
        rw [blt_of_lt _ _ hl, e, beq_self]
        try rfl) (N + 1) hx
    have hh' : (!(anyI (fun x => mB N g x && Nat.beq (g x) j) (N + 1))) = true := hh
    rw [t] at hh'
    exact Bool.noConfusion hh'
  have ij : injB N (extF g i j) = true := injB_of N _ (fun x x' hx hx' hlt he => by
    cases Nat.decEq x i with
    | isTrue q =>
      cases Nat.decEq x' i with
      | isTrue q' => rw [q, q']
      | isFalse q' =>
        rw [q, extF_at, extF_ne g i j x' q'] at he
        have hl' : g x' < N := by
          rw [<- he]
          exact hj
        exact absurd he.symm (nh x' hx' hl')
    | isFalse q =>
      rw [extF_ne g i j x q] at hlt he
      cases Nat.decEq x' i with
      | isTrue q' =>
        rw [q', extF_at] at he
        exact absurd he (nh x hx hlt)
      | isFalse q' =>
        rw [extF_ne g i j x' q'] at he
        exact inj x x' hx hx' hlt he)
  have d := cntI_drop (mB N (extF g i j)) (mB N g) i
    (by
      show Nat.blt (extF g i j i) N = true
      rw [extF_at]
      exact blt_of_lt _ _ hj) hm
    (fun x q => by
      show Nat.blt (extF g i j x) N = Nat.blt (g x) N
      rw [extF_ne g i j x q]) (N + 1) hi
  have hs' : msz N (extF g i j) = l + 1 := by
    show cntI (mB N (extF g i j)) (N + 1) = l + 1
    rw [d]
    show msz N g + 1 = l + 1
    rw [hs]
  show (injB N (extF g i j) && Nat.beq (msz N (extF g i j)) (l + 1)) = true
  rw [ij, hs', beq_self]
  try rfl

/-- Writing the pairs of S into g. -/
def upd (g : Nat -> Nat) : List (Nat × Nat) -> Nat -> Nat
  | [] => g
  | c :: S => extF (upd g S) c.1 c.2

theorem upd_other (g : Nat -> Nat) (x : Nat) : forall S : List (Nat × Nat), (forall d, d ∈ S -> Not (x = d.1)) ->
    upd g S x = g x
  | [], _ => rfl
  | c :: S, h => by
    show extF (upd g S) c.1 c.2 x = g x
    rw [extF_ne (upd g S) c.1 c.2 x (h c (List.Mem.head S))]
    exact upd_other g x S (fun d hd => h d (List.Mem.tail c hd))

theorem upd_at (g : Nat -> Nat) : forall S : List (Nat × Nat), Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) S ->
    forall d, d ∈ S -> upd g S d.1 = d.2
  | [], _, _, h => nomatch h
  | c :: S, hp, d, h => by
    show extF (upd g S) c.1 c.2 d.1 = d.2
    cases mem_cons_cases h with
    | inl e => rw [e, extF_at]
    | inr h2 =>
      have ne : Not (d.1 = c.1) := fun e => hp.1 d h2 e.symm
      rw [extF_ne (upd g S) c.1 c.2 d.1 ne]
      exact upd_at g S hp.2 d h2

/-- The hybrid sequence is an injective restriction with l + |S| pairs. -/
theorem upd_in (N l : Nat) (g : Nat -> Nat) (hg : inR N l g = true) : forall S : List (Nat × Nat),
    (forall c, c ∈ S -> c.1 < N + 1 /\ c.2 < N /\ mB N g c.1 = false /\ freeH N g c.2 = true) ->
    Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) S -> Pw (fun a c : Nat × Nat => Not (a.2 = c.2)) S ->
    inR N (l + S.length) (upd g S) = true
  | [], _, _, _ => hg
  | c :: S, hS, hp, hh => by
    have ih := upd_in N l g hg S (fun d hd => hS d (List.Mem.tail c hd)) hp.2 hh.2
    have hc := hS c (List.Mem.head S)
    have hm : mB N (upd g S) c.1 = false := by
      show Nat.blt (upd g S c.1) N = false
      rw [upd_other g c.1 S (fun d hd => hp.1 d hd)]
      exact hc.2.2.1
    have hf : freeH N (upd g S) c.2 = true := by
      have hz : anyI (fun x => mB N (upd g S) x && Nat.beq (upd g S x) c.2) (N + 1) = false :=
        anyI_none _ (N + 1) (fun x hx => by
          cases e : anyL (fun d : Nat × Nat => Nat.beq d.1 x) S with
          | true =>
            have ⟨d, hd⟩ := anyL_ex _ S e
            have dx : d.1 = x := beq_eq _ _ hd.2
            have ne : Nat.beq (upd g S x) c.2 = false := by
              rw [<- dx, upd_at g S hp.2 d hd.1]
              exact beq_ne d.2 c.2 (fun q => hh.1 d hd.1 q.symm)
            show (mB N (upd g S) x && Nat.beq (upd g S x) c.2) = false
            rw [ne]
            cases mB N (upd g S) x <;> rfl
          | false =>
            have ux : upd g S x = g x := upd_other g x S (fun d hd q => by
              have t : Nat.beq d.1 x = false := anyL_false_all _ S e d hd
              rw [<- q, beq_self] at t
              exact Bool.noConfusion t)
            have t : (mB N g x && Nat.beq (g x) c.2) = false :=
              anyI_false _ (N + 1) (not_not_used _ hc.2.2.2) x hx
            show (Nat.blt (upd g S x) N && Nat.beq (upd g S x) c.2) = false
            rw [ux]
            exact t)
      show (!(anyI (fun x => mB N (upd g S) x && Nat.beq (upd g S x) c.2) (N + 1))) = true
      rw [hz]
      try rfl
    exact add_pair N (l + S.length) (upd g S) ih c.1 c.2 hc.1 hm hc.2.1 hf

/-! The pairs of the hybrid sequence. -/

theorem tp_hyb_l (N : Nat) (g g2 : Nat -> Nat) (S : List (Nat × Nat))
    (hp : Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) S) (hag : forall x, x < N + 1 -> g2 x = upd g S x)
    (x : Nat × Nat) (hx : x ∈ tp N g2 (N + 1)) : x ∈ tp N g (N + 1) \/ x ∈ S := by
  have m := mem_tp N g2 x (N + 1) hx
  cases e : anyL (fun d : Nat × Nat => Nat.beq d.1 x.1) S with
  | true =>
    have ⟨d, hd⟩ := anyL_ex _ S e
    have dx : d.1 = x.1 := beq_eq _ _ hd.2
    have v : x.2 = d.2 := by
      rw [m.2.2, hag x.1 m.1, <- dx, upd_at g S hp d hd.1]
    have xd : x = d := pair_eq x d dx.symm v
    rw [xd]
    exact Or.inr hd.1
  | false =>
    have ux : upd g S x.1 = g x.1 := upd_other g x.1 S (fun d hd q => by
      have t : Nat.beq d.1 x.1 = false := anyL_false_all _ S e d hd
      rw [<- q, beq_self] at t
      exact Bool.noConfusion t)
    have gx : g2 x.1 = g x.1 := (hag x.1 m.1).trans ux
    have hl : g x.1 < N := by
      rw [<- gx]
      exact m.2.1
    have mem := tp_mem N g x.1 hl (N + 1) m.1
    have xe : x = (x.1, g x.1) := pair_eq x (x.1, g x.1) rfl (m.2.2.trans gx)
    rw [xe]
    exact Or.inl mem

theorem tp_hyb_r (N : Nat) (g g2 : Nat -> Nat) (S : List (Nat × Nat))
    (hfree : forall d, d ∈ S -> mB N g d.1 = false) (hag : forall x, x < N + 1 -> g2 x = upd g S x)
    (x : Nat × Nat) (hx : x ∈ tp N g (N + 1)) : x ∈ tp N g2 (N + 1) := by
  have m := mem_tp N g x (N + 1) hx
  have ux : upd g S x.1 = g x.1 := upd_other g x.1 S (fun d hd q => by
    have t := hfree d hd
    rw [<- q] at t
    have t' : Nat.blt (g x.1) N = false := t
    rw [blt_of_lt _ _ m.2.1] at t'
    exact Bool.noConfusion t')
  have gx : g2 x.1 = g x.1 := (hag x.1 m.1).trans ux
  have hl : g2 x.1 < N := by
    rw [gx]
    exact m.2.1
  have mem := tp_mem N g2 x.1 hl (N + 1) m.1
  have xe : x = (x.1, g2 x.1) := pair_eq x (x.1, g2 x.1) rfl (m.2.2.trans gx.symm)
  rw [xe]
  exact mem

theorem tp_hyb_S (N : Nat) (g g2 : Nat -> Nat) (S : List (Nat × Nat))
    (hp : Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) S) (hr : forall d, d ∈ S -> d.1 < N + 1 /\ d.2 < N)
    (hag : forall x, x < N + 1 -> g2 x = upd g S x) (d : Nat × Nat) (hd : d ∈ S) : d ∈ tp N g2 (N + 1) := by
  have gd : g2 d.1 = d.2 := (hag d.1 (hr d hd).1).trans (upd_at g S hp d hd)
  have hl : g2 d.1 < N := by
    rw [gd]
    exact (hr d hd).2
  have mem := tp_mem N g2 d.1 hl (N + 1) (hr d hd).1
  have de : d = (d.1, g2 d.1) := pair_eq d (d.1, g2 d.1) rfl gd.symm
  rw [de]
  exact mem

/-! Free vertices. -/

def FVof (N : Nat) (g : Nat -> Nat) : List (Bool × Nat) :=
  mapL (fun i => (true, i)) (filt (fun i => !(mB N g i)) (rng (N + 1))) ++
    mapL (fun j => (false, j)) (filt (freeH N g) (rng N))

theorem len_FVof (N L M : Nat) (hLM : L + M = N) (g : Nat -> Nat) (h : inR N L g = true) :
    (FVof N g).length <= M + 1 + M := by
  show (mapL (fun i => (true, i)) (filt (fun i => !(mB N g i)) (rng (N + 1))) ++
    mapL (fun j => (false, j)) (filt (freeH N g) (rng N))).length <= M + 1 + M
  rw [len_app, len_mapL, len_mapL, len_filt_rng, len_filt_rng, free_pig N L M hLM g h]
  exact Nat.add_le_add_left (free_hole_le N L M hLM g h) (M + 1)

theorem fv_cover (N : Nat) (g : Nat -> Nat) (v : Bool × Nat) (hv : (v.1 = true -> v.2 < N + 1) /\ (v.1 = false -> v.2 < N))
    (hm : matchedB v (tp N g (N + 1)) = false) : Exists fun c => c ∈ FVof N g /\ c.2 = v.2 := by
  cases v with
  | mk b i =>
    cases b with
    | true =>
      have hi : i < N + 1 := hv.1 rfl
      have nm : mB N g i = false := by
        cases e : mB N g i with
        | false => rfl
        | true =>
          have t : anyL (fun x : Nat × Nat => Nat.beq x.1 i) (tp N g (N + 1)) = true :=
            anyL_true _ (i, g i) (beq_self i) _ (tp_mem N g i (lt_of_blt _ _ e) (N + 1) hi)
          have hm' : anyL (fun x : Nat × Nat => Nat.beq x.1 i) (tp N g (N + 1)) = false := hm
          rw [t] at hm'
          exact Bool.noConfusion hm'
      have hf : (!(mB N g i)) = true := by
        rw [nm]
        try rfl
      exact Exists.intro (true, i) (And.intro (mem_app_l _ _ _ (mem_mapL (fun i => (true, i)) i _
        (filt_mem _ i hf (rng (N + 1)) (mem_rng_of (N + 1) i hi)))) rfl)
    | false =>
      have hj : i < N := hv.2 rfl
      have fh : freeH N g i = true := by
        have hz : anyI (fun x => mB N g x && Nat.beq (g x) i) (N + 1) = false :=
          anyI_none _ (N + 1) (fun x hx => by
            show (Nat.blt (g x) N && Nat.beq (g x) i) = false
            cases e1 : Nat.blt (g x) N with
            | false => rfl
            | true =>
              cases e2 : Nat.beq (g x) i with
              | false => rfl
              | true =>
                have t : anyL (fun x : Nat × Nat => Nat.beq x.2 i) (tp N g (N + 1)) = true :=
                  anyL_true _ (x, g x) e2 _ (tp_mem N g x (lt_of_blt _ _ e1) (N + 1) hx)
                have hm' : anyL (fun x : Nat × Nat => Nat.beq x.2 i) (tp N g (N + 1)) = false := hm
                rw [t] at hm'
                exact Bool.noConfusion hm')
        show (!(anyI (fun x => mB N g x && Nat.beq (g x) i) (N + 1))) = true
        rw [hz]
        try rfl
      exact Exists.intro (false, i) (And.intro (mem_app_r _ _ _ (mem_mapL (fun j => (false, j)) i _
        (filt_mem _ i fh (rng N) (mem_rng_of N i hj)))) rfl)

end Found.Pnp152

#print axioms Found.Pnp152.add_pair
#print axioms Found.Pnp152.upd_other
#print axioms Found.Pnp152.upd_at
#print axioms Found.Pnp152.upd_in
#print axioms Found.Pnp152.tp_hyb_l
#print axioms Found.Pnp152.tp_hyb_r
#print axioms Found.Pnp152.tp_hyb_S
#print axioms Found.Pnp152.len_FVof
#print axioms Found.Pnp152.fv_cover

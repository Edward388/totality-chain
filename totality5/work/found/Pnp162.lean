/-
  T330 piece 162. found/Pnp162 -- consecutive levels of the layer induction (proof complexity
  ladder, step 3: bounded-depth Frege).

  For injective restrictions rho = rs i and rho' = rs (i + 1) with rho' extending rho, the new
  pairs newP (pairs of rho' on pigeons free in rho) form a matching over the free pigeons and
  holes of rho whose free pigeons and holes are those of rho' (rfree_step). Tools: pgU_of,
  pgU_get, hlU_of, hlU_get, freeH_of, freeH_get (membership in the free universes), mem_newP,
  newP_of, newP_sub. Sizes: with l + m = N an injective restriction with l pairs has exactly
  m + 1 free pigeons (len_pgU) and at least m free holes (hole_count, len_hlU: used holes are
  images of matched pigeons).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp161

namespace Found.Pnp162

open Found.Pnp65 (bv cntI anyI anyI_true selN)
open Found.Pnp115 (beq_eq beq_self)
open Found.Pnp120 (mapL)
open Found.Pnp123 (Dist)
open Found.Pnp124 (rng mem_rng mem_rng_of rng_dist len_rng len_mapL)
open Found.Pnp125 (lt_of_blt)
open Found.Pnp126 (pigeon)
open Found.Pnp127 (mem_mapL_inv)
open Found.Pnp131 (anyI_none)
open Found.Pnp133 (Cons Compat Mt)
open Found.Pnp140 (RFree)
open Found.Pnp141 (filt mem_filt filt_mem dist_filt not_not_used)
open Found.Pnp142 (and_l and_r)
open Found.Pnp143 (tp mem_tp tp_mem tp_mt InjR)
open Found.Pnp144 (mB msz freeH inR injB_inj free_pig len_filt_rng cnt_compl dist_mapL)
open Found.Pnp153 (PgU HlU)
open Found.Pnp156 (extB extB_get)
open Found.Pnp159 (srch srch_spec anyI_all_false)
open Found.Pnp161 (newS newP)

theorem pgU_of (N : Nat) (rho : Nat -> Nat) (i : Nat) (hi : i < N + 1) (h : mB N rho i = false) : i ∈ PgU N rho :=
  filt_mem _ i (by show (!(mB N rho i)) = true; rw [h]; rfl) _ (mem_rng_of _ _ hi)

theorem pgU_get (N : Nat) (rho : Nat -> Nat) (i : Nat) (h : i ∈ PgU N rho) : i < N + 1 /\ mB N rho i = false :=
  And.intro (mem_rng _ _ (mem_filt _ i _ h).1) (not_not_used _ (mem_filt _ i _ h).2)

theorem hlU_of (N : Nat) (rho : Nat -> Nat) (j : Nat) (hj : j < N) (h : freeH N rho j = true) : j ∈ HlU N rho :=
  filt_mem _ j h _ (mem_rng_of _ _ hj)

theorem hlU_get (N : Nat) (rho : Nat -> Nat) (j : Nat) (h : j ∈ HlU N rho) : j < N /\ freeH N rho j = true :=
  And.intro (mem_rng _ _ (mem_filt _ j _ h).1) (mem_filt _ j _ h).2

theorem freeH_get (N : Nat) (rho : Nat -> Nat) (j : Nat) (h : freeH N rho j = true) (x : Nat) (hx : x < N + 1)
    (hm : mB N rho x = true) (e : rho x = j) : False := by
  have t : anyI (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1) = true :=
    anyI_true _ x (by show (mB N rho x && Nat.beq (rho x) j) = true; rw [hm, e, beq_self]; rfl) (N + 1) hx
  have h' : (!(anyI (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1))) = true := h
  rw [t] at h'
  exact Bool.noConfusion h'

theorem freeH_of (N : Nat) (rho : Nat -> Nat) (j : Nat)
    (h : forall x, x < N + 1 -> mB N rho x = true -> rho x = j -> False) : freeH N rho j = true := by
  have z : anyI (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1) = false := anyI_none _ (N + 1) (fun x hx => by
    show (mB N rho x && Nat.beq (rho x) j) = false
    cases e1 : mB N rho x with
    | false => rfl
    | true =>
      cases e2 : Nat.beq (rho x) j with
      | false => rfl
      | true => exact absurd (h x hx e1 (beq_eq _ _ e2)) (fun f => f))
  show (!(anyI (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1))) = true
  rw [z]
  rfl

theorem mB_true (N : Nat) (rho : Nat -> Nat) (x : Nat) (h : rho x < N) : mB N rho x = true := Found.Pnp125.blt_of_lt _ _ h

theorem mem_newP (N : Nat) (rs : Nat -> Nat -> Nat) (i : Nat) (z : Nat × Nat) (hz : z ∈ newP N rs i) :
    z.1 < N + 1 /\ mB N (rs i) z.1 = false /\ rs (i + 1) z.1 < N /\ z.2 = rs (i + 1) z.1 := by
  have t := mem_tp N (newS N rs i) z (N + 1) hz
  have t2 : selN (mB N (rs i) z.1) N (rs (i + 1) z.1) < N := t.2.1
  have t3 : z.2 = selN (mB N (rs i) z.1) N (rs (i + 1) z.1) := t.2.2
  cases e : mB N (rs i) z.1 with
  | true => rw [e] at t2; exact absurd t2 (Nat.lt_irrefl N)
  | false =>
    rw [e] at t2 t3
    exact And.intro t.1 (And.intro rfl (And.intro t2 t3))

theorem newP_of (N : Nat) (rs : Nat -> Nat -> Nat) (i x : Nat) (hx : x < N + 1) (hm : mB N (rs i) x = false)
    (hl : rs (i + 1) x < N) : (x, rs (i + 1) x) ∈ newP N rs i := by
  have e : newS N rs i x = rs (i + 1) x := by
    show selN (mB N (rs i) x) N (rs (i + 1) x) = rs (i + 1) x
    rw [hm]
    rfl
  have t := tp_mem N (newS N rs i) x (by rw [e]; exact hl) (N + 1) hx
  rw [e] at t
  exact t

theorem newP_sub (N : Nat) (rs : Nat -> Nat -> Nat) (i : Nat) (z : Nat × Nat) (hz : z ∈ newP N rs i) :
    z ∈ tp N (rs (i + 1)) (N + 1) := by
  have t := mem_newP N rs i z hz
  have e : z = (z.1, rs (i + 1) z.1) := by rw [<- t.2.2.2]
  rw [e]
  exact tp_mem N (rs (i + 1)) z.1 t.2.2.1 (N + 1) t.1

/-- On pigeons matched by rho, rho' and rho agree and both match. -/
theorem ext_mB (N : Nat) (rho rho' : Nat -> Nat) (hx : extB N rho rho' = true) (x : Nat) (hx1 : x < N + 1)
    (hm : mB N rho x = true) : rho' x = rho x /\ mB N rho' x = true := by
  have e := extB_get N rho rho' hx x hx1 hm
  refine And.intro e ?_
  show Nat.blt (rho' x) N = true
  rw [e]
  exact hm

/-- The new pairs restrict level i to level i + 1. -/
theorem rfree_step (N : Nat) (rs : Nat -> Nat -> Nat) (i : Nat) (h1 : InjR N (rs (i + 1)))
    (hx : extB N (rs i) (rs (i + 1)) = true) :
    RFree (PgU N (rs i)) (HlU N (rs i)) (PgU N (rs (i + 1))) (HlU N (rs (i + 1))) (newP N rs i) := by
  refine RFree.mk (Mt.mk (fun z hz => ?_) (fun z hz z' hz' => ?_)) (fun a ha hn => ?_) (fun j hj hn => ?_)
    (fun a ha => ?_) (fun j hj => ?_)
  · have t := mem_newP N rs i z hz
    refine And.intro (pgU_of N (rs i) z.1 t.1 t.2.1) (hlU_of N (rs i) z.2 (by rw [t.2.2.2]; exact t.2.2.1) ?_)
    refine freeH_of N (rs i) z.2 (fun x hx1 hm e => ?_)
    have em := ext_mB N (rs i) (rs (i + 1)) hx x hx1 hm
    have q : x = z.1 := h1 x z.1 hx1 t.1 (by rw [em.1, e, t.2.2.2]; exact t.2.2.1)
      (em.1.trans (e.trans t.2.2.2))
    rw [q, t.2.1] at hm
    exact Bool.noConfusion hm
  · have M := tp_mt N (rs (i + 1)) h1
    exact M.cons z (newP_sub N rs i z hz) z' (newP_sub N rs i z' hz')
  · have g := pgU_get N (rs i) a ha
    refine pgU_of N (rs (i + 1)) a g.1 ?_
    cases e : mB N (rs (i + 1)) a with
    | false => rfl
    | true => exact absurd rfl (hn _ (newP_of N rs i a g.1 g.2 (lt_of_blt _ _ e)))
  · have g := hlU_get N (rs i) j hj
    refine hlU_of N (rs (i + 1)) j g.1 (freeH_of N (rs (i + 1)) j (fun x hx1 hm e => ?_))
    cases e2 : mB N (rs i) x with
    | true =>
      have em := ext_mB N (rs i) (rs (i + 1)) hx x hx1 e2
      exact freeH_get N (rs i) j g.2 x hx1 e2 (em.1.symm.trans e)
    | false => exact hn _ (newP_of N rs i x hx1 e2 (lt_of_blt _ _ hm)) e
  · have g := pgU_get N (rs (i + 1)) a ha
    refine And.intro (pgU_of N (rs i) a g.1 ?_) (fun z hz q => ?_)
    · cases e : mB N (rs i) a with
      | false => rfl
      | true =>
        have em := ext_mB N (rs i) (rs (i + 1)) hx a g.1 e
        rw [em.2] at g
        exact Bool.noConfusion g.2
    · have t := mem_newP N rs i z hz
      have m1 : mB N (rs (i + 1)) a = true := by rw [<- q]; exact mB_true N _ _ t.2.2.1
      rw [m1] at g
      exact Bool.noConfusion g.2
  · have g := hlU_get N (rs (i + 1)) j hj
    refine And.intro (hlU_of N (rs i) j g.1 (freeH_of N (rs i) j (fun x hx1 hm e => ?_))) (fun z hz q => ?_)
    · have em := ext_mB N (rs i) (rs (i + 1)) hx x hx1 hm
      exact freeH_get N (rs (i + 1)) j g.2 x hx1 em.2 (em.1.trans e)
    · have t := mem_newP N rs i z hz
      exact freeH_get N (rs (i + 1)) j g.2 z.1 t.1 (mB_true N _ _ t.2.2.1) (t.2.2.2.symm.trans q)

/-- Used holes are images of matched pigeons, so at least m holes are free. -/
theorem hole_count (N l m : Nat) (hlm : l + m = N) (rho : Nat -> Nat) (hR : inR N l rho = true) :
    m <= cntI (freeH N rho) N := by
  have inj := injB_inj N rho (and_l hR)
  have hs : msz N rho = l := beq_eq _ _ (and_r hR)
  let U := filt (fun j => !(freeH N rho j)) (rng N)
  let pre : Nat -> Nat := fun j => srch (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1)
  have hpre : forall j, j ∈ U -> pre j < N + 1 /\ mB N rho (pre j) = true /\ rho (pre j) = j := fun j hj => by
    have u := mem_filt _ j _ hj
    have a : anyI (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1) = true := by
      have u2 : (!(freeH N rho j)) = true := u.2
      have u3 : (!(!(anyI (fun i => mB N rho i && Nat.beq (rho i) j) (N + 1)))) = true := u2
      rw [Found.Pnp132.not_not] at u3
      exact u3
    have s := srch_spec _ (N + 1) a
    exact And.intro s.1 (And.intro (and_l s.2) (beq_eq _ _ (and_r s.2)))
  have dU : Dist U := dist_filt _ _ (rng_dist N)
  have T_dist : Dist (mapL pre U) := dist_mapL pre U dU (fun a c ha hc q =>
    (hpre a ha).2.2.symm.trans ((congrArg rho q).trans (hpre c hc).2.2))
  have pg := pigeon (mB N rho) (N + 1) (mapL pre U) T_dist (fun v hv => by
    have ⟨a, ha⟩ := mem_mapL_inv pre v U hv
    rw [ha.2]
    exact And.intro (hpre a ha.1).1 (hpre a ha.1).2.1)
  rw [len_mapL, len_filt_rng] at pg
  have used : cntI (fun j => !(freeH N rho j)) N <= l := Nat.le_trans pg (Nat.le_of_eq hs)
  have c := cnt_compl (freeH N rho) N
  have c2 : m + cntI (fun j => !(freeH N rho j)) N <= cntI (freeH N rho) N + cntI (fun j => !(freeH N rho j)) N := by
    exact Nat.le_trans (Nat.add_le_add_left used m)
      (Nat.le_of_eq ((Nat.add_comm m l).trans (hlm.trans c.symm)))
  exact Found.Pnp99.add_cancel_r' _ c2

theorem len_pgU (N l m : Nat) (hlm : l + m = N) (rho : Nat -> Nat) (hR : inR N l rho = true) :
    (PgU N rho).length = m + 1 := by
  show (filt (fun i => !(mB N rho i)) (rng (N + 1))).length = m + 1
  rw [len_filt_rng]
  exact free_pig N l m hlm rho hR

theorem len_hlU (N l m : Nat) (hlm : l + m = N) (rho : Nat -> Nat) (hR : inR N l rho = true) :
    m <= (HlU N rho).length /\ (HlU N rho).length <= m := by
  show m <= (filt (freeH N rho) (rng N)).length /\ (filt (freeH N rho) (rng N)).length <= m
  rw [len_filt_rng]
  exact And.intro (hole_count N l m hlm rho hR) (Found.Pnp144.free_hole_le N l m hlm rho hR)

theorem dist_pgU (N : Nat) (rho : Nat -> Nat) : Dist (PgU N rho) := dist_filt _ _ (rng_dist (N + 1))
theorem dist_hlU (N : Nat) (rho : Nat -> Nat) : Dist (HlU N rho) := dist_filt _ _ (rng_dist N)

end Found.Pnp162

#print axioms Found.Pnp162.pgU_of
#print axioms Found.Pnp162.pgU_get
#print axioms Found.Pnp162.hlU_of
#print axioms Found.Pnp162.hlU_get
#print axioms Found.Pnp162.freeH_get
#print axioms Found.Pnp162.freeH_of
#print axioms Found.Pnp162.mB_true
#print axioms Found.Pnp162.mem_newP
#print axioms Found.Pnp162.newP_of
#print axioms Found.Pnp162.newP_sub
#print axioms Found.Pnp162.ext_mB
#print axioms Found.Pnp162.rfree_step
#print axioms Found.Pnp162.hole_count
#print axioms Found.Pnp162.len_pgU
#print axioms Found.Pnp162.len_hlU
#print axioms Found.Pnp162.dist_pgU
#print axioms Found.Pnp162.dist_hlU

/-
  T330 piece 1288. found/Pnp1288 -- the Sigma_2 form with certified predecessor lists (route (a)-2,
  step (viii), part (b): witness lists, consistent lists, covering and read values depend on the
  predecessor lists only pointwise (up_tr, cov_tr, cons_tr, valW_tr), so in Pnp1285.ppst_list the
  predecessor lists of the guessed skeleton can be replaced by the lists read off claims C that pass
  every universal last-toucher check (ppst_cert); from left to right C is the true claims trueC).

  up_tr, cov_tr, cons_tr, valW_tr, ppst_cert.
    * up_tr, cons_tr, ppst_cert.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1285
import found.Pnp1287

namespace Found.Pnp1288

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp690 (look)
open Found.Pnp741 (prH)
open Found.Pnp752 (V2)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1261 (F2 v2)
open Found.Pnp1277 (qOf)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1282 (Up Inc)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc ppst_list)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (tp prP trueC prP_eq cl_true)

theorem up_tr (pr pr' : Nat -> List Nat) (hP : forall j, pr j = pr' j) (J : Nat -> Bool) (j : Nat) (l : List Nat)
    (h : Up pr J j l) : Up pr' J j l := by
  induction h with
  | nil => exact Up.nil
  | cons x l _ hx ih =>
    refine Up.cons x l ih ?_
    cases hx with
    | inl e => exact Or.inl e
    | inr q =>
      obtain ⟨v, hv, hJv, hxv⟩ := q.2
      exact Or.inr ⟨q.1, v, hv, hJv, by rw [<- hP v]; exact hxv⟩

theorem cov_tr {α : Type} (pr pr' : Nat -> List Nat) (hP : forall j, pr j = pr' j) (J : Nat -> Bool)
    (w : List (Prod Nat α)) (j : Nat) (h : CovW pr J w j) : CovW pr' J w j :=
  fun u hu hJu => h u (by rw [hP j]; exact hu) hJu

theorem cons_tr {α : Type} (d : α) (pr pr' : Nat -> List Nat) (hP : forall j, pr j = pr' j) (F : Nat -> List α -> α)
    (J : Nat -> Bool) (g : Nat -> α) (w : List (Prod Nat α)) (h : Cons d pr F J g w) : Cons d pr' F J g w := by
  intro e he
  obtain ⟨h1, h2, h3⟩ := h e he
  exact ⟨h1, cov_tr pr pr' hP J w e.1 h2, by rw [<- hP e.1]; exact h3⟩

theorem valW_tr {α : Type} (d : α) (pr pr' : Nat -> List Nat) (hP : forall j, pr j = pr' j) (F : Nat -> List α -> α)
    (J : Nat -> Bool) (g : Nat -> α) (w : List (Prod Nat α)) (j : Nat) :
    valW d pr F J g w j = valW d pr' F J g w j := by
  show (match J j with | true => g j | false => F j (look (vw d J g w) (pr j))) =
    (match J j with | true => g j | false => F j (look (vw d J g w) (pr' j)))
  rw [hP j]

/-- The Sigma_2 form with claims for the last touchers. -/
theorem ppst_cert (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat)
    (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k : Nat) (hok : ProgOK mw xw p k) (d : V2)
    (N M : Nat) (Acc : V2 -> Bool) (hq : 4 <= qOf (k + k + 1) (N + 1))
    (hM : forall x, qOf (k + k + 1) (N + 1) * x <= N + 1 -> x + 1 <= M) :
    Acc (v2 mw xw p b sz c k N) = true <->
      Exists fun H : Nat -> List (Prod Nat Nat) => Exists fun J : Nat -> Bool => Exists fun g : Nat -> V2 =>
      Exists fun C : Nat -> Nat -> Nat -> Prod Bool Nat =>
        H 0 = skT mw xw p b sz c k 0 /\
        (forall j r e w', r < k -> e < 2 -> LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w') /\
        (forall j, j < N + 1 -> forall l, Up (prP k C) J j l -> Inc l -> l.length <= M) /\
        (forall j, j < N + 1 -> forall w, w.length <= (k + k + 1) * M ->
          Cons d (prP k C) (F2 mw xw p b sz c k H) J g w -> CovW (prP k C) J w j ->
          Qc (F2 mw xw p b sz c k H) J g H Acc N j
            (valW d (prP k C) (F2 mw xw p b sz c k H) J g w j) (look (vw d J g w) (prP k C j))) := by
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  · obtain ⟨H, J, g, h0, hcone, hchk⟩ := (ppst_list mw xw p b sz hsz hb c k hok d N M Acc hq hM).mp h
    let C : Nat -> Nat -> Nat -> Prod Bool Nat := trueC sz H
    have ck : forall j r e w', r < k -> e < 2 ->
        LCk (tp sz H r e (j + 1)) (j + 1) (C (j + 1) r e).1 (C (j + 1) r e).2 w' :=
      fun j r e w' _ _ => cl_true sz H j r e w'
    have hP : forall j, prP k C j = prH sz k H j := prP_eq sz k H C ck
    have hP' : forall j, prH sz k H j = prP k C j := fun j => (hP j).symm
    refine ⟨H, J, g, C, h0, ck, fun j hj l hu hi => hcone j hj l (up_tr _ _ hP J j l hu) hi,
      fun j hj w hw hc hcov => ?_⟩
    have q := hchk j hj w hw (cons_tr d _ _ hP _ J g w hc) (cov_tr _ _ hP J w j hcov)
    rw [valW_tr d _ _ hP _ J g w j, hP j]
    exact q
  · obtain ⟨H, J, g, C, h0, ck, hcone, hchk⟩ := h
    have hP : forall j, prP k C j = prH sz k H j := prP_eq sz k H C ck
    have hP' : forall j, prH sz k H j = prP k C j := fun j => (hP j).symm
    refine (ppst_list mw xw p b sz hsz hb c k hok d N M Acc hq hM).mpr
      ⟨H, J, g, h0, fun j hj l hu hi => hcone j hj l (up_tr _ _ hP' J j l hu) hi, fun j hj w hw hc hcov => ?_⟩
    have q := hchk j hj w hw (cons_tr d _ _ hP' _ J g w hc) (cov_tr _ _ hP' J w j hcov)
    rw [valW_tr d _ _ hP' _ J g w j, hP' j]
    exact q

end Found.Pnp1288

#print axioms Found.Pnp1288.up_tr
#print axioms Found.Pnp1288.cov_tr
#print axioms Found.Pnp1288.cons_tr
#print axioms Found.Pnp1288.valW_tr
#print axioms Found.Pnp1288.ppst_cert

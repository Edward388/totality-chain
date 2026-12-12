/-
  T330 piece 645. found/Pnp645 -- the depth of the computation tree under the layer invariant
  (route W, algorithmic side: Pnp642 with the continuation condition only on fitting tree lists).

  The trees collected by the computation are canonical trees ct E rho of the DNFs of the level,
  so with K a bound on their heights (CtOk) the collected list always fits the DNFs done so far at
  the current restriction (Fit K, Pnp555) and consists of canonical trees of those DNFs (CtL). The
  bounds Bnd2 therefore ask the next level to be OK only after such a list (as Pnp598.layerQ gives
  it). Under Bnd2 the invariant InvF (the DNFs
  done so far, the list of trees fitting them) is kept along every child and the rank rkO of
  Pnp642 drops (rank_drop2); the fuel t Q + 1 reaches every leaf below an OK level call (fin_cnt2).
    * CtOk, CtL, Bnd2, InvF;
    * ctl_snoc, mem_mid, mem_tl, snoc_mid, fit_step, rank_drop2, fin_cnt2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp642
import found.Pnp555
import found.Pnp423

namespace Found.Pnp645

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get vecFrom)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp422 (ht)
open Found.Pnp423 (ext_upd)
open Found.Pnp456 (app_assoc')
open Found.Pnp461 (pre)
open Found.Pnp471 (fill)
open Found.Pnp555 (Fit fit_mono fit_snoc app_nil')
open Found.Pnp571 (lpath)
open Found.Pnp572 (full)
open Found.Pnp598 (nxQ)
open Found.Pnp636 (FinT)
open Found.Pnp637 (ON lfO kidsO)
open Found.Pnp641 (AllK fin_rank_le)
open Found.Pnp642 (HOk rkO PP QQ lt_lvl lt_sq1 lt_pn0 lt_pnf lt_tsl lt_tsn ht_l ht_r mem1 mem2 mem_map')

/-- Every canonical tree of a DNF has height at most K. -/
def CtOk (K : Nat) (E : DNF) : Prop := forall rho : Nat -> Option Bool, ht (ct E rho) <= K

/-- The trees are canonical trees of the DNFs, one for one. -/
def CtL : List DNF -> List DT -> Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | E :: Es, T :: Ts => (Exists fun r => T = ct E r) /\ CtL Es Ts

theorem ctl_snoc (E : DNF) (rho : Nat -> Option Bool) :
    forall (Ds : List DNF) (Ts : List DT), CtL Ds Ts -> CtL (Ds ++ [E]) (Ts ++ [ct E rho])
  | [], [], _ => ⟨⟨rho, rfl⟩, True.intro⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: Ds, _ :: Ts, h => ⟨h.1, ctl_snoc E rho Ds Ts h.2⟩

/-- The bounds along the levels, with the next level OK after a fitting list of trees. -/
def Bnd2 (M H K : Nat) (OK : Nat -> Bool -> LC -> Nat -> Prop) : Prop :=
  forall t b f n, OK (t + 1) b f n ->
    (lvD (pre (t + 1) b f)).length <= M /\ (forall E, E ∈ lvD (pre (t + 1) b f) -> HOk H E /\ CtOk K E) /\
    forall (acc : List DT) (rho : Nat -> Option Bool), Fit K (lvD (pre (t + 1) b f)) acc rho ->
      CtL (lvD (pre (t + 1) b f)) acc ->
      OK t b (nxQ t b f n acc rho) (stars (vecFrom rho 0 n))

/-- The invariant: the DNFs done so far and a fitting list of trees. -/
def InvF (K : Nat) (OK : Nat -> Bool -> LC -> Nat -> Prop) : ON -> Prop
  | .lvl t b f n => OK t b f n
  | .sq t b f n Es acc rho => OK (t + 1) b f n /\
      Exists fun done => done ++ Es = lvD (pre (t + 1) b f) /\ Fit K done acc rho /\ CtL done acc
  | .pn t b f n E Es acc _ rho => OK (t + 1) b f n /\
      Exists fun done => done ++ (E :: Es) = lvD (pre (t + 1) b f) /\ Fit K done acc rho /\ CtL done acc
  | .ts t b f n E Es acc _ _ rho => OK (t + 1) b f n /\
      Exists fun done => done ++ (E :: Es) = lvD (pre (t + 1) b f) /\ Fit K done acc rho /\ CtL done acc

theorem mem_mid {β : Type} (E : β) (Es : List β) : forall done : List β, E ∈ done ++ (E :: Es)
  | [] => List.Mem.head Es
  | d :: done => List.Mem.tail d (mem_mid E Es done)

theorem mem_tl {β : Type} (x : β) (Es : List β) : forall done : List β, x ∈ Es -> x ∈ done ++ Es
  | [], h => h
  | d :: done, h => List.Mem.tail d (mem_tl x Es done h)

theorem snoc_mid {β : Type} (done : List β) (E : β) (Es : List β) : (done ++ [E]) ++ Es = done ++ (E :: Es) :=
  app_assoc' done [E] Es

/-- Closing one DNF: the list of trees still fits. -/
theorem fit_step (K : Nat) (t : Nat) (b : Bool) (f : LC) (E : DNF) (Es done : List DNF) (acc : List DT)
    (rho : Nat -> Option Bool) (he : done ++ (E :: Es) = lvD (pre (t + 1) b f)) (hf : Fit K done acc rho)
    (hc : CtOk K E) (hl : CtL done acc) :
    Exists fun done' => done' ++ Es = lvD (pre (t + 1) b f) /\ Fit K done' (acc ++ [ct E rho]) rho /\
      CtL done' (acc ++ [ct E rho]) :=
  ⟨done ++ [E], by rw [snoc_mid]; exact he,
    fit_snoc K rho E (ct E rho) (hc rho) (fun a ha => (Found.Pnp339.ct_eval a E rho ha).symm) done acc hf,
    ctl_snoc E rho done acc hl⟩

/-- The rank drops along every child, and the invariant is kept. -/
theorem rank_drop2 (k fuel : Nat) (D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M H K : Nat)
    (OK : Nat -> Bool -> LC -> Nat -> Prop) (hB : Bnd2 M H K OK) :
    forall x, InvF K OK x -> lfO x = false ->
      AllK (fun y => InvF K OK y /\ rkO M fuel H y < rkO M fuel H x) (kidsO k fuel D ch x)
  | .lvl 0 _ _ _, _, e => by cases e
  | .lvl (t + 1) b f n, hx, _ => by
    have ⟨h1, _, _⟩ := hB t b f n hx
    intro y hy
    have hy' : y ∈ (Found.Pnp439.BL (D n)).map
      (fun bs => ON.sq t b f n (lvD (pre (t + 1) b f)) [] (get (fill (ch t b f n) bs))) := hy
    have ⟨bs, ey⟩ := mem_map' _ _ y hy'
    rw [ey]
    exact ⟨⟨hx, [], rfl, True.intro, True.intro⟩, lt_lvl t (QQ M fuel H) (PP fuel H) _ M h1 rfl⟩
  | .sq t b f n [] acc rho, hx, _ => by
    intro y hy
    rw [mem1 _ _ hy]
    have ⟨done, he, hf, hl⟩ := hx.2
    rw [app_nil'] at he
    rw [he] at hf hl
    exact ⟨(hB t b f n hx.1).2.2 acc rho hf hl, lt_pn0 _ _⟩
  | .sq t b f n (E :: Es) acc rho, hx, _ => by
    intro y hy
    rw [mem1 _ _ hy]
    exact ⟨hx, lt_sq1 (t * QQ M fuel H) Es.length (PP fuel H) fuel H rfl⟩
  | .pn t b f n E Es acc 0 rho, hx, _ => by
    intro y hy
    rw [mem1 _ _ hy]
    have ⟨done, he, hf, hl⟩ := hx.2
    have hE := ((hB t b f n hx.1).2.1 E (by rw [← he]; exact mem_mid E Es done)).2
    exact ⟨⟨hx.1, fit_step K t b f E Es done acc rho he hf hE hl⟩, lt_pn0 _ _⟩
  | .pn t b f n E Es acc (u + 1) rho, hx, _ => by
    intro y hy
    have hy' : y ∈ (match Nat.ble (ht (ct E rho)) k with
      | true => [ON.sq t b f n Es (acc ++ [ct E rho]) rho]
      | false => [ON.ts t b f n E Es acc u (full (fsts (lpath (ct E rho)))) rho]) := hy
    have ⟨done, he, hf, hl⟩ := hx.2
    have hE := (hB t b f n hx.1).2.1 E (by rw [← he]; exact mem_mid E Es done)
    cases e : Nat.ble (ht (ct E rho)) k with
    | true =>
      rw [e] at hy'
      rw [mem1 _ _ hy']
      exact ⟨⟨hx.1, fit_step K t b f E Es done acc rho he hf hE.2 hl⟩, lt_pn0 _ _⟩
    | false =>
      rw [e] at hy'
      rw [mem1 _ _ hy']
      exact ⟨hx, lt_pnf _ u H _ (hE.1 rho)⟩
  | .ts t b f n E Es acc u (.leaf c) rho, hx, _ => by
    intro y hy
    rw [mem1 _ _ hy]
    exact ⟨hx, lt_tsl _ _⟩
  | .ts t b f n E Es acc u (.node w l r) rho, hx, _ => by
    intro y hy
    have hy' : y ∈ (match rho w with
      | some true => [ON.ts t b f n E Es acc u r rho]
      | some false => [ON.ts t b f n E Es acc u l rho]
      | none => [ON.ts t b f n E Es acc u l (upd rho w false), ON.ts t b f n E Es acc u r (upd rho w true)]) := hy
    cases e : rho w with
    | none =>
      rw [e] at hy'
      have ⟨done, he, hf, hl⟩ := hx.2
      cases mem2 _ _ _ hy' with
      | inl h =>
        rw [h]
        exact ⟨⟨hx.1, done, he, fit_mono K rho _ (ext_upd rho w false e) done acc hf, hl⟩, lt_tsn _ _ _ (ht_l w l r)⟩
      | inr h =>
        rw [h]
        exact ⟨⟨hx.1, done, he, fit_mono K rho _ (ext_upd rho w true e) done acc hf, hl⟩, lt_tsn _ _ _ (ht_r w l r)⟩
    | some c =>
      cases c with
      | true =>
        rw [e] at hy'
        rw [mem1 _ _ hy']
        exact ⟨hx, lt_tsn _ _ _ (ht_r w l r)⟩
      | false =>
        rw [e] at hy'
        rw [mem1 _ _ hy']
        exact ⟨hx, lt_tsn _ _ _ (ht_l w l r)⟩

/-- The fuel t Q + 1 reaches every leaf below an OK level call. -/
theorem fin_cnt2 (k fuel : Nat) (D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M H K : Nat)
    (OK : Nat -> Bool -> LC -> Nat -> Prop) (hB : Bnd2 M H K OK) (t : Nat) (b : Bool) (f : LC) (n : Nat)
    (h : OK t b f n) : FinT lfO (kidsO k fuel D ch) (t * QQ M fuel H + 1) (.lvl t b f n) :=
  fin_rank_le lfO (kidsO k fuel D ch) (InvF K OK) (rkO M fuel H) (rank_drop2 k fuel D ch M H K OK hB)
    (.lvl t b f n) h _ (Nat.le_refl _)

end Found.Pnp645

#print axioms Found.Pnp645.ctl_snoc
#print axioms Found.Pnp645.mem_mid
#print axioms Found.Pnp645.mem_tl
#print axioms Found.Pnp645.snoc_mid
#print axioms Found.Pnp645.fit_step
#print axioms Found.Pnp645.rank_drop2
#print axioms Found.Pnp645.fin_cnt2

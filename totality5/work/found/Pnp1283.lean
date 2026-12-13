/-
  T330 piece 1283. found/Pnp1283 -- the checks through consistent lists (route (a)-2, step (viii),
  part (b), PNP_MAP note 91 progress 35, abstract form: when every witness list of a block below
  N + 1 has at most M members, a check Q of every block j <= N on its recomputed value and the
  recomputed values of its predecessors holds exactly when Q holds on the value and predecessor
  values read through every consistent list covering j with at most B members, B >= |pr j| M
  (chk_iff). The covering list for the hard direction is the concatenation of the cone lists of the
  predecessors of j off J (covL), closed under predecessors off J (covL_closed) and short (covL_len)
  because a cone list longer than M would give a long witness (cone_le)).

  valW, catL, covL; mem_appL, mem_appR, cone_off, cone_closed, catL_closed, catL_mem, catL_len,
  len_mkW, cone_le, valW_eq, look_eq, chk_iff.
    * valW, covL; covL_closed, cone_le, valW_eq, chk_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1282

namespace Found.Pnp1283

open Found.Pnp690 (look look_congr)
open Found.Pnp716 (compJ)
open Found.Pnp755 (compJ_eq uJ)
open Found.Pnp1279 (lk vw Cons CovW mkW Closed cons_sound cons_look lk_map cons_closed)
open Found.Pnp1280 (Need)
open Found.Pnp1281 (coneL cone_need need_cone)
open Found.Pnp1282 (Up Inc cone_wit)

/-- The value of block j read through w. -/
def valW {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (w : List (Prod Nat α)) (j : Nat) : α :=
  match J j with
  | true => g j
  | false => F j (look (vw d J g w) (pr j))

def catL (pr : Nat -> List Nat) (J : Nat -> Bool) : List Nat -> List Nat
  | [] => []
  | u :: us => (match J u with | true => [] | false => coneL pr J u) ++ catL pr J us

/-- The cone lists of the predecessors of j off J. -/
def covL (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : List Nat := catL pr J (pr j)

theorem mem_appL {x : Nat} : forall (A B : List Nat), x ∈ A -> x ∈ A ++ B
  | [], _, h => nomatch h
  | _ :: A, B, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_appL A B h')

theorem mem_appR {x : Nat} : forall (A B : List Nat), x ∈ B -> x ∈ A ++ B
  | [], _, h => h
  | _ :: A, B, h => List.Mem.tail _ (mem_appR A B h)

theorem cone_off (pr : Nat -> List Nat) (J : Nat -> Bool) (u : Nat) (hu : J u = false) (x : Nat)
    (h : Need pr J u x) : J x = false := by
  cases h with
  | root => exact hu
  | step _ _ _ _ _ hJx => exact hJx

theorem cone_closed (pr : Nat -> List Nat) (J : Nat -> Bool) (hpr : forall j i, i ∈ pr j -> i < j) (u : Nat)
    (hu : J u = false) : Closed pr J (coneL pr J u) := by
  intro x hx
  have hN : Need pr J u x := cone_need pr J u _ [] (fun _ h => nomatch h) x hx
  have hJx := cone_off pr J u hu x hN
  exact ⟨hJx, fun y hy hJy => need_cone pr J u hpr y (Need.step x y hN hJx hy hJy)⟩

theorem catL_closed (pr : Nat -> List Nat) (J : Nat -> Bool) (hpr : forall j i, i ∈ pr j -> i < j) :
    forall us : List Nat, Closed pr J (catL pr J us)
  | [] => fun _ hx => nomatch hx
  | u :: us => by
    intro x hx
    cases Found.Pnp741.mem_app' _ _ hx with
    | inl q =>
      cases hJ : J u with
      | true => rw [hJ] at q; exact nomatch q
      | false =>
        rw [hJ] at q
        have c := cone_closed pr J hpr u hJ x q
        exact ⟨c.1, fun y hy hJy => mem_appL _ _ (by rw [hJ]; exact c.2 y hy hJy)⟩
    | inr q =>
      have c := catL_closed pr J hpr us x q
      exact ⟨c.1, fun y hy hJy => mem_appR _ _ (c.2 y hy hJy)⟩

theorem catL_mem (pr : Nat -> List Nat) (J : Nat -> Bool) (hpr : forall j i, i ∈ pr j -> i < j) (u : Nat)
    (hu : J u = false) : forall us : List Nat, u ∈ us -> u ∈ catL pr J us
  | [], h => nomatch h
  | v :: us, h => by
    cases h with
    | head =>
      refine mem_appL _ _ ?_
      rw [hu]
      exact need_cone pr J u hpr u Need.root
    | tail _ h' => exact mem_appR _ _ (catL_mem pr J hpr u hu us h')

theorem catL_len (pr : Nat -> List Nat) (J : Nat -> Bool) (M : Nat) :
    forall us : List Nat, (forall u, u ∈ us -> J u = false -> (coneL pr J u).length <= M) ->
      (catL pr J us).length <= us.length * M
  | [], _ => Nat.zero_le _
  | u :: us, h => by
    show ((match J u with | true => [] | false => coneL pr J u) ++ catL pr J us).length <= (us.length + 1) * M
    rw [Found.Pnp668.len_app, Nat.succ_mul, Nat.add_comm (us.length * M) M]
    refine Nat.add_le_add ?_ (catL_len pr J M us (fun v hv hJv => h v (List.Mem.tail _ hv) hJv))
    cases hJ : J u with
    | true => exact Nat.zero_le _
    | false => exact h u (List.Mem.head _) hJ

theorem len_mkW {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α) :
    forall L : List Nat, (mkW d pr F J g L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_mkW d pr F J g L)

/-- Bounded witnesses bound the cone list. -/
theorem cone_le (pr : Nat -> List Nat) (J : Nat -> Bool) (u M : Nat)
    (hM : forall l, Up pr J u l -> Inc l -> l.length <= M) : (coneL pr J u).length <= M := by
  cases Nat.lt_or_ge M (coneL pr J u).length with
  | inl hl =>
    obtain ⟨l, hu, hi, hlen⟩ := cone_wit pr J u M hl
    have k := hM l hu hi
    rw [hlen] at k
    exact absurd k (Nat.not_succ_le_self M)
  | inr hg => exact hg

theorem valW_eq {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (w : List (Prod Nat α)) (hc : Cons d pr F J g w) (j : Nat)
    (hcov : CovW pr J w j) : valW d pr F J g w j = uJ d pr F J g j := by
  show (match J j with | true => g j | false => F j (look (vw d J g w) (pr j))) =
    (match J j with | true => g j | false => F j (look (compJ d pr F J g j) (pr j)))
  rw [cons_look d pr F J g hpr w hc j hcov j (Nat.le_refl j)]

theorem look_eq {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (w : List (Prod Nat α)) (hc : Cons d pr F J g w) (j : Nat)
    (hcov : CovW pr J w j) : look (vw d J g w) (pr j) = look (uJ d pr F J g) (pr j) := by
  rw [cons_look d pr F J g hpr w hc j hcov j (Nat.le_refl j)]
  exact look_congr _ _ (pr j) (fun u hu =>
    compJ_eq d pr F J g hpr j (u + 1) u (hpr j u hu) (Nat.lt_succ_self u))

/-- The checks on recomputed values hold exactly when they hold through every short consistent
    covering list, once every witness list below N + 1 is short. -/
theorem chk_iff {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (hpr : forall j i, i ∈ pr j -> i < j) (N M B : Nat) (hB : forall j, (pr j).length * M <= B)
    (hM : forall j, j < N + 1 -> forall l, Up pr J j l -> Inc l -> l.length <= M)
    (Q : Nat -> α -> List α -> Prop) :
    (forall j, j < N + 1 -> Q j (uJ d pr F J g j) (look (uJ d pr F J g) (pr j))) <->
      (forall j, j < N + 1 -> forall w, w.length <= B -> Cons d pr F J g w -> CovW pr J w j ->
        Q j (valW d pr F J g w j) (look (vw d J g w) (pr j))) := by
  refine Iff.intro (fun h j hj w _ hc hcov => ?_) (fun h j hj => ?_)
  · rw [valW_eq d pr F J g hpr w hc j hcov, look_eq d pr F J g hpr w hc j hcov]
    exact h j hj
  · let w := mkW d pr F J g (covL pr J j)
    have hc : Cons d pr F J g w := cons_closed d pr F J g hpr (covL pr J j) (catL_closed pr J hpr (pr j))
    have hcov : CovW pr J w j := fun u hu hJu =>
      ⟨_, lk_map d pr F J g (covL pr J j) u (catL_mem pr J hpr u hJu (pr j) hu)⟩
    have hlen : w.length <= B := by
      show (mkW d pr F J g (covL pr J j)).length <= B
      rw [len_mkW]
      refine Nat.le_trans (catL_len pr J M (pr j) (fun u hu _ => ?_)) (hB j)
      exact cone_le pr J u M (hM u (Nat.lt_trans (hpr j u hu) hj))
    have q := h j hj w hlen hc hcov
    rw [valW_eq d pr F J g hpr w hc j hcov, look_eq d pr F J g hpr w hc j hcov] at q
    exact q

end Found.Pnp1283

#print axioms Found.Pnp1283.mem_appL
#print axioms Found.Pnp1283.mem_appR
#print axioms Found.Pnp1283.cone_off
#print axioms Found.Pnp1283.cone_closed
#print axioms Found.Pnp1283.catL_closed
#print axioms Found.Pnp1283.catL_mem
#print axioms Found.Pnp1283.catL_len
#print axioms Found.Pnp1283.len_mkW
#print axioms Found.Pnp1283.cone_le
#print axioms Found.Pnp1283.valW_eq
#print axioms Found.Pnp1283.look_eq
#print axioms Found.Pnp1283.chk_iff

/-
  T330 piece 414. found/Pnp414 -- the last layer: bounded-depth circuits that survive the depth
  induction do not compute parity (route W: fifty-sixth piece).

  A circuit f is sensitive on n variables (SensC n f) when flipping any one of the variables
  0 .. n - 1 flips its value; parity of the first n bits is (par_sens). Sensitivity passes through
  one restriction step (sens_tr): flipping the j-th star of v flips exactly one variable below
  |v| of extV v b (ext_flip). Hence the depth induction of Pnp413 keeps it (layersS). A DNF whose
  terms are consistent and of width below n is not sensitive on n variables: a satisfying
  assignment of one term stays satisfying when a variable outside the term is flipped
  (dnf_not_sens, miss); the same for a CNF through its negation (last_not_sens). So a layered
  circuit that computes parity of n bits admits no parameter list ps with
  wEnd w ps < nEnd n ps (ac0_parity).
    * SensC, mem_del, miss, len_vs, posL_mem, posL_surj, freesK_lt, ext_flip, sens_tr, layersS,
      dnf_not_sens, last_not_sens, par_sens, ac0_parity.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp413
import found.Pnp217
import found.Pnp378

namespace Found.Pnp414

open Found.Pnp337 (Term DNF evalTerm evalDNF negD)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst cst_true trueL)
open Found.Pnp344 (updL)
open Found.Pnp329 (ext)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp389 (Agr term_congr evC_congr)
open Found.Pnp393 (freesK posL extV optD selN freesK_len freesK_dist freesK_mem mem_freesK posL_lt
  posL_inj beq_self')
open Found.Pnp412 (G layer)
open Found.Pnp413 (Ok nEnd wEnd LW)
open Found.Pnp216 (upd del len_del cnt_of_mem)
open Found.Pnp215 (cntL)
open Found.Pnp217 (parN parN_flip)
open Found.Pnp378 (eval_negC)

/-- Flipping any one of the variables below n flips the value of f. -/
def SensC (n : Nat) (f : LC) : Prop :=
  forall (a : Nat -> Bool) (j : Nat), j < n -> evC (upd a j (!(a j))) f = !(evC a f)

theorem beq_t (a b : Nat) (h : Nat.beq a b = true) : a = b := Found.Pnp115.beq_eq a b h
theorem beq_f (a b : Nat) (h : Not (a = b)) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (beq_t a b e) h

theorem mem_del (i x : Nat) : forall V : List Nat, x ∈ V -> Nat.beq x i = false -> x ∈ del i V
  | [], h, _ => nomatch h
  | y :: V, h, hb => by
    cases h with
    | head =>
      show x ∈ cond (Nat.beq x i) (del i V) (x :: del i V)
      rw [hb]
      exact List.Mem.head _
    | tail _ h' =>
      show x ∈ cond (Nat.beq y i) (del i V) (y :: del i V)
      cases Nat.beq y i with
      | true => exact mem_del i x V h' hb
      | false => exact List.Mem.tail _ (mem_del i x V h' hb)

/-- A list shorter than n misses a number below n. -/
theorem miss : forall (n : Nat) (l : List Nat), l.length < n ->
    Exists fun j => j < n /\ forall x, x ∈ l -> Not (x = j)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, l, h => by
    cases hc : cntL n l with
    | zero =>
      refine ⟨n, Nat.lt_succ_self n, fun x hx e => ?_⟩
      have h1 := cnt_of_mem n l (e ▸ hx)
      rw [hc] at h1
      exact Nat.not_succ_le_zero 0 h1
    | succ c =>
      have hl := len_del n l
      rw [hc] at hl
      have h2 : (del n l).length < n := by
        have h3 : (del n l).length + (c + 1) < n + 1 := hl ▸ h
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ c))
          (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_succ _ c).symm) h3))
      have ⟨j, hj, hm⟩ := miss n (del n l) h2
      refine ⟨j, Nat.lt_trans hj (Nat.lt_succ_self n), fun x hx e => ?_⟩
      cases hb : Nat.beq x n with
      | true =>
        have e2 : x = n := beq_t x n hb
        rw [e2] at e
        rw [e] at hj
        exact Nat.lt_irrefl j hj
      | false => exact hm x (mem_del n x l hx hb) e

theorem len_vs : forall t : Term, (vs t).length = t.length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (len_vs t)

theorem posL_mem : forall (F : List Nat) (u : Nat), posL F u < F.length -> u ∈ F
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: F, u, h => by
    cases hb : Nat.beq x u with
    | true =>
      rw [← beq_t x u hb]
      exact List.Mem.head _
    | false =>
      have h1 : posL F u + 1 < F.length + 1 := by
        have h2 : selN (Nat.beq x u) 0 (posL F u + 1) < F.length + 1 := h
        rw [hb] at h2
        exact h2
      exact List.Mem.tail _ (posL_mem F u (Nat.lt_of_succ_lt_succ h1))

theorem posL_surj : forall (F : List Nat), Found.Pnp123.Dist F -> forall j, j < F.length ->
    Exists fun u => u ∈ F /\ posL F u = j
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, _, 0, _ => ⟨x, List.Mem.head _, by
      show selN (Nat.beq x x) 0 _ = 0
      rw [beq_self' x]
      rfl⟩
  | x :: F, hd, j + 1, h => by
    have ⟨u, hu, e⟩ := posL_surj F hd.2 j (Nat.lt_of_succ_lt_succ h)
    refine ⟨u, List.Mem.tail _ hu, ?_⟩
    show selN (Nat.beq x u) 0 (posL F u + 1) = j + 1
    rw [beq_f x u (hd.1 u hu), e]
    rfl

theorem freesK_lt : forall (k : Nat) (v : List (Option Bool)) (u : Nat), u ∈ freesK k v -> u < k + v.length
  | _, [], _, h => nomatch h
  | k, none :: v, u, h => by
    cases h with
    | head => exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    | tail _ h' =>
      have h1 := freesK_lt (k + 1) v u h'
      rw [Nat.add_assoc, Nat.add_comm 1] at h1
      exact h1
  | k, some _ :: v, u, h => by
    have h1 := freesK_lt (k + 1) v u h
    rw [Nat.add_assoc, Nat.add_comm 1] at h1
    exact h1

/-- Flipping the j-th star of v flips exactly one variable u below |v| of extV v b. -/
theorem ext_flip (v : List (Option Bool)) (b : Nat -> Bool) (j : Nat) (hj : j < stars v) :
    Exists fun u => u < v.length /\ forall x,
      extV v (upd b j (!(b j))) x = upd (extV v b) u (!(extV v b u)) x := by
  have hF : j < (freesK 0 v).length := by rw [freesK_len]; exact hj
  have ⟨u, hu, ep⟩ := posL_surj (freesK 0 v) (freesK_dist 0 v) j hF
  have hlt : u < v.length := by
    have h1 := freesK_lt 0 v u hu
    rw [Nat.zero_add] at h1
    exact h1
  have hgu : get v u = none := by
    have ⟨i, ei, gi⟩ := mem_freesK 0 v u hu
    rw [ei, Nat.zero_add]
    exact gi
  have hbu : extV v b u = b j := by
    show optD (get v u) (b (posL (freesK 0 v) u)) = b j
    rw [hgu, ep]
    rfl
  refine ⟨u, hlt, fun x => ?_⟩
  show optD (get v x) (upd b j (!(b j)) (posL (freesK 0 v) x)) =
    cond (Nat.beq x u) (!(extV v b u)) (optD (get v x) (b (posL (freesK 0 v) x)))
  rw [hbu]
  cases hg : get v x with
  | some c =>
    have hne : Nat.beq x u = false := beq_f x u (fun e => by
      rw [e, hgu] at hg
      cases hg)
    rw [hne]
    rfl
  | none =>
    show cond (Nat.beq (posL (freesK 0 v) x) j) (!(b j)) (b (posL (freesK 0 v) x)) =
      cond (Nat.beq x u) (!(b j)) (b (posL (freesK 0 v) x))
    cases hb : Nat.beq x u with
    | true =>
      have e : x = u := beq_t x u hb
      rw [e, ep, beq_self' j]
    | false =>
      have hne : Nat.beq (posL (freesK 0 v) x) j = false := beq_f _ j (fun e => by
        have hx : x ∈ freesK 0 v := posL_mem _ x (by rw [e]; exact hF)
        have e2 : x = u := posL_inj _ x u hx hu (e.trans ep.symm)
        rw [e2, beq_self' u] at hb
        exact Bool.noConfusion hb)
      rw [hne]

/-- Sensitivity passes through one restriction step. -/
theorem sens_tr (v : List (Option Bool)) (f g : LC) (N : Nat) (hN : v.length = N) (hs : SensC N f)
    (hev : forall b, evC b g = evC (extV v b) f) : SensC (stars v) g := by
  intro a j hj
  have ⟨u, hu, hx⟩ := ext_flip v a j hj
  rw [hev, hev]
  have e1 : evC (extV v (upd a j (!(a j)))) f = evC (upd (extV v a) u (!(extV v a u))) f :=
    evC_congr _ _ f (fun _ _ _ _ x _ => hx x)
  rw [e1]
  exact hs (extV v a) u (hN ▸ hu)

/-- The depth induction keeps sensitivity. -/
theorem layersS (L : Nat) (t : Nat) (bb : Bool) : forall (ps : List (Nat × Nat × Nat)) (n w : Nat) (f : LC),
    Lay (t + ps.length) bb f -> AllT (LW n w) f -> (lvD f).length <= L -> Ok L n w ps -> SensC n f ->
    Exists fun g : LC => Lay t bb g /\ AllT (LW (nEnd n ps) (wEnd w ps)) g /\ SensC (nEnd n ps) g
  | [], _, _, f, hl, hP, _, _, hs => ⟨f, hl, hP, hs⟩
  | (k, w', d) :: ps, n, w, f, hl, hP, hL, hO, hs => by
    have hn : n = k + (w' + 1) + d := hO.1
    have hsm : L * (8 * w * (k + (w' + 1))) ^ (w' + 1) < d ^ (w' + 1) := hO.2.1
    have hok : Ok L (k + (w' + 1)) w' ps := hO.2.2
    have hP' : AllT (fun u => Cst u /\ Found.Pnp391.InS (fun x => x < k + (w' + 1) + d) u /\ u.length <= w) f := by
      rw [← hn]; exact hP
    have hsmall : (lvD f).length * (8 * w * (k + (w' + 1))) ^ (w' + 1) < d ^ (w' + 1) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hL) hsm
    have ⟨v, hv, hst, hlay, hLP, hlv, hev⟩ := layer f (t + ps.length) bb k (w' + 1) d w hl hP' hsmall
    have hP2 : AllT (LW (k + (w' + 1)) w') (G v f) := fun D hD u hu =>
      ⟨(hLP D hD u hu).1, (hLP D hD u hu).2.1, Nat.le_of_lt_succ (hLP D hD u hu).2.2⟩
    have hs2 : SensC (k + (w' + 1)) (G v f) := by
      rw [← hst]; exact sens_tr v f (G v f) n (hv.trans hn.symm) hs hev
    exact layersS L t bb ps (k + (w' + 1)) w' (G v f) hlay hP2 (Nat.le_trans hlv hL) hok hs2

/-- A DNF of consistent terms of width below n is not sensitive on n variables. -/
theorem dnf_not_sens (n : Nat) (hn : 0 < n) : forall D : DNF,
    (forall u, u ∈ D -> Cst u /\ u.length < n) ->
    (forall (a : Nat -> Bool) (j : Nat), j < n -> evalDNF (upd a j (!(a j))) D = !(evalDNF a D)) -> False
  | [], _, hs => by
    have e : false = true := hs (fun _ => false) 0 hn
    exact Bool.noConfusion e
  | u :: D, hD, hs => by
    have ⟨hc, hw⟩ := hD u (List.Mem.head _)
    have ⟨j, hj, hm⟩ := miss n (vs u) (by rw [len_vs]; exact hw)
    let a : Nat -> Bool := ext (updL (fun _ => none) (trueL u))
    have ha : evalTerm a u = true := cst_true u hc _
    have ha' : evalTerm (upd a j (!(a j))) u = true := by
      rw [term_congr (upd a j (!(a j))) a u (fun x hx => by
        show cond (Nat.beq x j) (!(a j)) (a x) = a x
        rw [beq_f x j (hm x hx)]
        rfl)]
      exact ha
    have e : (evalTerm (upd a j (!(a j))) u || evalDNF (upd a j (!(a j))) D) =
        !(evalTerm a u || evalDNF a D) := hs a j hj
    rw [ha, ha'] at e
    exact Bool.noConfusion e

/-- A last-level circuit (a DNF or a CNF) of consistent leaf terms of width at most w < n is not
  sensitive on n variables. -/
theorem last_not_sens (bb : Bool) (g : LC) (n w : Nat) (hl : Lay 0 bb g) (hP : AllT (LW n w) g)
    (hw : w < n) (hs : SensC n g) : False := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le w) hw
  cases bb with
  | true =>
    have ⟨D, eD⟩ := hl
    rw [eD] at hP hs
    exact dnf_not_sens n hn D (fun u hu => ⟨(hP D (List.Mem.head _) u hu).1,
      Nat.lt_of_le_of_lt (hP D (List.Mem.head _) u hu).2.2 hw⟩) hs
  | false =>
    have ⟨C, eC⟩ := hl
    rw [eC] at hP hs
    refine dnf_not_sens n hn (negD C) (fun u hu => ⟨(hP (negD C) (List.Mem.head _) u hu).1,
      Nat.lt_of_le_of_lt (hP (negD C) (List.Mem.head _) u hu).2.2 hw⟩) (fun a j hj => ?_)
    rw [eval_negC, eval_negC]
    exact congrArg (fun x => !x) (hs a j hj)

/-- Parity of the first n bits is sensitive on n variables. -/
theorem par_sens (n : Nat) (f : LC) (hf : forall a, evC a f = parN a n) : SensC n f := by
  intro a j hj
  rw [hf, hf]
  exact parN_flip a n j hj

/-- No layered circuit computes parity of n bits when the depth induction applies with a final
  leaf width below the final number of variables. -/
theorem ac0_parity (L : Nat) (bb : Bool) (ps : List (Nat × Nat × Nat)) (n w : Nat) (f : LC)
    (hl : Lay ps.length bb f) (hP : AllT (LW n w) f) (hL : (lvD f).length <= L) (hO : Ok L n w ps)
    (hw : wEnd w ps < nEnd n ps) (hf : forall a, evC a f = parN a n) : False := by
  have hl' : Lay (0 + ps.length) bb f := by rw [Nat.zero_add]; exact hl
  have ⟨g, hg, hPg, hsg⟩ := layersS L 0 bb ps n w f hl' hP hL hO (par_sens n f hf)
  exact last_not_sens bb g _ _ hg hPg hw hsg

end Found.Pnp414

#print axioms Found.Pnp414.mem_del
#print axioms Found.Pnp414.miss
#print axioms Found.Pnp414.len_vs
#print axioms Found.Pnp414.posL_mem
#print axioms Found.Pnp414.posL_surj
#print axioms Found.Pnp414.freesK_lt
#print axioms Found.Pnp414.ext_flip
#print axioms Found.Pnp414.sens_tr
#print axioms Found.Pnp414.layersS
#print axioms Found.Pnp414.dnf_not_sens
#print axioms Found.Pnp414.last_not_sens
#print axioms Found.Pnp414.par_sens
#print axioms Found.Pnp414.ac0_parity
#print axioms Found.Pnp414.beq_t
#print axioms Found.Pnp414.beq_f

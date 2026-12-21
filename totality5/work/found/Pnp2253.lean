/-
  T330 piece 2253. found/Pnp2253 -- self-corrected reading of a point-value oracle through a low-degree
  polynomial (gap reduction, window 5 side).

  To read a polynomial P (DegLe d, L variables) at q through an oracle O, pick h and read O at the points
  q + t h of the line, t in ts (|ts| = L (d + 1) + 1 distinct nonzero elements); interpolate and evaluate at
  0 (scr). On the line P is a polynomial of degree at most L (d + 1) in t (polyIn_line, Pnp2244 per_compM with
  one variable), so if O agrees with P at the line points, scr returns P q exactly (sc_ok). For t nonzero the
  point q + t h is uniform in h (Pnp2252), so the number of h at which scr is wrong is at most
  |ts| times the number of points where O differs from P (sc_count), for every q.
    * lineF, lineF_map, len_lineF, allP_lineF, affL_zero, polyIn_line, scr, map_congr', sc_ok, anyB, anyB_false, cnt_anyB,
      tsum_sumN, sumN_mono_mem, sc_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2252

namespace Found.Pnp2253

set_option autoImplicit false

open DetChain
open LibPoly (ev Dist)
open Found.Pnp2228 (sumN cnt PwNe sumN_congr cnt_le)
open Found.Pnp2229 (sumN_const)
open Found.Pnp2233 (PolyIn PerVar polyIn_const polyIn_var polyIn_add polyIn_mul polyIn_congr)
open Found.Pnp2234 (AllP)
open Found.Pnp2237 (interp)
open Found.Pnp2238 (interp_eq)
open Found.Pnp2239 (tsum tsum_mono_len tsum_add tsum_const)
open Found.Pnp2244 (MP evM DegLe per_compM)
open Found.Pnp2252 (Complete eqR eqR_t eqR_refl affL tsum_aff)

variable {R : Type} (K : CRing R)

/-- The coordinate functions of the line through q in direction h, in the line variable. -/
def lineF : List R -> List R -> List (List R -> R)
  | _, [] => []
  | [], h :: hs => (fun x => K.add K.zero (K.mul (x.headD K.zero) h)) :: lineF [] hs
  | b :: bs, h :: hs => (fun x => K.add b (K.mul (x.headD K.zero) h)) :: lineF bs hs

theorem lineF_map (X : R) : forall q h : List R, (lineF K q h).map (fun g => g [X]) = affL K X q h
  | q, [] => by cases q <;> rfl
  | [], _ :: hs => congrArg (List.cons _) (lineF_map X [] hs)
  | _ :: bs, _ :: hs => congrArg (List.cons _) (lineF_map X bs hs)

theorem len_lineF : forall q h : List R, (lineF K q h).length = h.length
  | q, [] => by cases q <;> rfl
  | [], _ :: hs => congrArg Nat.succ (len_lineF [] hs)
  | _ :: bs, _ :: hs => congrArg Nat.succ (len_lineF bs hs)

theorem allP_lineF : forall q h : List R, AllP (PerVar K 1 1) (lineF K q h)
  | q, [] => by cases q <;> exact True.intro
  | [], h :: hs => And.intro
      (And.intro (fun _ => polyIn_add K 1 _ _ (polyIn_const K 1 K.zero)
        (polyIn_mul K 1 0 _ _ (polyIn_var K 0) (polyIn_const K 0 h))) (fun _ => True.intro))
      (allP_lineF [] hs)
  | b :: bs, h :: hs => And.intro
      (And.intro (fun _ => polyIn_add K 1 _ _ (polyIn_const K 1 b)
        (polyIn_mul K 1 0 _ _ (polyIn_var K 0) (polyIn_const K 0 h))) (fun _ => True.intro))
      (allP_lineF bs hs)

theorem affL_zero : forall q h : List R, q.length = h.length -> affL K K.zero q h = q
  | [], [], _ => rfl
  | [], _ :: _, e => Nat.noConfusion e
  | _ :: _, [], e => Nat.noConfusion e
  | b :: bs, _ :: hs, e => by
    show K.add b (K.mul K.zero _) :: affL K K.zero bs hs = b :: bs
    rw [affL_zero bs hs (Nat.succ.inj e), zero_mul' K, add_zero' K]

/-- On a line, P is a polynomial of degree at most L (d + 1) in the line variable. -/
theorem polyIn_line (d L : Nat) (P : MP R L) (hP : DegLe (R := R) d L P) (q h : List R) (hh : h.length = L) :
    PolyIn K (L * (d + 1)) (fun X => evM K L P (affL K X q h)) :=
  polyIn_congr K _ _ _ (fun X => by show evM K L P ((lineF K q h).map (fun g => g [X])) = _; rw [lineF_map])
    ((per_compM K d 1 L P (lineF K q h) hP (allP_lineF K q h) (by rw [len_lineF]; exact hh)).1 [])

/-- The self-corrected reading. -/
def scr (inv : R -> R) (O : List R -> R) (q h ts : List R) : R :=
  ev K (interp K inv (ts.map (fun t => (t, O (affL K t q h))))) K.zero

theorem map_congr' {α β : Type} (f g : α -> β) : forall l : List α, (forall x, x ∈ l -> f x = g x) -> l.map f = l.map g
  | [], _ => rfl
  | x :: l, h => by
    show f x :: l.map f = g x :: l.map g
    rw [h x (List.Mem.head l), map_congr' f g l (fun y hy => h y (List.Mem.tail x hy))]

theorem sc_ok (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one) (d L : Nat) (P : MP R L) (hP : DegLe (R := R) d L P)
    (O : List R -> R) (q h ts : List R) (hh : h.length = L) (hq : q.length = L) (hd : Dist ts) (hl : ts.length = L * (d + 1) + 1)
    (hO : forall t, t ∈ ts -> O (affL K t q h) = evM K L P (affL K t q h)) :
    scr K inv O q h ts = evM K L P q := by
  unfold scr
  rw [map_congr' (fun t => (t, O (affL K t q h))) (fun t => (t, evM K L P (affL K t q h))) ts
    (fun t ht => by rw [hO t ht]),
    interp_eq K hK h10 inv hinv _ ts hd hl _ (polyIn_line K d L P hP q h hh), affL_zero K q h (by rw [hq, hh])]

/-- Some element of ts satisfies g. -/
def anyB (ts : List R) (g : R -> Bool) : Bool :=
  match ts with
  | [] => false
  | t :: ts => g t || anyB ts g

theorem anyB_false (g : R -> Bool) : forall ts : List R, anyB ts g = false -> forall t, t ∈ ts -> g t = false
  | [], _, _, ht => nomatch ht
  | t :: ts, h, x, hx => by
    have h' : (g t || anyB ts g) = false := h
    cases hg : g t with
    | true => rw [hg] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hg] at h'
      cases hx with
      | head => exact hg
      | tail _ m => exact anyB_false g ts h' x m

theorem cnt_anyB (g : R -> Bool) : forall ts : List R, cnt (anyB ts g) <= sumN (fun t => cnt (g t)) ts
  | [] => Nat.le_refl 0
  | t :: ts => by
    show cnt (g t || anyB ts g) <= cnt (g t) + sumN (fun t => cnt (g t)) ts
    cases g t with
    | true => exact Nat.le_add_right 1 _
    | false =>
      show cnt (anyB ts g) <= 0 + sumN (fun t => cnt (g t)) ts
      rw [Nat.zero_add]
      exact cnt_anyB g ts

theorem tsum_sumN (els : List R) (m : Nat) (G : R -> List R -> Nat) : forall ts : List R,
    tsum els m (fun x => sumN (fun t => G t x) ts) = sumN (fun t => tsum els m (G t)) ts
  | [] => by
    show tsum els m (fun _ => 0) = 0
    rw [tsum_const, Nat.mul_zero]
  | t :: ts => by
    show tsum els m (fun x => G t x + sumN (fun t => G t x) ts) = tsum els m (G t) + sumN (fun t => tsum els m (G t)) ts
    rw [tsum_add, tsum_sumN els m G ts]

theorem sumN_mono_mem (f g : R -> Nat) : forall l : List R, (forall x, x ∈ l -> f x <= g x) -> sumN f l <= sumN g l
  | [], _ => Nat.le_refl 0
  | x :: l, h => Nat.add_le_add (h x (List.Mem.head l)) (sumN_mono_mem f g l (fun y hy => h y (List.Mem.tail x hy)))

/-- The self-corrected reading is wrong for at most |ts| times the number of bad points. -/
theorem sc_count (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero) (els : List R) (hc : Complete els) (hp : PwNe els)
    (d L : Nat) (P : MP R L) (hP : DegLe (R := R) d L P) (O : List R -> R) (q ts : List R) (hq : q.length = L)
    (hd : Dist ts) (hl : ts.length = L * (d + 1) + 1) (hts : forall t, t ∈ ts -> K.mul (inv t) t = K.one) :
    tsum els L (fun h => cnt (!(eqR K deq (scr K inv O q h ts) (evM K L P q)))) <=
      ts.length * tsum els L (fun x => cnt (!(eqR K deq (O x) (evM K L P x)))) := by
  have step : forall h : List R, h.length = L ->
      cnt (!(eqR K deq (scr K inv O q h ts) (evM K L P q))) <=
        sumN (fun t => cnt (!(eqR K deq (O (affL K t q h)) (evM K L P (affL K t q h))))) ts := by
    intro h hh
    refine Nat.le_trans ?_ (cnt_anyB (fun t => !(eqR K deq (O (affL K t q h)) (evM K L P (affL K t q h)))) ts)
    cases ha : anyB ts (fun t => !(eqR K deq (O (affL K t q h)) (evM K L P (affL K t q h)))) with
    | true => exact cnt_le _
    | false =>
      have hO : forall t, t ∈ ts -> O (affL K t q h) = evM K L P (affL K t q h) := fun t ht => by
        have z := anyB_false _ ts ha t ht
        cases he : eqR K deq (O (affL K t q h)) (evM K L P (affL K t q h)) with
        | true => exact eqR_t K deq hdeq _ _ he
        | false => rw [he] at z; exact Bool.noConfusion z
      rw [sc_ok K hK h10 inv hinv d L P hP O q h ts hh hq hd hl hO, eqR_refl K deq hdeq]
      exact Nat.zero_le _
  refine Nat.le_trans (tsum_mono_len els L _ _ step) ?_
  rw [tsum_sumN els L (fun t h => cnt (!(eqR K deq (O (affL K t q h)) (evM K L P (affL K t q h))))) ts]
  have e : forall t, t ∈ ts -> tsum els L (fun h => cnt (!(eqR K deq (O (affL K t q h)) (evM K L P (affL K t q h))))) <=
      tsum els L (fun x => cnt (!(eqR K deq (O x) (evM K L P x)))) := fun t ht =>
    Nat.le_of_eq (tsum_aff K deq hdeq els hc hp t (inv t) (hts t ht) L q (fun x => cnt (!(eqR K deq (O x) (evM K L P x)))))
  refine Nat.le_trans (sumN_mono_mem _ _ ts e) ?_
  rw [sumN_const]
  exact Nat.le_refl _

end Found.Pnp2253

#print axioms Found.Pnp2253.lineF
#print axioms Found.Pnp2253.lineF_map
#print axioms Found.Pnp2253.len_lineF
#print axioms Found.Pnp2253.allP_lineF
#print axioms Found.Pnp2253.affL_zero
#print axioms Found.Pnp2253.polyIn_line
#print axioms Found.Pnp2253.scr
#print axioms Found.Pnp2253.map_congr'
#print axioms Found.Pnp2253.sc_ok
#print axioms Found.Pnp2253.anyB
#print axioms Found.Pnp2253.anyB_false
#print axioms Found.Pnp2253.cnt_anyB
#print axioms Found.Pnp2253.tsum_sumN
#print axioms Found.Pnp2253.sumN_mono_mem
#print axioms Found.Pnp2253.sc_count

/-
  lib/acc/AccSZMulti.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra: the Schwartz–Zippel
  bound for polynomials in several variables over an integral domain with a list els of N distinct elements. A
  polynomial in k variables with degree at most d in every variable (DegLe d k P) that is nonzero at some point has at
  most k d N^(k−1) zeros among the N^k points with coordinates in els: zc k P · N ≤ k · d · N^k (sz_multi). For
  multilinear polynomials (d = 1) a random point of els^k is a zero with probability at most k / N. The proof splits
  off the first variable, counts zeros per remaining point (roots_le: a nonzero univariate polynomial with at most
  d + 1 coefficients has at most d roots in els) and swaps the two sums (sum_swap).
    isZ, ind, zc, evH_map, cnt_le_len, len_app', len_consA, len_bindA, len_polysL, cntB_app, cntB_consA,
    cntB_bindA, sumN_add, sumN_le, sumN_ind, sum_swap, zl, mem_zl, dist_zl, cnt_zl, roots_le, allZ_map, find_nz, isZ_ne, isZ_of_ne, allZ_mem, zero_split, cntB_congr, sumN_congr', sumN_const, sumN_mul, zc_succ, sz_multi
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLineTest

namespace LibAccSZMulti
open DetChain LibRing LibPoly LibAccMultiLine LibAccMajVote LibAccLineFit LibAccNWDesign

variable {R : Type} [DecidableEq R] (K : CRing R)

def isZ (v : R) : Bool := match decEq v K.zero with
  | isTrue _ => true
  | isFalse _ => false

def ind (b : Bool) : Nat := match b with
  | true => 1
  | false => 0

/-- Zeros of P among the points with coordinates in els. -/
def zc (els : List R) (k : Nat) (P : MP R k) : Nat := cntB (fun x => isZ K (evM K k P x)) (polysL els k)

omit [DecidableEq R] in
theorem evH_map {X : Type} (g : X → R) (a : R) : ∀ cs : List X, evH K g a cs = ev K (cs.map g) a
  | [] => rfl
  | c :: cs => by
    show K.add (g c) (K.mul a (evH K g a cs)) = K.add (g c) (K.mul a (ev K (cs.map g) a))
    rw [evH_map g a cs]

theorem cnt_le_len {X : Type} (c : X → Bool) : ∀ l : List X, cntB c l ≤ l.length
  | [] => Nat.le_refl 0
  | x :: l => by
    show (match c x with | true => 1 | false => 0) + cntB c l ≤ l.length + 1
    have ih := cnt_le_len c l
    cases c x with
    | true => show 1 + cntB c l ≤ l.length + 1; rw [Nat.add_comm]; exact Nat.succ_le_succ ih
    | false => show 0 + cntB c l ≤ l.length + 1; rw [Nat.zero_add]; exact Nat.le_succ_of_le ih

theorem len_app' {X : Type} : ∀ l1 l2 : List X, (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add _).symm
  | _ :: l1, l2 => by
    show (l1 ++ l2).length + 1 = l1.length + 1 + l2.length
    rw [len_app' l1 l2]; lib_nat

omit [DecidableEq R] in
theorem len_consA (a : R) : ∀ ps : List (List R), (consA a ps).length = ps.length
  | [] => rfl
  | _ :: ps => congrArg (· + 1) (len_consA a ps)

omit [DecidableEq R] in
theorem len_bindA (ps : List (List R)) : ∀ els : List R, (bindA ps els).length = els.length * ps.length
  | [] => (Nat.zero_mul _).symm
  | a :: els => by
    show (consA a ps ++ bindA ps els).length = (els.length + 1) * ps.length
    rw [len_app', len_consA, len_bindA ps els]; lib_nat

omit [DecidableEq R] in
theorem len_polysL (els : List R) : ∀ k : Nat, (polysL els k).length = els.length ^ k
  | 0 => rfl
  | k + 1 => by
    show (bindA (polysL els k) els).length = els.length ^ k * els.length
    rw [len_bindA, len_polysL els k, Nat.mul_comm]

theorem cntB_app {X : Type} (c : X → Bool) : ∀ l1 l2 : List X, cntB c (l1 ++ l2) = cntB c l1 + cntB c l2
  | [], l2 => (Nat.zero_add _).symm
  | x :: l1, l2 => by
    show (match c x with | true => 1 | false => 0) + cntB c (l1 ++ l2) =
      (match c x with | true => 1 | false => 0) + cntB c l1 + cntB c l2
    rw [cntB_app c l1 l2, Nat.add_assoc]

omit [DecidableEq R] in
theorem cntB_consA (h : List R → Bool) (a : R) : ∀ ps : List (List R),
    cntB h (consA a ps) = cntB (fun xr => h (a :: xr)) ps
  | [] => rfl
  | p :: ps => by
    show (match h (a :: p) with | true => 1 | false => 0) + cntB h (consA a ps) =
      (match h (a :: p) with | true => 1 | false => 0) + cntB (fun xr => h (a :: xr)) ps
    rw [cntB_consA h a ps]

omit [DecidableEq R] in
theorem cntB_bindA (h : List R → Bool) (ps : List (List R)) : ∀ els : List R,
    cntB h (bindA ps els) = sumN (fun a => cntB (fun xr => h (a :: xr)) ps) els
  | [] => rfl
  | a :: els => by
    show cntB h (consA a ps ++ bindA ps els) = cntB (fun xr => h (a :: xr)) ps +
      sumN (fun a => cntB (fun xr => h (a :: xr)) ps) els
    rw [cntB_app, cntB_consA, cntB_bindA h ps els]

theorem sumN_add {X : Type} (f g : X → Nat) : ∀ l : List X, sumN (fun x => f x + g x) l = sumN f l + sumN g l
  | [] => rfl
  | x :: l => by
    show f x + g x + sumN (fun x => f x + g x) l = f x + sumN f l + (g x + sumN g l)
    rw [sumN_add f g l]; lib_nat

theorem sumN_le {X : Type} (f g : X → Nat) (h : ∀ x, f x ≤ g x) : ∀ l : List X, sumN f l ≤ sumN g l
  | [] => Nat.le_refl 0
  | x :: l => Nat.add_le_add (h x) (sumN_le f g h l)

theorem sumN_ind {X : Type} (c : X → Bool) : ∀ l : List X, sumN (fun x => ind (c x)) l = cntB c l
  | [] => rfl
  | x :: l => by
    show ind (c x) + sumN (fun x => ind (c x)) l = (match c x with | true => 1 | false => 0) + cntB c l
    rw [sumN_ind c l]; cases c x <;> rfl

theorem sumN_congr' {X : Type} (f g : X → Nat) (h : ∀ x, f x = g x) : ∀ l : List X, sumN f l = sumN g l
  | [] => rfl
  | x :: l => by show f x + sumN f l = g x + sumN g l; rw [h x, sumN_congr' f g h l]

theorem sum_swap {X Y : Type} (H : X → Y → Bool) (ps : List Y) : ∀ els : List X,
    sumN (fun a => cntB (fun y => H a y) ps) els = sumN (fun y => cntB (fun a => H a y) els) ps
  | [] => by
    show 0 = sumN (fun y => cntB (fun a => H a y) []) ps
    have z : ∀ l : List Y, sumN (fun y => cntB (fun a => H a y) ([] : List X)) l = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons y l ih => show 0 + _ = 0; rw [ih]
    rw [z]
  | a :: els => by
    show cntB (fun y => H a y) ps + sumN (fun a => cntB (fun y => H a y) ps) els =
      sumN (fun y => (match H a y with | true => 1 | false => 0) + cntB (fun a => H a y) els) ps
    rw [sum_swap H ps els, sumN_add (fun y => match H a y with | true => 1 | false => 0)
      (fun y => cntB (fun a => H a y) els) ps]
    have e : sumN (fun y => match H a y with | true => 1 | false => 0) ps = cntB (fun y => H a y) ps := by
      rw [← sumN_ind (fun y => H a y) ps]
      exact sumN_congr' _ _ (fun y => by cases H a y <;> rfl) ps
    rw [e]

/-- The roots of p in a list. -/
def zl (p : List R) : List R → List R
  | [] => []
  | a :: l => match decEq (ev K p a) K.zero with
    | isTrue _ => a :: zl p l
    | isFalse _ => zl p l

theorem mem_zl (p : List R) : ∀ (l : List R) (b : R), b ∈ zl K p l → b ∈ l ∧ ev K p b = K.zero
  | [], _, h => nomatch h
  | a :: l, b, h => by
    revert h
    show b ∈ (match decEq (ev K p a) K.zero with | isTrue _ => a :: zl K p l | isFalse _ => zl K p l) → _
    cases decEq (ev K p a) K.zero with
    | isTrue ha =>
      intro h
      cases h with
      | head => exact ⟨List.Mem.head _, ha⟩
      | tail _ h2 => have r := mem_zl p l b h2; exact ⟨List.Mem.tail _ r.1, r.2⟩
    | isFalse _ => intro h; have r := mem_zl p l b h; exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem dist_zl (p : List R) : ∀ l : List R, Dist l → Dist (zl K p l)
  | [], _ => trivial
  | a :: l, ⟨h1, h2⟩ => by
    show Dist (match decEq (ev K p a) K.zero with | isTrue _ => a :: zl K p l | isFalse _ => zl K p l)
    cases decEq (ev K p a) K.zero with
    | isTrue _ => exact ⟨fun b hb => h1 b (mem_zl K p l b hb).1, dist_zl p l h2⟩
    | isFalse _ => exact dist_zl p l h2

theorem cnt_zl (p : List R) : ∀ els : List R, cntB (fun a => isZ K (ev K p a)) els = (zl K p els).length
  | [] => rfl
  | a :: els => by
    show (match isZ K (ev K p a) with | true => 1 | false => 0) + cntB (fun a => isZ K (ev K p a)) els =
      (match decEq (ev K p a) K.zero with | isTrue _ => a :: zl K p els | isFalse _ => zl K p els).length
    rw [cnt_zl p els]
    unfold isZ
    cases decEq (ev K p a) K.zero with
    | isTrue _ => show 1 + _ = _ + 1; exact Nat.add_comm _ _
    | isFalse _ => exact Nat.zero_add _

/-- **A nonzero univariate polynomial with at most d+1 coefficients has at most d roots in els.** -/
theorem roots_le (hK : NoZD K) (d : Nat) (p els : List R) (hd : Dist els) (hp : ¬ AllZ K p) (hl : p.length ≤ d + 1) :
    cntB (fun a => isZ K (ev K p a)) els ≤ d := by
  rw [cnt_zl]
  have h := roots_lt K hK p (zl K p els) hp (dist_zl K p els hd) (fun x hx => (mem_zl K p els x hx).2)
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hl)

omit [DecidableEq R] in
theorem allZ_map {X : Type} (g : X → R) : ∀ cs : List X, (∀ c, c ∈ cs → g c = K.zero) → AllZ K (cs.map g)
  | [], _ => trivial
  | c :: cs, h => ⟨h c (List.Mem.head _), allZ_map g cs (fun d hd => h d (List.Mem.tail _ hd))⟩

theorem find_nz {X : Type} (g : X → R) : ∀ cs : List X, ¬ AllZ K (cs.map g) → ∃ c, c ∈ cs ∧ g c ≠ K.zero
  | [], h => absurd trivial h
  | c :: cs, h => match decEq (g c) K.zero with
    | isFalse hn => ⟨c, List.Mem.head _, hn⟩
    | isTrue hz =>
      match find_nz g cs (fun ha => h ⟨hz, ha⟩) with
      | ⟨d, hd, hn⟩ => ⟨d, List.Mem.tail _ hd, hn⟩

theorem isZ_ne (v : R) (h : isZ K v = false) : v ≠ K.zero := by
  intro hv
  revert h
  unfold isZ
  cases decEq v K.zero with
  | isTrue _ => intro h; exact nomatch h
  | isFalse hn => exact absurd hv hn

theorem isZ_of_ne (v : R) (h : v ≠ K.zero) : isZ K v = false := by
  unfold isZ
  cases decEq v K.zero with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

omit [DecidableEq R] in
theorem allZ_mem {X : Type} (g : X → R) : ∀ cs : List X, AllZ K (cs.map g) → ∀ c, c ∈ cs → g c = K.zero
  | [], _, _, hc => nomatch hc
  | c :: cs, h, d, hd => by
    cases hd with
    | head => exact h.1
    | tail _ h2 => exact allZ_mem g cs h.2 d h2

/-- Per remaining point: at most d zeros, or all N when the chosen coefficient vanishes there. -/
theorem zero_split (hK : NoZD K) (d : Nat) (els : List R) (hd : Dist els) {X : Type} (g : X → R) (cs : List X)
    (hl : cs.length ≤ d + 1) (c0 : X) (hc0 : c0 ∈ cs) :
    cntB (fun a => isZ K (ev K (cs.map g) a)) els ≤ d + els.length * ind (isZ K (g c0)) := by
  cases hz : isZ K (g c0) with
  | true =>
    show _ ≤ d + els.length * 1
    rw [Nat.mul_one]
    exact Nat.le_trans (cnt_le_len _ els) (Nat.le_add_left _ _)
  | false =>
    show _ ≤ d + els.length * 0
    rw [Nat.mul_zero, Nat.add_zero]
    have hnz := isZ_ne K _ hz
    refine roots_le K hK d (cs.map g) els hd (fun ha => hnz (allZ_mem K g cs ha c0 hc0)) ?_
    rw [LibAccLineTest.len_map']; exact hl

theorem cntB_congr {X : Type} (c c' : X → Bool) (h : ∀ x, c x = c' x) : ∀ l : List X, cntB c l = cntB c' l
  | [] => rfl
  | x :: l => by
    show (match c x with | true => 1 | false => 0) + cntB c l = (match c' x with | true => 1 | false => 0) + cntB c' l
    rw [h x, cntB_congr c c' h l]

theorem sumN_const {X : Type} (d : Nat) : ∀ l : List X, sumN (fun _ => d) l = l.length * d
  | [] => (Nat.zero_mul _).symm
  | _ :: l => by show d + sumN (fun _ => d) l = (l.length + 1) * d; rw [sumN_const d l]; lib_nat

theorem sumN_mul {X : Type} (N : Nat) (f : X → Nat) : ∀ l : List X, sumN (fun x => N * f x) l = N * sumN f l
  | [] => (Nat.mul_zero _).symm
  | x :: l => by show N * f x + sumN (fun x => N * f x) l = N * (f x + sumN f l); rw [sumN_mul N f l]; lib_nat

theorem zc_succ (els : List R) (k : Nat) (cs : MP R (k + 1)) :
    zc K els (k + 1) cs = sumN (fun xr => cntB (fun a => isZ K (ev K ((show List (MP R k) from cs).map
      (fun c => evM K k c xr)) a)) els) (polysL els k) := by
  unfold zc
  show cntB (fun x => isZ K (evM K (k + 1) cs x)) (bindA (polysL els k) els) = _
  rw [cntB_bindA, sum_swap (fun a xr => isZ K (evM K (k + 1) cs (a :: xr)))]
  exact sumN_congr' _ _ (fun xr => cntB_congr _ _ (fun a =>
    congrArg (isZ K) (evH_map K (fun c => evM K k c xr) a (show List (MP R k) from cs))) els) _

/-- **Schwartz–Zippel for several variables.** -/
theorem sz_multi (hK : NoZD K) (d : Nat) (els : List R) (hd : Dist els) :
    ∀ (k : Nat) (P : MP R k), DegLe d k P → ∀ x : List R, evM K k P x ≠ K.zero →
      zc K els k P * els.length ≤ k * d * els.length ^ k
  | 0, P, _, x, hx => by
    have h0 : zc K els 0 P = 0 := by
      show (match isZ K P with | true => 1 | false => 0) + 0 = 0
      rw [isZ_of_ne K P hx]
    rw [h0, Nat.zero_mul]; exact Nat.zero_le _
  | k + 1, cs, hP, x, hx => by
    have hx' : ev K ((show List (MP R k) from cs).map (fun c => evM K k c x.tail)) (x.headD K.zero) ≠ K.zero := by
      rw [← evH_map]; exact hx
    have hna : ¬ AllZ K ((show List (MP R k) from cs).map (fun c => evM K k c x.tail)) :=
      fun ha => hx' (LibInterp.ev_allZ K _ ha _)
    match find_nz K _ _ hna with
    | ⟨c0, hc0, hnz⟩ =>
      have hD0 : DegLe d k c0 := allD_imp (X := MP R k) _ _ (fun c h => h) cs hP.2 c0 hc0
      have ih := sz_multi hK d els hd k c0 hD0 x.tail hnz
      have hs : zc K els (k + 1) cs ≤ (polysL els k).length * d + els.length * zc K els k c0 := by
        rw [zc_succ]
        refine Nat.le_trans (sumN_le _ (fun xr => d + els.length * ind (isZ K (evM K k c0 xr)))
          (fun xr => zero_split K hK d els hd (fun c => evM K k c xr) cs hP.1 c0 hc0) _) ?_
        rw [sumN_add, sumN_const, sumN_mul, sumN_ind]
        exact Nat.le_refl _
      rw [len_polysL] at hs
      have h2 := Nat.mul_le_mul_right els.length hs
      refine Nat.le_trans h2 ?_
      generalize els.length = N at ih ⊢
      generalize zc K els k c0 = Z at ih ⊢
      have e1 : (N ^ k * d + N * Z) * N = N ^ k * d * N + N * (Z * N) := by lib_nat
      rw [e1]
      have h3 : N ^ k * d * N + N * (Z * N) ≤ N ^ k * d * N + N * (k * d * N ^ k) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left N ih) _
      refine Nat.le_trans h3 (Nat.le_of_eq ?_)
      show N ^ k * d * N + N * (k * d * N ^ k) = (k + 1) * d * (N ^ k * N)
      generalize N ^ k = P; lib_nat

end LibAccSZMulti

#print axioms LibAccSZMulti.evH_map
#print axioms LibAccSZMulti.cnt_le_len
#print axioms LibAccSZMulti.len_app'
#print axioms LibAccSZMulti.len_consA
#print axioms LibAccSZMulti.len_bindA
#print axioms LibAccSZMulti.len_polysL
#print axioms LibAccSZMulti.cntB_app
#print axioms LibAccSZMulti.cntB_consA
#print axioms LibAccSZMulti.cntB_bindA
#print axioms LibAccSZMulti.sumN_add
#print axioms LibAccSZMulti.sumN_le
#print axioms LibAccSZMulti.sumN_ind
#print axioms LibAccSZMulti.sumN_congr'
#print axioms LibAccSZMulti.sum_swap
#print axioms LibAccSZMulti.mem_zl
#print axioms LibAccSZMulti.dist_zl
#print axioms LibAccSZMulti.cnt_zl
#print axioms LibAccSZMulti.roots_le
#print axioms LibAccSZMulti.allZ_map
#print axioms LibAccSZMulti.find_nz
#print axioms LibAccSZMulti.isZ_ne
#print axioms LibAccSZMulti.isZ_of_ne
#print axioms LibAccSZMulti.allZ_mem
#print axioms LibAccSZMulti.zero_split
#print axioms LibAccSZMulti.cntB_congr
#print axioms LibAccSZMulti.sumN_const
#print axioms LibAccSZMulti.sumN_mul
#print axioms LibAccSZMulti.zc_succ
#print axioms LibAccSZMulti.sz_multi

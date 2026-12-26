/-
  ym/Unroll — T45, CL1-b3, step 4b, route 3, step 3-4: a product of transfer kernels as one integral over all links.
  The kernel of the step s is ∫ dt F_s(t, x, y) with M time links t; x and y are slices of S links.
    seg        the renaming that reads segments (offset, length) of a configuration;  seg_val: its value
    kq         the kernel product V_n ∘ … ∘ V_0 of n + 1 steps (V_n next to x)
    Rq, D      the integrand in all inner links (n + 1 blocks of time links, n slices) and their number
    unroll     **kq n (x, y) = ∫ Rq n**
    PR, wc, rq_val   the value of Rq n is the product of the F_s at consecutive slices
    tr_unroll  **tr (kq n) = one integral over D n + S links**
  Lean 4 core only, no axioms.
-/
import ym.SliceFlux

namespace Unroll

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt PermLink SliceKer

/-! ## segments -/

def seg (N : Nat) : List (Nat × Nat) → Nat → Nat
  | [], d => N + d
  | p :: r, d => cond (Nat.blt d p.2) (p.1 + d) (seg N r (d - p.2))

/-- the segments of c listed in the second argument are the blocks xs -/
def Sg (c : Cf) : List (Nat × Nat) → List Cf → Prop
  | [], [] => True
  | p :: r, x :: xs => x.length = p.2 ∧ (∀ e, e < p.2 → gt c (p.1 + e) = gt x e) ∧ Sg c r xs
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem seg_val (c : Cf) : ∀ (ps : List (Nat × Nat)) (xs : List Cf), Sg c ps xs → ∀ d, gt c (seg c.length ps d) = gt (cat xs) d
  | [], [], _, d => gt_out c d
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | p :: r, x :: xs, h, d => by
    obtain ⟨hl, hx, hr⟩ := h
    show gt c (cond (Nat.blt d p.2) (p.1 + d) (seg c.length r (d - p.2))) = gt (x ++ cat xs) d
    cases Nat.lt_or_ge d p.2 with
    | inl g =>
      rw [HaarSwap.blt_t g, gt_lo x (cat xs) d (by rw [hl]; exact g)]
      exact hx d g
    | inr g =>
      obtain ⟨f, ef⟩ := LibNatSub.le_ex g
      have q := gt_hi x (cat xs) f
      rw [hl, ← ef] at q
      rw [HaarSwap.blt_f g, q]
      show gt c (seg c.length r (d - p.2)) = _
      rw [ef, LibNatSub.add_sub_l]
      exact seg_val c r xs hr f

/-- F read at the segments ps of a configuration of N links -/
def rd (N : Nat) (ps : List (Nat × Nat)) (F : MP) : MP := renP (TransLink.renV 8 (seg N ps)) F

theorem rd_val (F : MP) (c : Cf) (N : Nat) (hN : c.length = N) (ps : List (Nat × Nat)) (xs : List Cf) (h : Sg c ps xs) :
    evC SU2.N (rd N ps F) c = evC SU2.N F (cat xs) := by
  rw [← hN]
  exact ev_ren _ F c (cat xs) (seg_val c ps xs h)

/-! ## the integrand -/

section
variable (M S : Nat) (F : Nat → MP)

def D : Nat → Nat
  | 0 => M
  | n + 1 => M + D n + S

/-- the product of the kernels of the steps n, …, 0 -/
def kq : Nat → MP
  | 0 => iL M (F 0)
  | n + 1 => cmp S (iL M (F (n + 1))) (kq n)

/-- the integrand; the links are t (M), the inner links of the previous integrand, z (S), then x, y -/
def Rq : Nat → MP
  | 0 => F 0
  | n + 1 => mpMul (rd (M + D M S n + S + S + S) [(M, D M S n), (M + D M S n, S), (M + D M S n + S + S, S)] (Rq n))
      (rd (M + D M S n + S + S + S) [(0, M), (M + D M S n + S, S), (M + D M S n, S)] (F (n + 1)))

theorem len4 (a b c d e : Cf) : (a ++ (b ++ (c ++ cat [d, e]))).length = a.length + b.length + c.length + d.length + e.length := by
  show (a ++ (b ++ (c ++ (d ++ (e ++ []))))).length = _
  rw [apnil, LinkSign.len_app, LinkSign.len_app, LinkSign.len_app, LinkSign.len_app]
  lib_nat

/-- the value of one step of the integrand -/
theorem rq_step (n : Nat) (t w z x y : Cf) (ht : t.length = M) (hw : w.length = D M S n) (hz : z.length = S) (hx : x.length = S) (hy : y.length = S) :
    evC SU2.N (Rq M S F (n + 1)) (t ++ (w ++ (z ++ cat [x, y]))) = ratR.mul (evC SU2.N (Rq M S F n) (cat [w, z, y])) (evC SU2.N (F (n + 1)) (cat [t, x, z])) := by
  have ln : (t ++ (w ++ (z ++ cat [x, y]))).length = M + D M S n + S + S + S := by rw [len4, ht, hw, hz, hx, hy]
  have g1 : ∀ e, gt (t ++ (w ++ (z ++ cat [x, y]))) (M + e) = gt (w ++ (z ++ cat [x, y])) e := fun e => by
    have q := gt_hi t (w ++ (z ++ cat [x, y])) e
    rw [ht] at q
    exact q
  have g2 : ∀ e, gt (t ++ (w ++ (z ++ cat [x, y]))) (M + D M S n + e) = gt (z ++ cat [x, y]) e := fun e => by
    have q := gt_hi w (z ++ cat [x, y]) e
    rw [hw] at q
    rw [show M + D M S n + e = M + (D M S n + e) by lib_nat]
    exact (g1 _).trans q
  have g3 : ∀ e, gt (t ++ (w ++ (z ++ cat [x, y]))) (M + D M S n + S + e) = gt (cat [x, y]) e := fun e => by
    have q := gt_hi z (cat [x, y]) e
    rw [hz] at q
    rw [show M + D M S n + S + e = M + D M S n + (S + e) by lib_nat]
    exact (g2 _).trans q
  have g4 : ∀ e, gt (t ++ (w ++ (z ++ cat [x, y]))) (M + D M S n + S + S + e) = gt y e := fun e => by
    have q : gt (cat [x, y]) (S + e) = gt y e := by
      show gt (x ++ (y ++ [])) (S + e) = gt y e
      rw [apnil]
      have q := gt_hi x y e
      rw [hx] at q
      exact q
    rw [show M + D M S n + S + S + e = M + D M S n + S + (S + e) by lib_nat]
    exact (g3 _).trans q
  show evC SU2.N (mpMul (rd _ _ (Rq M S F n)) (rd _ _ (F (n + 1)))) _ = _
  rw [evC_mul SU2, rd_val (Rq M S F n) _ _ ln [(M, D M S n), (M + D M S n, S), (M + D M S n + S + S, S)] [w, z, y] ⟨hw, fun e he => (g1 e).trans (gt_lo w _ e (by rw [hw]; exact he)),
      hz, fun e he => (g2 e).trans (gt_lo z _ e (by rw [hz]; exact he)), hy, fun e _ => g4 e, trivial⟩,
    rd_val (F (n + 1)) _ _ ln [(0, M), (M + D M S n + S, S), (M + D M S n, S)] [t, x, z] ⟨ht, fun e he => by
        rw [Nat.zero_add]
        exact gt_lo t _ e (by rw [ht]; exact he),
      hx, fun e he => (g3 e).trans (gt_lo x _ e (by rw [hx]; exact he)), hz, fun e he => (g2 e).trans (gt_lo z _ e (by rw [hz]; exact he)), trivial⟩]
  rfl

/-- **the kernel product is one integral** -/
theorem unroll : ∀ (n : Nat) (x y : Cf), x.length = S → y.length = S → UC x → UC y → evC SU2.N (kq M S F n) (cat [x, y]) = evC SU2.N (iL (D M S n) (Rq M S F n)) (cat [x, y])
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, x, y, hx, hy, ux, uy => by
    show evC SU2.N (iL S (mpMul (pk S 3 1 0 (iL M (F (n + 1)))) (pk S 3 0 2 (kq M S F n)))) (cat [x, y]) = evC SU2.N (iL (M + D M S n + S) (Rq M S F (n + 1))) (cat [x, y])
    rw [iL_add S (M + D M S n), iL_add (D M S n) M]
    refine iL_ext S _ _ _ _ (fun z hz uz => ?_)
    rw [cmp_in S _ _ z x y hz hx hy, unroll n z y hz hy uz uy, iL_fz (D M S n) (iL M (Rq M S F (n + 1))),
      int_eq (D M S n) _ (mpScale (evC SU2.N (iL M (F (n + 1))) (cat [x, z])) [] (fz (D M S n) (cat [z, y]) (Rq M S F n))) (fun w hw uw => by
        rw [fz_val _ _ w _ hw, HaarGenE.evC_scale0 SU2, fz_val _ _ w _ hw]
        show evC SU2.N (iL M (mpMul (rd _ _ (Rq M S F n)) (rd _ _ (F (n + 1))))) (w ++ (z ++ cat [x, y])) = _
        rw [iL_fz M, int_eq M _ (mpScale (evC SU2.N (Rq M S F n) (cat [w, z, y])) [] (fz M (cat [x, z]) (F (n + 1)))) (fun t ht _ => by
          rw [fz_val _ _ t _ ht, HaarGenE.evC_scale0 SU2, fz_val _ _ t _ ht]
          exact rq_step M S F n t w z x y ht hw hz hx hy), HaarGenS.integN_scale, ← iL_fz M]
        exact ratR.mul_comm _ _), HaarGenS.integN_scale, ← iL_fz (D M S n)]
    rfl

/-! ## the value of the integrand -/

/-- the inner links made of the blocks of time links ts and the slices xs -/
def wc : List Cf → List Cf → Cf
  | t :: ts, z :: xs => t ++ (wc ts xs ++ z)
  | t :: _, [] => t
  | [], _ => []

/-- the product of the steps n, …, 0 along the slices x, xs, y -/
def PR : Nat → List Cf → List Cf → Cf → Cf → Q
  | n, t :: _, [], x, y => evC SU2.N (F n) (cat [t, x, y])
  | n, t :: ts, z :: xs, x, y => ratR.mul (PR (n - 1) ts xs z y) (evC SU2.N (F n) (cat [t, x, z]))
  | _, [], _, _, _ => ratR.one

theorem wc_len : ∀ (xs ts : List Cf), ts.length = xs.length + 1 → Bk M ts → Bk S xs → (wc ts xs).length = D M S xs.length
  | [], [], h, _, _ => Nat.noConfusion h
  | [], t :: _, _, ht, _ => ht t (List.Mem.head _)
  | _ :: _, [], h, _, _ => Nat.noConfusion h
  | z :: xs, t :: ts, h, ht, hx => by
    show (t ++ (wc ts xs ++ z)).length = M + D M S xs.length + S
    rw [LinkSign.len_app, LinkSign.len_app, wc_len xs ts (Nat.succ.inj h) (fun a ha => ht a (List.Mem.tail _ ha)) (fun a ha => hx a (List.Mem.tail _ ha)),
      ht t (List.Mem.head _), hx z (List.Mem.head _)]
    lib_nat

theorem rq_val : ∀ (xs ts : List Cf) (x y : Cf), ts.length = xs.length + 1 → Bk M ts → Bk S xs → x.length = S → y.length = S →
    evC SU2.N (Rq M S F xs.length) (cat [wc ts xs, x, y]) = PR F xs.length ts xs x y
  | [], [], _, _, h, _, _, _, _ => Nat.noConfusion h
  | [], _ :: _, _, _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, h, _, _, _, _ => Nat.noConfusion h
  | z :: xs, t :: ts, x, y, h, ht, hs, hx, hy => by
    have ht' : Bk M ts := fun a ha => ht a (List.Mem.tail _ ha)
    have hs' : Bk S xs := fun a ha => hs a (List.Mem.tail _ ha)
    have hz := hs z (List.Mem.head _)
    have as : ∀ a b d : Cf, (a ++ b) ++ d = a ++ (b ++ d) := fun a b d => by
      induction a with
      | nil => rfl
      | cons σ a ih => exact congrArg (List.cons σ) ih
    show evC SU2.N (Rq M S F (xs.length + 1)) ((t ++ (wc ts xs ++ z)) ++ cat [x, y]) = ratR.mul (PR F xs.length ts xs z y) (evC SU2.N (F (xs.length + 1)) (cat [t, x, z]))
    rw [as, as, rq_step M S F xs.length t (wc ts xs) z x y (ht t (List.Mem.head _)) (wc_len M S xs ts (Nat.succ.inj h) ht' hs') hz hx hy,
      rq_val xs ts z y (Nat.succ.inj h) ht' hs' hz hy]

/-- the integrand of the trace: the links are the inner ones and one slice -/
def Rt (n : Nat) : MP := rd (D M S n + S) [(0, D M S n), (D M S n, S), (D M S n, S)] (Rq M S F n)

theorem rt_val (n : Nat) (w x : Cf) (hw : w.length = D M S n) (hx : x.length = S) : evC SU2.N (Rt M S F n) (w ++ x) = evC SU2.N (Rq M S F n) (cat [w, x, x]) := by
  have g : ∀ e, gt (w ++ x) (D M S n + e) = gt x e := fun e => by
    have q := gt_hi w x e
    rw [hw] at q
    exact q
  exact rd_val (Rq M S F n) (w ++ x) _ ((LinkSign.len_app w x).trans (by rw [hw, hx])) [(0, D M S n), (D M S n, S), (D M S n, S)] [w, x, x]
    ⟨hw, fun e he => by
      rw [Nat.zero_add]
      exact gt_lo w x e (by rw [hw]; exact he), hx, fun e _ => g e, hx, fun e _ => g e, trivial⟩

/-- **the trace of the kernel product is one integral over all links** -/
theorem tr_unroll (n : Nat) : tr S (kq M S F n) = integN SU2 haarSU2 (D M S n + S) (Rt M S F n) := by
  rw [int_iL S (D M S n)]
  refine int_eq S _ _ (fun x hx ux => ?_)
  rw [pk1 S _ x hx, unroll M S F n x x hx hx ux ux]
  rw [iL_fz, iL_fz]
  refine int_eq _ _ _ (fun w hw _ => ?_)
  rw [fz_val _ _ w _ hw, fz_val _ _ w _ hw, rt_val M S F n w x hw hx]
  rfl

end

/-- the powers of one kernel -/
theorem kq_kp (M S : Nat) (F : MP) : ∀ n, kq M S (fun _ => F) n = kp S (iL M F) n
  | 0 => rfl
  | n + 1 => congrArg (cmp S (iL M F)) (kq_kp M S F n)

end Unroll

#print axioms Unroll.seg_val
#print axioms Unroll.rq_step
#print axioms Unroll.unroll
#print axioms Unroll.rq_val
#print axioms Unroll.tr_unroll
#print axioms Unroll.kq_kp

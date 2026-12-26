/-
  lib/acc/AccZ6Sos.lean — T46 shared library, P vs NP cell 5' (round 1279, linear jzs ladder L3).
  orbit_bound: for integer functions r, s on Z_6^k and a shift v, 8 X <= 7 (sum r^2 + s^2) where
  X = sum (s(u) r(u - v) - r(u) s(u - v)). Proof: 21 times the defect is 3 sum (7 r + 4 s(u-v) - 4 s(u-5v))^2
  + 3 sum s^2 + 16 sum (s + s(u-2v) + s(u-4v))^2, using translation invariance (AccZ6Sum) and 6v = 0.
  This is the growth factor 2 + 2(7/8) = 15/4 < 4 per factor (1 + i X^v). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Sum
namespace LibAccZ6Sos
open LibAccZ6Sum (sumV s6 cons sub Agree Resp sumV_congr s6_congr sum_shift six_pos)

theorem s6_add (f g : Nat → Int) : s6 (fun d => f d + g d) = s6 f + s6 g := by
  show f 0 + g 0 + (f 1 + g 1) + (f 2 + g 2) + (f 3 + g 3) + (f 4 + g 4) + (f 5 + g 5) =
    (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) + (g 0 + g 1 + g 2 + g 3 + g 4 + g 5)
  lib_int
theorem s6_cmul (c : Int) (f : Nat → Int) : s6 (fun d => c * f d) = c * s6 f := by
  show c * f 0 + c * f 1 + c * f 2 + c * f 3 + c * f 4 + c * f 5 = c * (f 0 + f 1 + f 2 + f 3 + f 4 + f 5)
  lib_int

theorem sumV_add : ∀ (k : Nat) (f g : (Nat → Nat) → Int), sumV k (fun u => f u + g u) = sumV k f + sumV k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    show s6 (fun d => sumV k (fun u => f (cons d u) + g (cons d u))) = s6 (fun d => sumV k (fun u => f (cons d u))) + s6 (fun d => sumV k (fun u => g (cons d u)))
    rw [← s6_add]; exact s6_congr _ _ (fun d => sumV_add k _ _)

theorem sumV_cmul (c : Int) : ∀ (k : Nat) (f : (Nat → Nat) → Int), sumV k (fun u => c * f u) = c * sumV k f
  | 0, _ => rfl
  | k + 1, f => by
    show s6 (fun d => sumV k (fun u => c * f (cons d u))) = c * s6 (fun d => sumV k (fun u => f (cons d u)))
    rw [← s6_cmul]; exact s6_congr _ _ (fun d => sumV_cmul c k _)

def Bd (u : Nat → Nat) : Prop := ∀ t, u t < 6

theorem bd_cons (d : Nat) (hd : d < 6) (u : Nat → Nat) (hu : Bd u) : Bd (cons d u) := fun t => by
  cases t with
  | zero => exact hd
  | succ t => exact hu t

theorem s6_congr6 (g h : Nat → Int) (e : ∀ d, d < 6 → g d = h d) : s6 g = s6 h := by
  unfold s6
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide)]

/-- Bounded vectors: functions that agree on vectors with digits below 6 have equal sums. -/
theorem sumV_congrB : ∀ (k : Nat) (f g : (Nat → Nat) → Int), (∀ u, Bd u → f u = g u) → sumV k f = sumV k g
  | 0, _, _, h => h _ (fun _ => six_pos)
  | k + 1, f, g, h => s6_congr6 _ _ (fun d hd =>
      sumV_congrB k (fun u => f (cons d u)) (fun u => g (cons d u)) (fun u hu => h _ (bd_cons d hd u hu)))

theorem sumV_sub (k : Nat) (f g : (Nat → Nat) → Int) : sumV k (fun u => f u - g u) = sumV k f - sumV k g := by
  rw [sumV_congr k _ (fun u => f u + (-1) * g u) (fun u => by lib_int), sumV_add, sumV_cmul]; lib_int

def cv (c : Nat) (v : Nat → Nat) (t : Nat) : Nat := c * v t

theorem sub_sub_pt (u w w' : Nat → Nat) (t : Nat) : sub (sub u w) w' t = sub u (fun t => w t + w' t) t := by
  show ((u t + 5 * w t) % 6 + 5 * w' t) % 6 = (u t + 5 * (w t + w' t)) % 6
  rw [LibNatMod.mod_eq_md six_pos, LibNatMod.mod_eq_md six_pos, LibNatMod.mod_eq_md six_pos,
    LibMod.md_add_l six_pos, show u t + 5 * w t + 5 * w' t = u t + 5 * (w t + w' t) by lib_nat]

theorem tt (u v : Nat → Nat) (a b : Nat) (t : Nat) : sub (sub u (cv a v)) (cv b v) t = sub u (cv (a + b) v) t := by
  rw [sub_sub_pt]; show (u t + 5 * (a * v t + b * v t)) % 6 = (u t + 5 * ((a + b) * v t)) % 6
  rw [show a * v t + b * v t = (a + b) * v t by lib_nat]

theorem t6 (u v : Nat → Nat) (c : Nat) (t : Nat) : sub u (cv (c + 6) v) t = sub u (cv c v) t := by
  show (u t + 5 * ((c + 6) * v t)) % 6 = (u t + 5 * (c * v t)) % 6
  rw [LibNatMod.mod_eq_md six_pos, LibNatMod.mod_eq_md six_pos,
    show u t + 5 * ((c + 6) * v t) = u t + 5 * (c * v t) + 6 * (5 * v t) by lib_nat, LibMod.md_add_mul six_pos]

theorem t0 (u v : Nat → Nat) (hu : Bd u) (t : Nat) : sub u (cv 0 v) t = u t := by
  show (u t + 5 * (0 * v t)) % 6 = u t
  rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, LibNatMod.mod_eq_md six_pos]
  exact LibMod.md_of_lt six_pos (hu t)

theorem resp_T (k : Nat) (f : (Nat → Nat) → Int) (hf : Resp k f) (w : Nat → Nat) : Resp k (fun u => f (sub u w)) :=
  fun u u' h => hf _ _ (fun t ht => by show (u t + 5 * w t) % 6 = (u' t + 5 * w t) % 6; rw [h t ht])

theorem allAg (k : Nat) (u u' : Nat → Nat) (h : ∀ t, u t = u' t) : Agree k u u' := fun t _ => h t

theorem resp_mul (k : Nat) (f g : (Nat → Nat) → Int) (hf : Resp k f) (hg : Resp k g) : Resp k (fun u => f u * g u) :=
  fun u u' h => by show f u * g u = f u' * g u'; rw [hf u u' h, hg u u' h]


/-- f evaluated at u - c v. -/
def T (v : Nat → Nat) (c : Nat) (f : (Nat → Nat) → Int) (u : Nat → Nat) : Int := f (sub u (cv c v))

theorem TT (k : Nat) (v : Nat → Nat) (f : (Nat → Nat) → Int) (hf : Resp k f) (a b : Nat) (u : Nat → Nat) :
    f (sub (sub u (cv a v)) (cv b v)) = f (sub u (cv (a + b) v)) := hf _ _ (allAg k _ _ (tt u v a b))

theorem shiftS (k : Nat) (v : Nat → Nat) (F : (Nat → Nat) → Int) (hF : Resp k F) (c : Nat) :
    sumV k (fun u => F (sub u (cv c v))) = sumV k F := sum_shift k F (cv c v) hF

theorem sq_shift (k : Nat) (v : Nat → Nat) (s : (Nat → Nat) → Int) (hs : Resp k s) (c : Nat) : sumV k (fun u => s (sub u (cv c v)) * s (sub u (cv c v))) = sumV k (fun u => s u * s u) :=
  shiftS k v (fun u => s u * s u) (resp_mul k s s hs hs) c

theorem e5 (k : Nat) (v : Nat → Nat) (r s : (Nat → Nat) → Int) (hr : Resp k r) (hs : Resp k s) : sumV k (fun u => r u * s (sub u (cv 5 v))) = sumV k (fun u => s u * r (sub u (cv 1 v))) := by
  rw [← shiftS k v (fun u => r u * s (sub u (cv 5 v))) (resp_mul k _ _ hr (resp_T k s hs _)) 1]
  refine sumV_congrB k _ _ (fun u hu => ?_)
  show r (sub u (cv 1 v)) * s (sub (sub u (cv 1 v)) (cv 5 v)) = s u * r (sub u (cv 1 v))
  rw [TT k v s hs 1 5 u, hs _ u (allAg k _ _ (fun t => (t6 u v 0 t).trans (t0 u v hu t)))]
  lib_int

theorem e6 (k : Nat) (v : Nat → Nat) (s : (Nat → Nat) → Int) (hs : Resp k s) : sumV k (fun u => s (sub u (cv 1 v)) * s (sub u (cv 5 v))) = sumV k (fun u => s u * s (sub u (cv 2 v))) := by
  rw [← shiftS k v (fun u => s (sub u (cv 1 v)) * s (sub u (cv 5 v))) (resp_mul k _ _ (resp_T k s hs _) (resp_T k s hs _)) 1]
  refine sumV_congrB k _ _ (fun u hu => ?_)
  show s (sub (sub u (cv 1 v)) (cv 1 v)) * s (sub (sub u (cv 1 v)) (cv 5 v)) = s u * s (sub u (cv 2 v))
  rw [TT k v s hs 1 1 u, TT k v s hs 1 5 u, hs (sub u (cv (1 + 5) v)) u (allAg k _ _ (fun t => (t6 u v 0 t).trans (t0 u v hu t)))]
  show s (sub u (cv 2 v)) * s u = s u * s (sub u (cv 2 v))
  lib_int

theorem e7 (k : Nat) (v : Nat → Nat) (s : (Nat → Nat) → Int) (hs : Resp k s) : sumV k (fun u => s (sub u (cv 2 v)) * s (sub u (cv 4 v))) = sumV k (fun u => s u * s (sub u (cv 2 v))) := by
  rw [← shiftS k v (fun u => s (sub u (cv 2 v)) * s (sub u (cv 4 v))) (resp_mul k _ _ (resp_T k s hs _) (resp_T k s hs _)) 4]
  refine sumV_congrB k _ _ (fun u hu => ?_)
  show s (sub (sub u (cv 4 v)) (cv 2 v)) * s (sub (sub u (cv 4 v)) (cv 4 v)) = s u * s (sub u (cv 2 v))
  rw [TT k v s hs 4 2 u, TT k v s hs 4 4 u, hs (sub u (cv (4 + 2) v)) u (allAg k _ _ (fun t => (t6 u v 0 t).trans (t0 u v hu t))),
    hs (sub u (cv (4 + 4) v)) (sub u (cv 2 v)) (allAg k _ _ (fun t => t6 u v 2 t))]

theorem e8 (k : Nat) (v : Nat → Nat) (s : (Nat → Nat) → Int) (hs : Resp k s) : sumV k (fun u => s u * s (sub u (cv 4 v))) = sumV k (fun u => s u * s (sub u (cv 2 v))) := by
  rw [← shiftS k v (fun u => s u * s (sub u (cv 4 v))) (resp_mul k _ _ hs (resp_T k s hs _)) 2]
  refine sumV_congrB k _ _ (fun u hu => ?_)
  show s (sub u (cv 2 v)) * s (sub (sub u (cv 2 v)) (cv 4 v)) = s u * s (sub u (cv 2 v))
  rw [TT k v s hs 2 4 u, hs (sub u (cv (2 + 4) v)) u (allAg k _ _ (fun t => (t6 u v 0 t).trans (t0 u v hu t)))]
  lib_int


theorem sumV_lin3 (k : Nat) (a b c : Int) (f g h : (Nat → Nat) → Int) :
    sumV k (fun u => a * f u + b * g u + c * h u) = a * sumV k f + b * sumV k g + c * sumV k h := by
  rw [sumV_add, sumV_add, sumV_cmul, sumV_cmul, sumV_cmul]

theorem sumV_lin6 (k : Nat) (a1 a2 a3 a4 a5 a6 : Int) (f1 f2 f3 f4 f5 f6 : (Nat → Nat) → Int) :
    sumV k (fun u => a1 * f1 u + a2 * f2 u + a3 * f3 u + (a4 * f4 u + a5 * f5 u + a6 * f6 u)) =
      a1 * sumV k f1 + a2 * sumV k f2 + a3 * sumV k f3 + (a4 * sumV k f4 + a5 * sumV k f5 + a6 * sumV k f6) := by
  rw [sumV_add k (fun u => a1 * f1 u + a2 * f2 u + a3 * f3 u) (fun u => a4 * f4 u + a5 * f5 u + a6 * f6 u),
    sumV_lin3, sumV_lin3]

theorem ex1 (a b c : Int) : (7 * a + 4 * b - 4 * c) * (7 * a + 4 * b - 4 * c) =
    49 * (a * a) + 16 * (b * b) + 16 * (c * c) + (56 * (a * b) + (-56) * (a * c) + (-32) * (b * c)) := by lib_int

theorem ex2 (a b c : Int) : (a + b + c) * (a + b + c) =
    1 * (a * a) + 1 * (b * b) + 1 * (c * c) + (2 * (a * b) + 2 * (b * c) + 2 * (a * c)) := by lib_int

theorem sE1 (k : Nat) (v : Nat → Nat) (r s : (Nat → Nat) → Int) (hr : Resp k r) (hs : Resp k s) :
    sumV k (fun u => (7 * r u + 4 * s (sub u (cv 1 v)) - 4 * s (sub u (cv 5 v))) *
      (7 * r u + 4 * s (sub u (cv 1 v)) - 4 * s (sub u (cv 5 v)))) =
    49 * sumV k (fun u => r u * r u) + 16 * sumV k (fun u => s u * s u) + 16 * sumV k (fun u => s u * s u) +
      (56 * sumV k (fun u => r u * s (sub u (cv 1 v))) + (-56) * sumV k (fun u => s u * r (sub u (cv 1 v))) +
        (-32) * sumV k (fun u => s u * s (sub u (cv 2 v)))) := by
  rw [sumV_congr k _ _ (fun u => ex1 (r u) (s (sub u (cv 1 v))) (s (sub u (cv 5 v)))), sumV_lin6,
    sq_shift k v s hs 1, sq_shift k v s hs 5, e5 k v r s hr hs, e6 k v s hs]

theorem sE2 (k : Nat) (v : Nat → Nat) (s : (Nat → Nat) → Int) (hs : Resp k s) :
    sumV k (fun u => (s u + s (sub u (cv 2 v)) + s (sub u (cv 4 v))) * (s u + s (sub u (cv 2 v)) + s (sub u (cv 4 v)))) =
    1 * sumV k (fun u => s u * s u) + 1 * sumV k (fun u => s u * s u) + 1 * sumV k (fun u => s u * s u) +
      (2 * sumV k (fun u => s u * s (sub u (cv 2 v))) + 2 * sumV k (fun u => s u * s (sub u (cv 2 v))) +
        2 * sumV k (fun u => s u * s (sub u (cv 2 v)))) := by
  rw [sumV_congr k _ _ (fun u => ex2 (s u) (s (sub u (cv 2 v))) (s (sub u (cv 4 v)))), sumV_lin6,
    sq_shift k v s hs 2, sq_shift k v s hs 4, e7 k v s hs, e8 k v s hs]

theorem l1 (A B P Q Z : Int) : 7 * (7 * (A + B) - 8 * (Q - P)) =
    (49 * A + 16 * B + 16 * B + (56 * P + (-56) * Q + (-32) * Z)) + (17 * B + 32 * Z) := by lib_int

theorem l2 (B Z : Int) : 3 * (17 * B + 32 * Z) = 3 * B + 16 * (1 * B + 1 * B + 1 * B + (2 * Z + 2 * Z + 2 * Z)) := by lib_int

def NN (z : Int) : Prop := ∃ n : Nat, z = Int.ofNat n

theorem nn_sq (a : Int) : NN (a * a) := by
  cases a with
  | ofNat m => exact ⟨m * m, rfl⟩
  | negSucc m => exact ⟨(m + 1) * (m + 1), rfl⟩

theorem nn_add {a b : Int} (ha : NN a) (hb : NN b) : NN (a + b) := by
  obtain ⟨m, hm⟩ := ha; obtain ⟨n, hn⟩ := hb; exact ⟨m + n, by rw [hm, hn]; rfl⟩

theorem nn_cmul (c : Nat) {a : Int} (ha : NN a) : NN (Int.ofNat c * a) := by
  obtain ⟨m, hm⟩ := ha; exact ⟨c * m, by rw [hm]; rfl⟩

theorem nn_s6 (g : Nat → Int) (h : ∀ d, NN (g d)) : NN (s6 g) :=
  nn_add (nn_add (nn_add (nn_add (nn_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)

theorem nn_sumV : ∀ (k : Nat) (f : (Nat → Nat) → Int), (∀ u, NN (f u)) → NN (sumV k f)
  | 0, _, h => h _
  | k + 1, _, h => nn_s6 _ (fun d => nn_sumV k _ (fun u => h (cons d u)))

theorem nn_of_mul (c : Nat) (z : Int) (h : NN (Int.ofNat (c + 1) * z)) : NN z := by
  cases z with
  | ofNat n => exact ⟨n, rfl⟩
  | negSucc m =>
    obtain ⟨n, hn⟩ := h
    have e : Int.ofNat (c + 1) * Int.negSucc m = Int.negSucc ((c + 1) * m + c) := by
      show Int.negOfNat ((c + 1) * (m + 1)) = _
      rw [show (c + 1) * (m + 1) = ((c + 1) * m + c) + 1 by lib_nat]; rfl
    rw [e] at hn; exact Int.noConfusion hn

/-- **orbit_bound.** For integer functions r, s on Z_6^k: 8 X <= 7 (|r|^2 + |s|^2), X the cross sum at shift v. -/
theorem orbit_bound (k : Nat) (v : Nat → Nat) (r s : (Nat → Nat) → Int) (hr : Resp k r) (hs : Resp k s) :
    NN (7 * sumV k (fun u => r u * r u + s u * s u) -
      8 * sumV k (fun u => s u * r (sub u (cv 1 v)) - r u * s (sub u (cv 1 v)))) := by
  have n1 := nn_sumV k _ (fun u => nn_sq (7 * r u + 4 * s (sub u (cv 1 v)) - 4 * s (sub u (cv 5 v))))
  have n2 := nn_sumV k _ (fun u => nn_sq (s u + s (sub u (cv 2 v)) + s (sub u (cv 4 v))))
  have nB := nn_sumV k _ (fun u => nn_sq (s u))
  rw [sE1 k v r s hr hs] at n1
  rw [sE2 k v s hs] at n2
  rw [sumV_add, sumV_sub]
  generalize sumV k (fun u => r u * r u) = A at n1 ⊢
  generalize sumV k (fun u => s u * s u) = B at n1 n2 nB ⊢
  generalize sumV k (fun u => r u * s (sub u (cv 1 v))) = P at n1 ⊢
  generalize sumV k (fun u => s u * r (sub u (cv 1 v))) = Q at n1 ⊢
  generalize sumV k (fun u => s u * s (sub u (cv 2 v))) = Z at n1 n2 ⊢
  have hY : NN (17 * B + 32 * Z) := nn_of_mul 2 _ (by
    show NN (3 * (17 * B + 32 * Z)); rw [l2]; exact nn_add (nn_cmul 3 nB) (nn_cmul 16 n2))
  exact nn_of_mul 6 _ (by show NN (7 * (7 * (A + B) - 8 * (Q - P))); rw [l1 A B P Q Z]; exact nn_add n1 hY)

end LibAccZ6Sos

#print axioms LibAccZ6Sos.s6_add
#print axioms LibAccZ6Sos.s6_cmul
#print axioms LibAccZ6Sos.sumV_add
#print axioms LibAccZ6Sos.sumV_cmul
#print axioms LibAccZ6Sos.bd_cons
#print axioms LibAccZ6Sos.s6_congr6
#print axioms LibAccZ6Sos.sumV_congrB
#print axioms LibAccZ6Sos.sumV_sub
#print axioms LibAccZ6Sos.sub_sub_pt
#print axioms LibAccZ6Sos.tt
#print axioms LibAccZ6Sos.t6
#print axioms LibAccZ6Sos.t0
#print axioms LibAccZ6Sos.resp_T
#print axioms LibAccZ6Sos.allAg
#print axioms LibAccZ6Sos.resp_mul
#print axioms LibAccZ6Sos.TT
#print axioms LibAccZ6Sos.shiftS
#print axioms LibAccZ6Sos.sq_shift
#print axioms LibAccZ6Sos.e5
#print axioms LibAccZ6Sos.e6
#print axioms LibAccZ6Sos.e7
#print axioms LibAccZ6Sos.e8
#print axioms LibAccZ6Sos.sumV_lin3
#print axioms LibAccZ6Sos.sumV_lin6
#print axioms LibAccZ6Sos.ex1
#print axioms LibAccZ6Sos.ex2
#print axioms LibAccZ6Sos.sE1
#print axioms LibAccZ6Sos.sE2
#print axioms LibAccZ6Sos.l1
#print axioms LibAccZ6Sos.l2
#print axioms LibAccZ6Sos.nn_sq
#print axioms LibAccZ6Sos.nn_add
#print axioms LibAccZ6Sos.nn_cmul
#print axioms LibAccZ6Sos.nn_s6
#print axioms LibAccZ6Sos.nn_sumV
#print axioms LibAccZ6Sos.nn_of_mul
#print axioms LibAccZ6Sos.orbit_bound

/-
  ym/LatKer — T45, CL1-b3, step 4b, route 3: the transfer kernel of one time step of the SU(2) lattice theory.
  A slice has S spatial links and M sites.  Ps lists the spatial plaquettes with a sign (s, a, b, c, d), a, b, c, d < S, and Ts lists the
  time plaquettes (l, a, b): l is the spatial link from the site a to the site b.  With g = β/2,
    V(x, y) = ∫ dt e_N( g Σ_Ps s w_P(x) + g Σ_Ps s w_P(y) + 2g Σ_Ts re(x_l t_b y_l* t_a*) ),   t the M time links.
    ker_sy     **V is symmetric** (t ↦ t* in the integral)
    ker_inv    **V(e·x, e·y) = V(x, y)** for every set e of link signs whose product around each spatial plaquette is 1
    ker_conv   both flux sectors of V and U(x, y) = V(x, e·y): nonnegative at even times and log-convex (ym/SliceTwist)
  The lists of the box and the identification with its partition function are not given here.  Lean 4 core only, no axioms.
-/
import ym.SliceTwist
import ym.IntStar

namespace LatKer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux SliceTwist
open TwistGap UnitAct IntStar PlaqW
open LinkSign (sgB)

abbrev Pq := Q × Nat × Nat × Nat × Nat

/-! ## the value of an action -/

def ss {A : Type} (f : A → Q) : List A → Q
  | [] => ratR.zero
  | a :: l => ratR.add (f a) (ss f l)

theorem ss_app {A : Type} (f : A → Q) (m : List A) : ∀ l : List A, ss f (l ++ m) = ratR.add (ss f l) (ss f m)
  | [] => (ratR.zero_add _).symm
  | a :: l => by
    show ratR.add (f a) (ss f (l ++ m)) = ratR.add (ratR.add (f a) (ss f l)) (ss f m)
    rw [ss_app f m l]
    lib_ring

theorem ss_map {A B : Type} (f : B → Q) (g : A → B) : ∀ l : List A, ss f (l.map g) = ss (fun a => f (g a)) l
  | [] => rfl
  | a :: l => congrArg (ratR.add (f (g a))) (ss_map f g l)

theorem ss_ext {A : Type} (f g : A → Q) : ∀ l : List A, (∀ a, a ∈ l → f a = g a) → ss f l = ss g l
  | [], _ => rfl
  | a :: l, h => by
    show ratR.add (f a) (ss f l) = ratR.add (g a) (ss g l)
    rw [h a (List.Mem.head _), ss_ext f g l (fun b hb => h b (List.Mem.tail _ hb))]

/-- the real part of p q r* s* -/
def re4 (p q r s : H4 Q) : Q := (qm ratR (qm ratR (qm ratR p q) (qc ratR r)) (qc ratR s)).w

def Lt (n : Nat) (e : Pq) : Prop := e.2.1 < n ∧ e.2.2.1 < n ∧ e.2.2.2.1 < n ∧ e.2.2.2.2 < n

def tm (g : Q) (f : Nat → H4 Q) (e : Pq) : Q := ratR.mul (ratR.mul g e.1) (re4 (f e.2.1) (f e.2.2.1) (f e.2.2.2.1) (f e.2.2.2.2))

theorem yl_val (g : Q) (c : Cf) (uc : UC c) : ∀ L : List Pq, (∀ e, e ∈ L → Lt c.length e) → evP (valOf 8 c) (TwistBox.YL 2 g L) = ss (tm g (lq c)) L
  | [], _ => evP_C _ _
  | e :: L, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h e (List.Mem.head _)
    show evP (valOf 8 c) (mpAdd (mpMul (mpC (ratR.mul g e.1)) (wM 2 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)) (TwistBox.YL 2 g L)) = _
    rw [LinkW.eA, LinkW.eM, evP_C, wv_lq c uc _ _ _ _ h1 h2 h3 h4, yl_val g c uc L (fun a ha => h a (List.Mem.tail _ ha))]
    rfl

/-! ## the kernel -/

/-- a plaquette moved by d links -/
def shf (d : Nat) (e : Pq) : Pq := (e.1, d + e.2.1, d + e.2.2.1, d + e.2.2.2.1, d + e.2.2.2.2)

/-- a time plaquette, with weight 2 -/
def tq (M S : Nat) (t : Nat × Nat × Nat) : Pq := (ratR.add ratR.one ratR.one, M + t.1, t.2.2, M + S + t.1, t.2.1)

def Lk (M S : Nat) (Ps : List Pq) (Ts : List (Nat × Nat × Nat)) : List Pq := Ps.map (shf M) ++ (Ps.map (shf (M + S)) ++ Ts.map (tq M S))

/-- the truncated exponential -/
def Eh (Y : MP) (N : Nat) : MP := JensenHaar.EH ratR ratO (HaarGenE.haarGen SU2 haarSU2 HaarOKSU2.haar_ok 0) Y N

theorem eh_val (Y : MP) (N : Nat) (c : Cf) : evC SU2.N (Eh Y N) c = PolyJensen.E ratR (evP (valOf 8 c) Y) N := LinkSign.ev_EHg SU2 haarSU2 HaarOKSU2.haar_ok 0 (valOf 8 c) Y N

/-- the integrand -/
def Fk (M S N : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat)) : MP := Eh (TwistBox.YL 2 g (Lk M S Ps Ts)) N

/-- **the kernel of one time step** -/
def ker (M S N : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat)) : MP := iL M (Fk M S N g Ps Ts)

/-- the action of the time plaquettes -/
def ta (g : Q) (t x y : Cf) (τ : Nat × Nat × Nat) : Q := ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1))

theorem mem_app {A : Type} (a : A) (m : List A) : ∀ l : List A, a ∈ l ++ m → a ∈ l ∨ a ∈ m
  | [], h => Or.inr h
  | b :: l, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ k =>
      cases mem_app a m l k with
      | inl q => exact Or.inl (List.Mem.tail _ q)
      | inr q => exact Or.inr q

theorem mem_map' {A B : Type} (f : A → B) (b : B) : ∀ l : List A, b ∈ l.map f → ∃ a, a ∈ l ∧ b = f a
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ k =>
      obtain ⟨a', ha, e⟩ := mem_map' f b l k
      exact ⟨a', List.Mem.tail _ ha, e⟩

section
variable (M S N : Nat) (g : Q) (Ps : List Pq) (Ts : List (Nat × Nat × Nat))
variable (hP : ∀ e, e ∈ Ps → Lt S e) (hT : ∀ τ, τ ∈ Ts → τ.1 < S ∧ τ.2.1 < M ∧ τ.2.2 < M)

include hP hT in
theorem act_split (c t x y : Cf) (qx : ∀ i, i < S → lq c (M + i) = lq x i) (qy : ∀ i, lq c (M + S + i) = lq y i) (qt : ∀ i, i < M → lq c i = lq t i) :
    ss (tm g (lq c)) (Lk M S Ps Ts) = ratR.add (ss (tm g (lq x)) Ps) (ratR.add (ss (tm g (lq y)) Ps) (ss (ta g t x y) Ts)) := by
  have e1 : ss (fun e => tm g (lq c) (shf M e)) Ps = ss (tm g (lq x)) Ps := ss_ext _ _ Ps (fun e he => by
    obtain ⟨h1, h2, h3, h4⟩ := hP e he
    show ratR.mul (ratR.mul g e.1) (re4 (lq c (M + e.2.1)) (lq c (M + e.2.2.1)) (lq c (M + e.2.2.2.1)) (lq c (M + e.2.2.2.2))) =
      ratR.mul (ratR.mul g e.1) (re4 (lq x e.2.1) (lq x e.2.2.1) (lq x e.2.2.2.1) (lq x e.2.2.2.2))
    rw [qx _ h1, qx _ h2, qx _ h3, qx _ h4])
  have e2 : ss (fun e => tm g (lq c) (shf (M + S) e)) Ps = ss (tm g (lq y)) Ps := ss_ext _ _ Ps (fun e _ => by
    show ratR.mul (ratR.mul g e.1) (re4 (lq c (M + S + e.2.1)) (lq c (M + S + e.2.2.1)) (lq c (M + S + e.2.2.2.1)) (lq c (M + S + e.2.2.2.2))) =
      ratR.mul (ratR.mul g e.1) (re4 (lq y e.2.1) (lq y e.2.2.1) (lq y e.2.2.2.1) (lq y e.2.2.2.2))
    rw [qy, qy, qy, qy])
  have e3 : ss (fun τ => tm g (lq c) (tq M S τ)) Ts = ss (ta g t x y) Ts := ss_ext _ _ Ts (fun τ hτ => by
    obtain ⟨h1, h2, h3⟩ := hT τ hτ
    show ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (re4 (lq c (M + τ.1)) (lq c τ.2.2) (lq c (M + S + τ.1)) (lq c τ.2.1)) =
      ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1))
    rw [qx _ h1, qt _ h3, qy, qt _ h2])
  unfold Lk
  rw [ss_app, ss_app, ss_map, ss_map, ss_map, e1, e2, e3]

include hP hT in
/-- **the action in the three blocks t, x, y** -/
theorem act_val (t x y : Cf) (ht : t.length = M) (hx : x.length = S) (hy : y.length = S) (ut : UC t) (ux : UC x) (uy : UC y) :
    evC SU2.N (Fk M S N g Ps Ts) (t ++ (x ++ y)) = PolyJensen.E ratR (ratR.add (ss (tm g (lq x)) Ps) (ratR.add (ss (tm g (lq y)) Ps) (ss (ta g t x y) Ts))) N := by
  have l2 : (x ++ y).length = S + S := (LinkSign.len_app x y).trans (by rw [hx, hy])
  have l3 : (t ++ (x ++ y)).length = M + (S + S) := (LinkSign.len_app t (x ++ y)).trans (by rw [ht, l2])
  have qx : ∀ i, i < S → lq (t ++ (x ++ y)) (M + i) = lq x i := fun i hi => by
    have q := lq_hi t (x ++ y) i
    rw [ht] at q
    exact q.trans (lq_lo x y i (by rw [hx]; exact hi))
  have qy : ∀ i, lq (t ++ (x ++ y)) (M + S + i) = lq y i := fun i => by
    have q := lq_hi t (x ++ y) (S + i)
    have q2 := lq_hi x y i
    rw [ht] at q
    rw [hx] at q2
    rw [show M + S + i = M + (S + i) by lib_nat]
    exact q.trans q2
  have qt : ∀ i, i < M → lq (t ++ (x ++ y)) i = lq t i := fun i hi => lq_lo t (x ++ y) i (by rw [ht]; exact hi)
  have bx : ∀ i, i < S → M + i < M + (S + S) := fun i hi => Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi (Nat.le_add_right S S)) M
  have bY : ∀ i, i < S → M + S + i < M + (S + S) := fun i hi => by
    rw [show M + S + i = M + (S + i) by lib_nat]
    exact Nat.add_lt_add_left (Nat.add_lt_add_left hi S) M
  have bt : ∀ i, i < M → i < M + (S + S) := fun i hi => Nat.lt_of_lt_of_le hi (Nat.le_add_right M (S + S))
  have ok : ∀ e, e ∈ Lk M S Ps Ts → Lt (t ++ (x ++ y)).length e := fun e he => by
    rw [l3]
    cases mem_app e _ _ he with
    | inl h =>
      obtain ⟨a, ha, ea⟩ := mem_map' _ e Ps h
      obtain ⟨h1, h2, h3, h4⟩ := hP a ha
      rw [ea]
      exact ⟨bx _ h1, bx _ h2, bx _ h3, bx _ h4⟩
    | inr h =>
      cases mem_app e _ _ h with
      | inl h =>
        obtain ⟨a, ha, ea⟩ := mem_map' _ e Ps h
        obtain ⟨h1, h2, h3, h4⟩ := hP a ha
        rw [ea]
        exact ⟨bY _ h1, bY _ h2, bY _ h3, bY _ h4⟩
      | inr h =>
        obtain ⟨a, ha, ea⟩ := mem_map' _ e Ts h
        obtain ⟨h1, h2, h3⟩ := hT a ha
        rw [ea]
        exact ⟨bx _ h1, bt _ h3, bY _ h1, bt _ h2⟩
  have a := eh_val (TwistBox.YL 2 g (Lk M S Ps Ts)) N (t ++ (x ++ y))
  have b := yl_val g _ (uc_app t _ ut (uc_app x y ux uy)) (Lk M S Ps Ts) ok
  have d := act_split M S g Ps Ts hP hT (t ++ (x ++ y)) t x y qx qy qt
  exact a.trans (congrArg (fun z => PolyJensen.E ratR z N) (b.trans d))

/-! ## symmetry -/

theorem re4_sw (p q r s : H4 Q) : re4 r (qc ratR q) p (qc ratR s) = re4 p q r s := by
  cases p with | mk p0 pv =>
  cases pv with | mk p1 p2 p3 =>
  cases q with | mk q0 qv' =>
  cases qv' with | mk q1 q2 q3 =>
  cases r with | mk r0 rv =>
  cases rv with | mk r1 r2 r3 =>
  cases s with | mk s0 sv =>
  cases sv with | mk s1 s2 s3 =>
  dsimp only [re4, qm, qc, ng, dot, ad, TwistGap.sc, cr]
  lib_ring

include hP hT in
/-- **the kernel is symmetric** -/
theorem ker_sy : Sy S (ker M S N g Ps Ts) := fun x y hx hy ux uy => by
  show evC SU2.N (iL M (Fk M S N g Ps Ts)) (x ++ (y ++ [])) = evC SU2.N (iL M (Fk M S N g Ps Ts)) (y ++ (x ++ []))
  rw [apnil, apnil, iL_fz, iL_fz]
  refine int_star M _ _ (fun t t' ht ht' ut ut' h => ?_)
  rw [fz_val M _ t' _ ht', fz_val M _ t _ ht, act_val M S N g Ps Ts hP hT t' x y ht' hx hy ut' ux uy, act_val M S N g Ps Ts hP hT t y x ht hy hx ut uy ux]
  refine congrArg (fun z => PolyJensen.E ratR z N) ?_
  rw [ss_ext (ta g t' x y) (ta g t y x) Ts (fun τ hτ => by
    obtain ⟨_, h2, h3⟩ := hT τ hτ
    unfold ta
    rw [h _ h3, h _ h2, re4_sw])]
  generalize ss (ta g t y x) Ts = a
  generalize ss (tm g (lq x)) Ps = b
  generalize ss (tm g (lq y)) Ps = c
  lib_ring

/-! ## link signs -/

theorem lq_gt : ∀ (c : Cf) (b : Nat), b < c.length → lq c b = BgPlaq.hq (gt c b)
  | [], b, h => absurd h (Nat.not_lt_zero b)
  | _ :: _, 0, _ => rfl
  | _ :: c, b + 1, h => lq_gt c b (Nat.lt_of_succ_lt_succ h)

theorem lq_ra (e : Nat → Bool) (c c' : Cf) (h : RA e c c') (hl : c'.length = c.length) (b : Nat) (hb : b < c.length) : lq c' b = RectStokes.qs ratR (sgB (e b)) (lq c b) := by
  rw [lq_gt c b hb, lq_gt c' b (by rw [hl]; exact hb)]
  exact SheetSum.h4_ext _ _ (h b 0 (by decide)) (h b 1 (by decide)) (h b 2 (by decide)) (h b 3 (by decide))

theorem qc_qs (s : Q) (a : H4 Q) : qc ratR (RectStokes.qs ratR s a) = RectStokes.qs ratR s (qc ratR a) := by
  cases a with | mk a0 av =>
  cases av with | mk a1 a2 a3 =>
  apply SheetSum.h4_ext <;>
    first
      | rfl
      | (dsimp only [qc, RectStokes.qs, ng, TwistGap.sc]; lib_ring)

theorem qs2 (s t : Q) (a b : H4 Q) : qm ratR (RectStokes.qs ratR s a) (RectStokes.qs ratR t b) = RectStokes.qs ratR (ratR.mul s t) (qm ratR a b) :=
  (RectStokes.qs_l ratR s a _).trans ((congrArg (RectStokes.qs ratR s) (RectStokes.qs_r ratR t a b)).trans (RectStokes.qs_qs ratR s t _))

theorem re4_s (s1 s2 s3 s4 : Q) (p q r s : H4 Q) : re4 (RectStokes.qs ratR s1 p) (RectStokes.qs ratR s2 q) (RectStokes.qs ratR s3 r) (RectStokes.qs ratR s4 s) =
    ratR.mul (ratR.mul (ratR.mul (ratR.mul s1 s2) s3) s4) (re4 p q r s) := by
  unfold re4
  rw [qc_qs, qc_qs, qs2, qs2, qs2]
  rfl

/-- the product of the signs e around every spatial plaquette is 1 -/
def Flat (e : Nat → Bool) (Ps : List Pq) : Prop := ∀ p, p ∈ Ps → ratR.mul (ratR.mul (ratR.mul (sgB (e p.2.1)) (sgB (e p.2.2.1))) (sgB (e p.2.2.2.1))) (sgB (e p.2.2.2.2)) = ratR.one

theorem sp_ra (e : Nat → Bool) (hF : Flat e Ps) (hP : ∀ e, e ∈ Ps → Lt S e) (x x' : Cf) (hx : x.length = S) (hx' : x'.length = S) (h : RA e x x') :
    ss (tm g (lq x')) Ps = ss (tm g (lq x)) Ps := ss_ext _ _ Ps (fun p hp => by
  obtain ⟨h1, h2, h3, h4⟩ := hP p hp
  have q : ∀ b, b < S → lq x' b = RectStokes.qs ratR (sgB (e b)) (lq x b) := fun b hb => lq_ra e x x' h (hx'.trans hx.symm) b (by rw [hx]; exact hb)
  unfold tm
  rw [q _ h1, q _ h2, q _ h3, q _ h4, re4_s, hF p hp]
  exact congrArg (ratR.mul _) (ratR.one_mul _))

include hP hT in
/-- **link signs without flux through the spatial plaquettes leave the kernel invariant** -/
theorem ker_inv (e : Nat → Bool) (hF : Flat e Ps) : Inv S e (ker M S N g Ps Ts) := fun x x' y y' hx hx' hy hy' ux ux' uy uy' rx ry => by
  show evC SU2.N (iL M (Fk M S N g Ps Ts)) (x' ++ (y' ++ [])) = evC SU2.N (iL M (Fk M S N g Ps Ts)) (x ++ (y ++ []))
  rw [apnil, apnil]
  refine iL_ext M _ _ _ _ (fun t ht ut => ?_)
  rw [act_val M S N g Ps Ts hP hT t x' y' ht hx' hy' ut ux' uy', act_val M S N g Ps Ts hP hT t x y ht hx hy ut ux uy,
    sp_ra S g Ps e hF hP x x' hx hx' rx, sp_ra S g Ps e hF hP y y' hy hy' ry,
    ss_ext (ta g t x' y') (ta g t x y) Ts (fun τ hτ => by
      obtain ⟨h1, _, _⟩ := hT τ hτ
      unfold ta
      rw [lq_ra e x x' rx (hx'.trans hx.symm) τ.1 (by rw [hx]; exact h1), lq_ra e y y' ry (hy'.trans hy.symm) τ.1 (by rw [hy]; exact h1),
        ← RectStokes.qs_one ratR (lq t τ.2.2), ← RectStokes.qs_one ratR (lq t τ.2.1), re4_s, RectStokes.qs_one, RectStokes.qs_one]
      refine congrArg (ratR.mul _) ?_
      refine Eq.trans (b := ratR.mul (ratR.mul (sgB (e τ.1)) (sgB (e τ.1))) (re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1))) (by
        generalize sgB (e τ.1) = s
        generalize re4 (lq x τ.1) (lq t τ.2.2) (lq y τ.1) (lq t τ.2.1) = z
        lib_ring) ?_
      rw [sg2]
      exact ratR.one_mul _)]

include hP hT in
/-- **the two flux sectors of the lattice kernel**, with no constant depending on the volume -/
theorem ker_conv (e : Nat → Bool) (he : Su S e) (hF : Flat e Ps) (s : Q) (hs : ratR.mul s s = ratR.one) (n m : Nat) :
    ratO.le ratR.zero (Zs S (ker M S N g Ps Ts) (Uk S e (ker M S N g Ps Ts)) s (n + n)) ∧
      ratO.le (ratR.mul (Zs S (ker M S N g Ps Ts) (Uk S e (ker M S N g Ps Ts)) s (n + m)) (Zs S (ker M S N g Ps Ts) (Uk S e (ker M S N g Ps Ts)) s (n + m)))
        (ratR.mul (Zs S (ker M S N g Ps Ts) (Uk S e (ker M S N g Ps Ts)) s (n + n)) (Zs S (ker M S N g Ps Ts) (Uk S e (ker M S N g Ps Ts)) s (m + m))) :=
  twist_conv S e he _ (ker_sy M S N g Ps Ts hP hT) (ker_inv M S N g Ps Ts hP hT e hF) s hs n m

end

end LatKer

#print axioms LatKer.yl_val
#print axioms LatKer.act_val
#print axioms LatKer.re4_sw
#print axioms LatKer.ker_sy
#print axioms LatKer.ker_inv
#print axioms LatKer.ker_conv

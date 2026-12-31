/-
  ym/TimeTurn — T45, CL1-b3 (Band0, region of BandP, step 47m-15cs): the pivots of the box without a twist in time against those of the box with any twist (c, d) in time.
  The field is complex, given by pairs; the field after the last time is the rotation c + i d of the field at the time 0.  The product of the pivots is a determinant;
  mode by mode it is 2 cosh − 2 cos φ, which is least at φ = 0.  Here this is proved by a shift of the variables, without a determinant.
    one      a chain that closes up to v becomes periodic by a shift, and its form changes by −(2 v a_0 (1 + x + y) + v² (1 + x)), x and y two values of the shift
    gain     **the two real modes of one complex mode together lose −y |1 − e^{iφ}|² |a_0|² ≥ 0**, y ≤ 0
    main     so the form of the modes does not grow under the shift
    hC       the shift raises |f|² at most by the factor of ym/ScalRat, whatever the modes are
    ratio    **∏p(no twist in time) ≤ (1 + ε (1 + C) ν)^n ∏p(twist)**
  HYPOTHESES: an orthogonal system that commutes with i, in which the form of a slice is diagonal up to ε |g|² with masses ≥ 0 that are equal on the two parts of a mode;
  |f|² ≤ ν F(f) for the twisted form.  The box itself is not put in here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ScalRat

namespace TimeTurn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open GaussLoss (tw fo)
open RingDet (fr vv)
open OrthSys RingMode AddRing
open NumSys (Nm' uu bas kr t_zero am_e)
open PivAdd (PD pd)
open PivFun (su mf Is)
open ModeSum
open BoxPiv (pick pick_t pick_f dm dm_eq su_blk su_low su_le bx_ext bx_le nn pf pf_t pf_e nn_pf)
open ScalRat (Cf vv_mo)
open ModeRat (o1)

/-! ## one mode -/

/-- the shift: 0 at the time 0 and −1 at the time N + 1 -/
def sn (m : Q) (N t : Nat) : Q := ratR.mul (ratR.neg (invQ (vv ratR (ratR.add (tw ratR) m) (N + 1)))) (vv ratR (ratR.add (tw ratR) m) t)

theorem sn_0 (m : Q) (N : Nat) : sn m N 0 = ratR.zero := by
  show ratR.mul (ratR.neg (invQ (vv ratR (ratR.add (tw ratR) m) (N + 1)))) ratR.zero = ratR.zero
  generalize invQ (vv ratR (ratR.add (tw ratR) m) (N + 1)) = z
  lib_ring

theorem sn_r (m : Q) (N t : Nat) : sn m N (t + 2) = ratR.add (ratR.mul (ratR.add (tw ratR) m) (sn m N (t + 1))) (ratR.neg (sn m N t)) := by
  unfold sn
  show ratR.mul _ (ratR.add (ratR.mul (ratR.add (tw ratR) m) (vv ratR (ratR.add (tw ratR) m) (t + 1))) (ratR.neg (vv ratR (ratR.add (tw ratR) m) t))) = _
  generalize vv ratR (ratR.add (tw ratR) m) (t + 1) = x1
  generalize vv ratR (ratR.add (tw ratR) m) t = x0
  generalize invQ (vv ratR (ratR.add (tw ratR) m) (N + 1)) = y
  generalize tw ratR = z
  lib_ring

theorem sn_1 (m : Q) (hm : ratO.le ratR.zero m) (N : Nat) : sn m N (N + 1) = ratR.neg ratR.one := by
  have p := HomPos.pos_ge _ (RingPos.vv_one m hm N)
  have e : ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) (invQ (vv ratR (ratR.add (tw ratR) m) (N + 1))) = ratR.one := mul_invQ _ p.2
  unfold sn
  generalize vv ratR (ratR.add (tw ratR) m) (N + 1) = x at e ⊢
  generalize invQ x = y at e ⊢
  rw [← e]
  lib_ring

/-- −1 ≤ s ≤ 0 -/
theorem sn_b (m : Q) (hm : ratO.le ratR.zero m) (N t : Nat) (ht : t ≤ N + 1) : ratO.le ratR.zero (ratR.add ratR.one (sn m N t)) ∧ ratO.le ratR.zero (ratR.neg (sn m N t)) := by
  have p := HomPos.pos_ge _ (RingPos.vv_one m hm N)
  have i := (SphPos.inv_pos _ p).1
  have e : ratR.mul (vv ratR (ratR.add (tw ratR) m) (N + 1)) (invQ (vv ratR (ratR.add (tw ratR) m) (N + 1))) = ratR.one := mul_invQ _ p.2
  have a := ratO.mul_nonneg _ _ i (RingPos.vv_up m hm t).2
  have b := ratO.mul_nonneg _ _ i (to_sub ratR ratO _ _ (vv_mo m hm t (N + 1) ht))
  unfold sn
  generalize vv ratR (ratR.add (tw ratR) m) t = w at a b ⊢
  generalize vv ratR (ratR.add (tw ratR) m) (N + 1) = x at e a b ⊢
  try generalize invQ x = y at e a b ⊢
  constructor
  · rw [← e, show ratR.add (ratR.mul x y) (ratR.mul (ratR.neg y) w) = ratR.mul y (ratR.add x (ratR.neg w)) from by lib_ring]
    exact b
  · rw [show ratR.neg (ratR.mul (ratR.neg y) w) = ratR.mul y w from by lib_ring]
    exact a

/-- what one real mode loses: v the defect of the closing, a the value at the time 0 -/
def ls (x y a v : Q) : Q := ratR.add (ratR.mul (ratR.add v v) (ratR.mul a (ratR.add (ratR.add ratR.one x) y))) (ratR.mul (ratR.mul v v) (ratR.add ratR.one x))

/-- **one real mode** -/
theorem one (m : Q) (hm : ratO.le ratR.zero m) (N : Nat) (a : Nat → Q) (v : Q) (h : a (N + 1) = ratR.add (a 0) v) :
    fr ratR m (fun t => ratR.add (a t) (ratR.mul v (sn m N t))) N = ratR.add (fr ratR m a N) (ratR.neg (ls (sn m N N) (sn m N 1) (a 0) v)) := by
  rw [RingAnti.green m a (sn m N) v (sn_0 m N) (sn_r m N) N, sn_1 m hm N, h]
  unfold ls
  generalize fr ratR m a N = F
  generalize sn m N N = x
  generalize sn m N 1 = y
  generalize a 0 = z
  lib_ring

/-- the defect of a complex field a under the rotation c + i d -/
def va {Y : Type} (c d : Q) (a : Sum Y Y → Q) (k : Sum Y Y) : Q := ratR.add (ratR.mul (ratR.add c (ratR.neg ratR.one)) (a k)) (ratR.mul d (Ji a k))

theorem use_c (c d t e r : Q) (h : ratR.add (ratR.mul c c) (ratR.mul d d) = ratR.one)
    (q : t = ratR.add e (ratR.mul r (ratR.add (ratR.add (ratR.mul c c) (ratR.mul d d)) (ratR.neg ratR.one)))) : t = e := by
  rw [q, h]
  lib_ring

/-- **the two real modes of a complex mode** -/
theorem gain {Y : Type} (c d : Q) (h : ratR.add (ratR.mul c c) (ratR.mul d d) = ratR.one) (a : Sum Y Y → Q) (y0 : Y) (x y : Q) (hy : ratO.le ratR.zero (ratR.neg y)) :
    ratO.le ratR.zero (ratR.add (ls x y (a (Sum.inl y0)) (va c d a (Sum.inl y0))) (ls x y (a (Sum.inr y0)) (va c d a (Sum.inr y0)))) := by
  have e : ratR.add (ls x y (a (Sum.inl y0)) (va c d a (Sum.inl y0))) (ls x y (a (Sum.inr y0)) (va c d a (Sum.inr y0))) =
      ratR.mul (ratR.mul (ratR.neg y) (ratR.add (ratR.mul (a (Sum.inl y0)) (a (Sum.inl y0))) (ratR.mul (a (Sum.inr y0)) (a (Sum.inr y0)))))
        (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg c)) (ratR.add ratR.one (ratR.neg c))) (ratR.mul d d)) := by
    unfold va
    show ratR.add (ls x y (a (Sum.inl y0)) (ratR.add (ratR.mul (ratR.add c (ratR.neg ratR.one)) (a (Sum.inl y0))) (ratR.mul d (ratR.neg (a (Sum.inr y0))))))
      (ls x y (a (Sum.inr y0)) (ratR.add (ratR.mul (ratR.add c (ratR.neg ratR.one)) (a (Sum.inr y0))) (ratR.mul d (a (Sum.inl y0))))) = _
    generalize a (Sum.inl y0) = p
    generalize a (Sum.inr y0) = q
    unfold ls
    refine use_c c d _ _ (ratR.mul (ratR.add (ratR.mul p p) (ratR.mul q q)) (ratR.add (ratR.add ratR.one x) y)) h ?_
    lib_ring
  rw [e]
  exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hy (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO _) (TwistGap.sq0 ratR ratO _)))
    (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO _) (TwistGap.sq0 ratR ratO _))

/-- the defect is at most twice the field -/
theorem va_4 {Y : Type} (c d : Q) (h : ratR.add (ratR.mul c c) (ratR.mul d d) = ratR.one) (a : Sum Y Y → Q) (y0 : Y) :
    ratO.le ratR.zero (ratR.add (ratR.add (ratR.mul (fo ratR) (ratR.mul (a (Sum.inl y0)) (a (Sum.inl y0)))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (va c d a (Sum.inl y0)) (va c d a (Sum.inl y0)))))
      (ratR.add (ratR.mul (fo ratR) (ratR.mul (a (Sum.inr y0)) (a (Sum.inr y0)))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (va c d a (Sum.inr y0)) (va c d a (Sum.inr y0)))))) := by
  have e : ratR.add (ratR.add (ratR.mul (fo ratR) (ratR.mul (a (Sum.inl y0)) (a (Sum.inl y0)))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (va c d a (Sum.inl y0)) (va c d a (Sum.inl y0)))))
      (ratR.add (ratR.mul (fo ratR) (ratR.mul (a (Sum.inr y0)) (a (Sum.inr y0)))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (va c d a (Sum.inr y0)) (va c d a (Sum.inr y0))))) =
      ratR.mul (ratR.add (ratR.mul (a (Sum.inl y0)) (a (Sum.inl y0))) (ratR.mul (a (Sum.inr y0)) (a (Sum.inr y0))))
        (ratR.add (ratR.mul (ratR.add ratR.one c) (ratR.add ratR.one c)) (ratR.mul d d)) := by
    unfold va
    show ratR.add (ratR.add (ratR.mul (fo ratR) (ratR.mul (a (Sum.inl y0)) (a (Sum.inl y0)))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.add (ratR.mul (ratR.add c (ratR.neg ratR.one)) (a (Sum.inl y0))) (ratR.mul d (ratR.neg (a (Sum.inr y0))))) (ratR.add (ratR.mul (ratR.add c (ratR.neg ratR.one)) (a (Sum.inl y0))) (ratR.mul d (ratR.neg (a (Sum.inr y0))))))))
      (ratR.add (ratR.mul (fo ratR) (ratR.mul (a (Sum.inr y0)) (a (Sum.inr y0)))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.add (ratR.mul (ratR.add c (ratR.neg ratR.one)) (a (Sum.inr y0))) (ratR.mul d (a (Sum.inl y0)))) (ratR.add (ratR.mul (ratR.add c (ratR.neg ratR.one)) (a (Sum.inr y0))) (ratR.mul d (a (Sum.inl y0))))))) = _
    generalize a (Sum.inl y0) = p
    generalize a (Sum.inr y0) = q
    unfold fo tw
    refine use_c c d _ _ (ratR.mul (ratR.neg (ratR.add ratR.one ratR.one)) (ratR.add (ratR.mul p p) (ratR.mul q q))) h ?_
    lib_ring
  rw [e]
  exact ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO _) (TwistGap.sq0 ratR ratO _)) (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO _) (TwistGap.sq0 ratR ratO _))

/-! ## the shift as a matrix, with two families of vectors -/

section
variable (V N : Nat) (u u' : Nat → Nat → Q) (ρ : Nat → Q) (s : Nat → Nat → Q)

def m2 (i j : Nat) : Q := pick (su V (fun k => ratR.mul (ratR.mul (ρ k) (s k (dm V i).1)) (ratR.mul (u' k j) (u k (dm V i).2)))) ratR.zero (Nat.decLt j V)

/-- the moved field -/
def md (f : Nat → Nat → Q) (t : Nat) (y : Nat) : Q := ratR.add (f t y) (su V (fun k => ratR.mul (ratR.mul (ρ k) (ratR.mul (am V u' k (f 0)) (s k t))) (u k y)))

variable (s0 : ∀ k, k < V → s k 0 = ratR.zero)

include s0 in
theorem md_0 (f : Nat → Nat → Q) (y : Nat) : md V u u' ρ s f 0 y = f 0 y := by
  unfold md
  rw [su_ext V _ (fun _ => ratR.zero) (fun k hk => by
    rw [s0 k hk]
    generalize am V u' k (f 0) = z
    lib_ring), su_zero]
  generalize f 0 y = z
  lib_ring

include s0 in
theorem m2_0 (y : Nat) (hy : y < V) (j : Nat) : m2 V u u' ρ s (V * 0 + y) j = ratR.zero := by
  unfold m2
  rw [dm_eq V 0 y hy]
  cases Nat.lt_or_ge j V with
  | inl l =>
    rw [pick_t _ _ l, su_ext V _ (fun _ => ratR.zero) (fun k hk => by
      show ratR.mul (ratR.mul (ρ k) (s k 0)) (ratR.mul (u' k j) (u k y)) = ratR.zero
      rw [s0 k hk]
      lib_ring)]
    exact su_zero V
  | inr l => exact pick_f _ _ (Nat.not_lt_of_ge l) _

include s0 in
theorem mf_0 (f : Nat → Q) (y : Nat) (hy : y < V) : mf (m2 V u u' ρ s) f (V * 0 + y) = f (V * 0 + y) := by
  unfold mf
  rw [su_ext _ _ (fun _ => ratR.zero) (fun j _ => by
    rw [m2_0 V u u' ρ s s0 y hy j]
    lib_ring), su_zero]
  generalize f (V * 0 + y) = z
  lib_ring

include s0 in
/-- **the matrix gives the shift** -/
theorem mf_md (F : Nat → Nat → Q) (f : Nat → Q) (hF : ∀ t, t < N + 1 → F t = fun y => f (V * t + y)) (t y : Nat) (ht : t < N + 1) (hy : y < V) :
    mf (m2 V u u' ρ s) f (V * t + y) = md V u u' ρ s F t y := by
  cases t with
  | zero =>
    rw [mf_0 V u u' ρ s s0 f y hy, md_0 V u u' ρ s s0 F y, hF 0 ht]
  | succ t =>
    unfold md
    rw [hF (t + 1) ht, hF 0 (Nat.succ_pos N)]
    show ratR.add (f (V * (t + 1) + y)) (su (V * (t + 1) + y) (fun j => ratR.mul (m2 V u u' ρ s (V * (t + 1) + y) j) (f j))) = ratR.add (f (V * (t + 1) + y)) _
    refine congrArg (ratR.add (f (V * (t + 1) + y))) ?_
    have e : ∀ F : Nat → Q, su (V * (t + 1) + y) F = su (V + (V * t + y)) F := fun F => by
      have q : V * (t + 1) + y = V + (V * t + y) := by
        show V * t + V + y = V + (V * t + y)
        lib_nat
      rw [q]
    rw [e, su_low V _ _ (fun i => by
      show ratR.mul (m2 V u u' ρ s (V * (t + 1) + y) (V + i)) (f (V + i)) = ratR.zero
      unfold m2
      rw [pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right V i))]
      lib_ring), su_ext V _ (fun j => su V (fun k => ratR.mul (ratR.mul (ratR.mul (ρ k) (s k (t + 1))) (u k y)) (ratR.mul (u' k j) (f (V * 0 + j))))) (fun j hj => ?_), su_swap]
    · refine su_ext V _ _ (fun k _ => ?_)
      rw [su_mul]
      show ratR.mul _ (am V u' k (fun y => f (V * 0 + y))) = _
      generalize am V u' k (fun y => f (V * 0 + y)) = z
      lib_ring
    · have z : V * 0 + j = j := Nat.zero_add j
      rw [z]
      unfold m2
      rw [pick_t _ _ hj, dm_eq V (t + 1) y hy, ratR.mul_comm, ← su_mul]
      refine su_ext V _ _ (fun k _ => ?_)
      dsimp only
      lib_ring
end

/-! ## the rotation of a numbered slice -/

theorem am_ex (V : Nat) (u : Nat → Nat → Q) (k : Nat) (g h : Nat → Q) (e : ∀ y, y < V → g y = h y) : am V u k g = am V u k h :=
  su_ext V _ _ (fun y hy => by rw [e y hy])

section
variable {Y : Type} {s : (Y → Q) → Q} {T R : (Sum Y Y → Q) → Sum Y Y → Q} {lam : Q} (hs : Sm s) (mn : ∀ f : Y → Q, (∀ y, ratO.le ratR.zero (f y)) → ratO.le ratR.zero (s f))
  (hO : Ob (sd s s) (sd s s) T R lam) (hJ : ∀ f k, T (Ji f) k = Ji (T f) k) (V : Nat) (κ : Nat → Sum Y Y) (κ' : Sum Y Y → Nat) (hN : Nm' (sd s s) V κ κ')
  (r : Q) (hr : ratR.mul r lam = ratR.one) (r0 : ratO.le ratR.zero r) (μ : Y → Q) (hμ : ∀ y, ratO.le ratR.zero (μ y)) (c d : Q) (hc : ratR.add (ratR.mul c c) (ratR.mul d d) = ratR.one)

/-- the rotated slice -/
def rt (g : Nat → Q) (y : Nat) : Q := ratR.add (ratR.mul c (g y)) (ratR.mul d (Ji (fun x => g (κ' x)) (κ y)))
/-- the defect -/
def h0 (g : Nat → Q) (y : Nat) : Q := ratR.add (rt κ κ' c d g y) (ratR.neg (g y))
/-- the vectors that see the defect -/
def ud (T : (Sum Y Y → Q) → Sum Y Y → Q) (k j : Nat) : Q := am V (uu T κ κ') k (h0 κ κ' c d (bas j))
/-- the masses -/
def ma (k : Nat) : Q := μ (pl (κ k))

include hN in
theorem h0_v (g : Nat → Q) (y : Nat) (hy : y < V) : h0 κ κ' c d g y = va c d (fun x => g (κ' x)) (κ y) := by
  unfold h0 rt va
  dsimp only
  rw [hN.2.2.1 y hy]
  generalize Ji (fun x => g (κ' x)) (κ y) = w
  generalize g y = z
  lib_ring

theorem ji_l (g : Nat → Q) (hN : Nm' (sd s s) V κ κ') : ∀ k : Sum Y Y, su V (fun j => ratR.mul (g j) (Ji (fun x => bas j (κ' x)) k)) = Ji (fun x => g (κ' x)) k
  | Sum.inl x => by
    show su V (fun j => ratR.mul (g j) (ratR.neg (bas j (κ' (Sum.inr x))))) = ratR.neg (g (κ' (Sum.inr x)))
    rw [su_ext V _ (fun j => ratR.mul (ratR.neg ratR.one) (ratR.mul (g j) (bas j (κ' (Sum.inr x))))) (fun j _ => by
      lib_ring), su_mul, kr _ g V (hN.1 _)]
    generalize g (κ' (Sum.inr x)) = z
    lib_ring
  | Sum.inr x => kr _ g V (hN.1 _)

include hN in
/-- the defect is linear in the slice -/
theorem h0_l (g : Nat → Q) (y : Nat) (hy : y < V) : su V (fun j => ratR.mul (g j) (h0 κ κ' c d (bas j) y)) = h0 κ κ' c d g y := by
  rw [su_ext V _ (fun j => ratR.add (ratR.mul (ratR.add c (ratR.neg ratR.one)) (ratR.mul (g j) (bas j y))) (ratR.mul d (ratR.mul (g j) (Ji (fun x => bas j (κ' x)) (κ y))))) (fun j _ => by
    unfold h0 rt
    generalize Ji (fun x => bas j (κ' x)) (κ y) = w
    generalize bas j y = z
    lib_ring), su_add, su_mul, su_mul, kr y g V hy, ji_l V κ κ' g hN]
  unfold h0 rt
  generalize Ji (fun x => g (κ' x)) (κ y) = w
  generalize g y = z
  lib_ring

include hN in
theorem ud_e (g : Nat → Q) (k : Nat) : am V (ud V κ κ' c d T) k g = am V (uu T κ κ') k (h0 κ κ' c d g) := by
  rw [am_ex V _ k (h0 κ κ' c d g) (fun y => su V (fun j => ratR.mul (g j) (h0 κ κ' c d (bas j) y))) (fun y hy => (h0_l V κ κ' hN c d g y hy).symm)]
  unfold am ud
  rw [su_ext V (fun y => ratR.mul (uu T κ κ' k y) (su V (fun j => ratR.mul (g j) (h0 κ κ' c d (bas j) y)))) (fun y => su V (fun j => ratR.mul (uu T κ κ' k y) (ratR.mul (g j) (h0 κ κ' c d (bas j) y)))) (fun y _ => (su_mul _ _ _).symm), su_swap]
  refine su_ext V _ _ (fun j _ => ?_)
  unfold am
  rw [ratR.mul_comm, ← su_mul]
  refine su_ext V _ _ (fun y _ => ?_)
  generalize uu T κ κ' k y = z
  generalize h0 κ κ' c d (bas j) y = w
  lib_ring

include hO in
theorem t_ml (e : Q) (f : Sum Y Y → Q) (k : Sum Y Y) : T (fun x => ratR.mul e (f x)) k = ratR.mul e (T f k) := by
  have a := hO.lT.ln e f (fun _ => ratR.zero) k
  rw [t_zero hO.lT k] at a
  refine (hO.lT.ex _ _ (fun x => ?_) k).trans (a.trans ?_)
  · lib_ring
  · lib_ring

include hO hJ hN in
/-- **the defect seen by the modes is the defect of the modes** -/
theorem ud_v (g : Nat → Q) (k : Nat) : am V (ud V κ κ' c d T) k g = va c d (T (fun x => g (κ' x))) (κ k) := by
  rw [ud_e V κ κ' hN c d g k, am_e hO V κ κ' hN]
  refine (hO.lT.ex _ (fun x => ratR.add (ratR.mul (ratR.add c (ratR.neg ratR.one)) (g (κ' x))) (ratR.mul d (Ji (fun x => g (κ' x)) x))) (fun x => ?_) (κ k)).trans ?_
  · rw [h0_v V κ κ' hN c d g (κ' x) (hN.1 x)]
    unfold va
    rw [hN.2.1 x]
  · refine (hO.lT.ln _ (fun x => g (κ' x)) (fun x => ratR.mul d (Ji (fun x => g (κ' x)) x)) (κ k)).trans ?_
    unfold va
    rw [t_ml hO d (Ji (fun x => g (κ' x))) (κ k), hJ]

include hs mn hN hc hμ r0 in
/-- the modes together lose something -/
theorem lose (N : Nat) (a : Sum Y Y → Q) :
    ratO.le ratR.zero (su V (fun k => ratR.mul r (ls (sn (ma κ μ k) N N) (sn (ma κ μ k) N 1) (a (κ k)) (va c d a (κ k))))) := by
  have e := hN.2.2.2 (fun k => ratR.mul r (ls (sn (μ (pl k)) N N) (sn (μ (pl k)) N 1) (a k) (va c d a k)))
  refine ratO.le_trans _ _ _ ?_ (R2aAbs.leq ratR ratO _ _ e)
  unfold sd
  rw [← hs.ad]
  refine mn _ (fun y => ?_)
  have g := gain c d hc a y (sn (μ y) N N) (sn (μ y) N 1) (sn_b (μ y) (hμ y) N 1 (Nat.succ_le_succ (Nat.zero_le N))).2
  have q := ratO.mul_nonneg _ _ r0 g
  refine ratO.le_trans _ _ _ q (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.add (ratR.mul r (ls (sn (μ y) N N) (sn (μ y) N 1) (a (Sum.inl y)) (va c d a (Sum.inl y)))) (ratR.mul r (ls (sn (μ y) N N) (sn (μ y) N 1) (a (Sum.inr y)) (va c d a (Sum.inr y))))
  generalize ls (sn (μ y) N N) (sn (μ y) N 1) (a (Sum.inl y)) (va c d a (Sum.inl y)) = p1
  generalize ls (sn (μ y) N N) (sn (μ y) N 1) (a (Sum.inr y)) (va c d a (Sum.inr y)) = p2
  lib_ring

include hs hN hc mn in
/-- |defect|² ≤ 4 |slice|² -/
theorem h0_4 (g : Nat → Q) : ratO.le (su V (fun y => ratR.mul (h0 κ κ' c d g y) (h0 κ κ' c d g y))) (ratR.mul (fo ratR) (su V (fun y => ratR.mul (g y) (g y)))) := by
  have e1 : su V (fun y => ratR.mul (h0 κ κ' c d g y) (h0 κ κ' c d g y)) = su V (fun y => ratR.mul (va c d (fun x => g (κ' x)) (κ y)) (va c d (fun x => g (κ' x)) (κ y))) :=
    su_ext V _ _ (fun y hy => by rw [h0_v V κ κ' hN c d g y hy])
  have e2 : su V (fun y => ratR.mul (g y) (g y)) = su V (fun y => ratR.mul (g (κ' (κ y))) (g (κ' (κ y)))) := su_ext V _ _ (fun y hy => by rw [hN.2.2.1 y hy])
  rw [e1, e2]
  have e := hN.2.2.2 (fun k => ratR.add (ratR.mul (fo ratR) (ratR.mul (g (κ' k)) (g (κ' k)))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (va c d (fun x => g (κ' x)) k) (va c d (fun x => g (κ' x)) k))))
  rw [su_add, su_mul, su_mul] at e
  have p : ratO.le ratR.zero (sd s s (fun k => ratR.add (ratR.mul (fo ratR) (ratR.mul (g (κ' k)) (g (κ' k)))) (ratR.mul (ratR.neg ratR.one) (ratR.mul (va c d (fun x => g (κ' x)) k) (va c d (fun x => g (κ' x)) k))))) := by
    unfold sd
    rw [← hs.ad]
    exact mn _ (fun y => va_4 c d hc (fun x => g (κ' x)) y)
  rw [e] at p
  refine of_cert ratR ratO _ _ _ p ?_
  generalize su V (fun i => ratR.mul (g (κ' (κ i))) (g (κ' (κ i)))) = x1
  generalize su V (fun i => ratR.mul (va c d (fun x => g (κ' x)) (κ i)) (va c d (fun x => g (κ' x)) (κ i))) = x2
  lib_ring

/-! ## the box -/

/-- the moved field of the modes -/
def mv (T : (Sum Y Y → Q) → Sum Y Y → Q) (N : Nat) : (Nat → Nat → Q) → Nat → Nat → Q := md V (uu T κ κ') (ud V κ κ' c d T) (fun _ => r) (fun k => sn (ma κ μ k) N)
/-- its matrix -/
def Mt (T : (Sum Y Y → Q) → Sum Y Y → Q) (N : Nat) : Nat → Nat → Q := m2 V (uu T κ κ') (ud V κ κ' c d T) (fun _ => r) (fun k => sn (ma κ μ k) N)

include hO hN hr in
theorem mv_a (N : Nat) (f : Nat → Nat → Q) (t j : Nat) (hj : j < V) :
    am V (uu T κ κ') j (mv V κ κ' r μ c d T N f t) = ratR.add (am V (uu T κ κ') j (f t)) (ratR.mul (am V (ud V κ κ' c d T) j (f 0)) (sn (ma κ μ j) N t)) := by
  refine (am_add V (uu T κ κ') j (f t) (fun y => su V (fun k => ratR.mul (ratR.mul r (ratR.mul (am V (ud V κ κ' c d T) k (f 0)) (sn (ma κ μ k) N t))) (uu T κ κ' k y)))).trans ?_
  exact congrArg (ratR.add (am V (uu T κ κ') j (f t))) (NumSys.Or hO V κ κ' hN r hr (fun k => ratR.mul (am V (ud V κ κ' c d T) k (f 0)) (sn (ma κ μ k) N t)) j hj)

include hs mn hO hJ hN hr r0 hμ hc in
/-- **the form of the modes does not grow** -/
theorem main (N : Nat) (f : Nat → Nat → Q) (hf : ∀ y, y < V → f (N + 1) y = rt κ κ' c d (f 0) y) :
    ratO.le (bx V (pot V (uu T κ κ') (fun _ => r) (ma κ μ)) (mv V κ κ' r μ c d T N f) N) (bx V (pot V (uu T κ κ') (fun _ => r) (ma κ μ)) f N) := by
  have P := NumSys.P (sm_d hs hs) hO V κ κ' hN r hr
  have s1 : bx V (pot V (uu T κ κ') (fun _ => r) (ma κ μ)) (mv V κ κ' r μ c d T N f) N = su V (fun k => ratR.mul r (fr ratR (ma κ μ k) (fun t => am V (uu T κ κ') k (mv V κ κ' r μ c d T N f t)) N)) := split V _ (fun _ => r) _ P _ N
  have s2 : bx V (pot V (uu T κ κ') (fun _ => r) (ma κ μ)) f N = su V (fun k => ratR.mul r (fr ratR (ma κ μ k) (fun t => am V (uu T κ κ') k (f t)) N)) := split V _ (fun _ => r) _ P _ N
  rw [s1, s2]
  have L := lose hs mn V κ κ' hN r r0 μ hμ c d hc N (T (fun x => f 0 (κ' x)))
  refine of_cert ratR ratO _ _ _ L ?_
  have e : ∀ k, k < V → ratR.mul r (fr ratR (ma κ μ k) (fun t => am V (uu T κ κ') k (mv V κ κ' r μ c d T N f t)) N) =
      ratR.add (ratR.mul r (fr ratR (ma κ μ k) (fun t => am V (uu T κ κ') k (f t)) N))
        (ratR.mul (ratR.neg ratR.one) (ratR.mul r (ls (sn (ma κ μ k) N N) (sn (ma κ μ k) N 1) (T (fun x => f 0 (κ' x)) (κ k)) (va c d (T (fun x => f 0 (κ' x))) (κ k))))) := fun k hk => by
    have q : fr ratR (ma κ μ k) (fun t => am V (uu T κ κ') k (mv V κ κ' r μ c d T N f t)) N =
        fr ratR (ma κ μ k) (fun t => ratR.add (am V (uu T κ κ') k (f t)) (ratR.mul (am V (ud V κ κ' c d T) k (f 0)) (sn (ma κ μ k) N t))) N := by
      rw [fr_su, fr_su]
      refine su_ext _ _ _ (fun t _ => ?_)
      show ratR.add (ratR.mul (ratR.add (am V (uu T κ κ') k (mv V κ κ' r μ c d T N f (t + 1))) (ratR.neg (am V (uu T κ κ') k (mv V κ κ' r μ c d T N f t)))) (ratR.add (am V (uu T κ κ') k (mv V κ κ' r μ c d T N f (t + 1))) (ratR.neg (am V (uu T κ κ') k (mv V κ κ' r μ c d T N f t)))))
        (ratR.mul (ma κ μ k) (ratR.mul (am V (uu T κ κ') k (mv V κ κ' r μ c d T N f t)) (am V (uu T κ κ') k (mv V κ κ' r μ c d T N f t)))) = _
      rw [mv_a hO V κ κ' hN r hr μ c d N f (t + 1) k hk, mv_a hO V κ κ' hN r hr μ c d N f t k hk]
    have hcl : am V (uu T κ κ') k (f (N + 1)) = ratR.add (am V (uu T κ κ') k (f 0)) (am V (ud V κ κ' c d T) k (f 0)) := by
      rw [ud_e V κ κ' hN c d (f 0) k, ← am_add]
      refine am_ex V _ k _ _ (fun y hy => ?_)
      rw [hf y hy]
      unfold h0
      generalize rt κ κ' c d (f 0) y = z
      generalize f 0 y = w
      lib_ring
    rw [q, one (ma κ μ k) (hμ _) N (fun t => am V (uu T κ κ') k (f t)) _ hcl, ud_v hO hJ V κ κ' hN c d (f 0) k, am_e hO V κ κ' hN (f 0) k]
    generalize fr ratR (ma κ μ k) (fun t => am V (uu T κ κ') k (f t)) N = F
    generalize ls (sn (ma κ μ k) N N) (sn (ma κ μ k) N 1) (T (fun x => f 0 (κ' x)) (κ k)) (va c d (T (fun x => f 0 (κ' x))) (κ k)) = G
    lib_ring
  rw [su_ext V (fun k => ratR.mul r (fr ratR (ma κ μ k) (fun t => am V (uu T κ κ') k (mv V κ κ' r μ c d T N f t)) N)) _ e, su_add]
  have e2 : ∀ g : Nat → Q, su V (fun k => ratR.mul (ratR.neg ratR.one) (g k)) = ratR.mul (ratR.neg ratR.one) (su V g) := fun g => su_mul _ _ _
  rw [e2]
  generalize su V (fun k => ratR.mul r (fr ratR (ma κ μ k) (fun t => am V (uu T κ κ') k (f t)) N)) = x1
  generalize su V (fun k => ratR.mul r (ls (sn (ma κ μ k) N N) (sn (ma κ μ k) N 1) (T (fun x => f 0 (κ' x)) (κ k)) (va c d (T (fun x => f 0 (κ' x))) (κ k)))) = x2
  lib_ring

/-- the field closed up by the rotation -/
def tf (N : Nat) (f : Nat → Q) (t : Nat) : Nat → Q := pick (fun y => f (V * t + y)) (rt κ κ' c d (fun y => f (V * 0 + y))) (Nat.decLt t (N + 1))

theorem tf_t (N : Nat) (f : Nat → Q) (t : Nat) (h : t < N + 1) : tf V κ κ' c d N f t = fun y => f (V * t + y) := pick_t _ _ h _
theorem tf_e (N : Nat) (f : Nat → Q) : tf V κ κ' c d N f (N + 1) = rt κ κ' c d (fun y => f (V * 0 + y)) := pick_f _ _ (Nat.lt_irrefl _) _

theorem nn_tf (N : Nat) (f : Nat → Q) : nn V N (tf V κ κ' c d N f) = su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)) := by
  rw [su_blk]
  exact su_ext _ _ _ (fun t ht => by rw [tf_t V κ κ' c d N f t ht])

theorem sn_z (N : Nat) : ∀ k, k < V → (fun k => sn (ma κ μ k) N) k 0 = ratR.zero := fun k _ => sn_0 (ma κ μ k) N

include hO hN hr hμ in
/-- **the moved field is periodic** -/
theorem per (N : Nat) (f : Nat → Q) (t : Nat) (ht : t < N + 2) (y : Nat) (hy : y < V) : mv V κ κ' r μ c d T N (tf V κ κ' c d N f) t y = pf V N (mf (Mt V κ κ' r μ c d T N) f) t y := by
  cases Nat.lt_or_ge t (N + 1) with
  | inl l =>
    rw [pf_t V N _ t l]
    exact (mf_md V N _ _ _ _ (sn_z V κ μ N) (tf V κ κ' c d N f) f (fun t h => tf_t V κ κ' c d N f t h) t y l hy).symm
  | inr l =>
    have e : t = N + 1 := Nat.le_antisymm (Nat.le_of_lt_succ ht) l
    rw [e, pf_e]
    show _ = mf (Mt V κ κ' r μ c d T N) f (V * 0 + y)
    rw [show mf (Mt V κ κ' r μ c d T N) f (V * 0 + y) = f (V * 0 + y) from mf_0 V _ _ _ _ (sn_z V κ μ N) f y hy]
    unfold mv md
    rw [tf_e, tf_t V κ κ' c d N f 0 (Nat.succ_pos N), su_ext V _ (fun k => ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.mul r (am V (uu T κ κ') k (h0 κ κ' c d (fun y => f (V * 0 + y))))) (uu T κ κ' k y))) (fun k _ => by
      show ratR.mul (ratR.mul r (ratR.mul (am V (ud V κ κ' c d T) k (fun y => f (V * 0 + y))) (sn (ma κ μ k) N (N + 1)))) (uu T κ κ' k y) = _
      rw [sn_1 (ma κ μ k) (hμ _) N, ud_e V κ κ' hN c d (fun y => f (V * 0 + y)) k]
      generalize am V (uu T κ κ') k (h0 κ κ' c d (fun y => f (V * 0 + y))) = z
      lib_ring), su_mul, NumSys.Co hO V κ κ' hN r hr (h0 κ κ' c d (fun y => f (V * 0 + y))) y hy]
    unfold h0
    dsimp only
    generalize rt κ κ' c d (fun y => f (V * 0 + y)) y = w
    generalize f (V * 0 + y) = z
    lib_ring

include hs mn hO hN hr r0 hμ hc in
/-- **the shift is bounded, whatever the modes are** -/
theorem hC (N : Nat) (f : Nat → Q) :
    ratO.le (su (V * (N + 1)) (fun i => ratR.mul (mf (Mt V κ κ' r μ c d T N) f i) (mf (Mt V κ κ' r μ c d T N) f i))) (ratR.mul (Cf N) (su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)))) := by
  have P := NumSys.P (sm_d hs hs) hO V κ κ' hN r hr
  have E0 : ∀ g : Nat → Q, ratO.le ratR.zero (su V (fun y => ratR.mul (g y) (g y))) := fun g => su_nn V _ (fun y _ => TwistGap.sq0 ratR ratO _)
  have a : ∀ t, t < N + 1 → ratO.le (su V (fun y => ratR.mul (mf (Mt V κ κ' r μ c d T N) f (V * t + y)) (mf (Mt V κ κ' r μ c d T N) f (V * t + y))))
      (ratR.add (ratR.mul (tw ratR) (su V (fun y => ratR.mul (f (V * t + y)) (f (V * t + y))))) (ratR.mul (ratR.add (fo ratR) (fo ratR)) (su V (fun y => ratR.mul (f (V * 0 + y)) (f (V * 0 + y)))))) := fun t ht => by
    have e1 : su V (fun y => ratR.mul (mf (Mt V κ κ' r μ c d T N) f (V * t + y)) (mf (Mt V κ κ' r μ c d T N) f (V * t + y))) = su V (fun y => ratR.mul (mv V κ κ' r μ c d T N (tf V κ κ' c d N f) t y) (mv V κ κ' r μ c d T N (tf V κ κ' c d N f) t y)) :=
      su_ext V _ _ (fun y hy => by
        rw [show mf (Mt V κ κ' r μ c d T N) f (V * t + y) = mv V κ κ' r μ c d T N (tf V κ κ' c d N f) t y from mf_md V N _ _ _ _ (sn_z V κ μ N) (tf V κ κ' c d N f) f (fun t h => tf_t V κ κ' c d N f t h) t y ht hy])
    have e2 := P (fun y => f (V * t + y))
    have e3 := h0_4 hs mn V κ κ' hN c d hc (fun y => f (V * 0 + y))
    rw [P (h0 κ κ' c d (fun y => f (V * 0 + y)))] at e3
    rw [e1, P (mv V κ κ' r μ c d T N (tf V κ κ' c d N f) t), e2]
    have b : ratO.le (su V (fun k => ratR.mul r (ratR.mul (am V (uu T κ κ') k (mv V κ κ' r μ c d T N (tf V κ κ' c d N f) t)) (am V (uu T κ κ') k (mv V κ κ' r μ c d T N (tf V κ κ' c d N f) t)))))
        (ratR.add (ratR.mul (tw ratR) (su V (fun k => ratR.mul r (ratR.mul (am V (uu T κ κ') k (fun y => f (V * t + y))) (am V (uu T κ κ') k (fun y => f (V * t + y)))))))
          (ratR.mul (tw ratR) (su V (fun k => ratR.mul r (ratR.mul (am V (uu T κ κ') k (h0 κ κ' c d (fun y => f (V * 0 + y)))) (am V (uu T κ κ') k (h0 κ κ' c d (fun y => f (V * 0 + y))))))))) := by
      rw [← su_mul, ← su_mul, ← su_add]
      refine su_le V _ _ (fun k hk => ?_)
      rw [mv_a hO V κ κ' hN r hr μ c d N _ t k hk, tf_t V κ κ' c d N f t ht, tf_t V κ κ' c d N f 0 (Nat.succ_pos N), ud_e V κ κ' hN c d (fun y => f (V * 0 + y)) k]
      obtain ⟨p, q⟩ := sn_b (ma κ μ k) (hμ _) N t (Nat.le_of_lt ht)
      generalize am V (uu T κ κ') k (fun y => f (V * t + y)) = x
      generalize am V (uu T κ κ') k (h0 κ κ' c d (fun y => f (V * 0 + y))) = y
      generalize sn (ma κ μ k) N t = z at p q ⊢
      -- z² ≤ 1
      have z1 : ratO.le ratR.zero (ratR.add ratR.one (ratR.neg (ratR.mul z z))) := by
        have w := nn_add ratR ratO _ _ p (ratO.mul_nonneg _ _ p q)
        rw [show ratR.add ratR.one (ratR.neg (ratR.mul z z)) = ratR.add (ratR.add ratR.one z) (ratR.mul (ratR.add ratR.one z) (ratR.neg z)) from by lib_ring]
        exact w
      have d1 := ratO.mul_nonneg _ _ r0 (TwistGap.sq0 ratR ratO (ratR.add x (ratR.neg (ratR.mul y z))))
      have d2 := ratO.mul_nonneg _ _ r0 (ratO.mul_nonneg _ _ (TwistGap.sq0 ratR ratO y) z1)
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ d1 (nn_add ratR ratO _ _ d2 d2)) ?_
      unfold tw
      lib_ring
    refine ratO.le_trans _ _ _ b ?_
    have t0 : ratO.le ratR.zero (tw ratR) := nn_add ratR ratO _ _ o1 o1
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ t0 (to_sub ratR ratO _ _ e3)) ?_
    generalize su V (fun k => ratR.mul r (ratR.mul (am V (uu T κ κ') k (h0 κ κ' c d (fun y => f (V * 0 + y)))) (am V (uu T κ κ') k (h0 κ κ' c d (fun y => f (V * 0 + y)))))) = x1
    generalize su V (fun k => ratR.mul r (ratR.mul (am V (uu T κ κ') k (fun y => f (V * t + y))) (am V (uu T κ κ') k (fun y => f (V * t + y))))) = x2
    generalize su V (fun y => ratR.mul (f (V * 0 + y)) (f (V * 0 + y))) = x3
    unfold fo tw
    lib_ring
  rw [su_blk, su_blk]
  refine ratO.le_trans _ _ _ (su_le (N + 1) _ _ a) ?_
  rw [su_add, su_mul, ScalRat.su_c]
  have z : ratO.le (su V (fun y => ratR.mul (f (V * 0 + y)) (f (V * 0 + y)))) (su (N + 1) (fun t => su V (fun y => ratR.mul (f (V * t + y)) (f (V * t + y))))) :=
    ModeSum.su_one (N + 1) (fun t => su V (fun y => ratR.mul (f (V * t + y)) (f (V * t + y)))) (fun t _ => E0 (fun y => f (V * t + y))) 0 (Nat.succ_pos N)
  have t0 : ratO.le ratR.zero (tw ratR) := nn_add ratR ratO _ _ o1 o1
  have f0 : ratO.le ratR.zero (fo ratR) := nn_add ratR ratO _ _ t0 t0
  have w := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO o1 (N + 1)) (nn_add ratR ratO _ _ f0 f0)) (to_sub ratR ratO _ _ z)
  refine of_cert ratR ratO _ _ _ w ?_
  unfold Cf
  generalize su V (fun y => ratR.mul (f (V * 0 + y)) (f (V * 0 + y))) = x1
  generalize su (N + 1) (fun t => su V (fun y => ratR.mul (f (V * t + y)) (f (V * t + y)))) = x2
  generalize SU2Char.cN ratR (N + 1) = x3
  lib_ring

set_option maxHeartbeats 4000000 in
include hs mn hO hJ hN hr r0 hμ hc in
/-- **the pivots without a twist in time against those with one** -/
theorem ratio (N : Nat) (A : (Nat → Q) → Q) (ε ν : Q) (ε0 : ratO.le ratR.zero ε) (ν0 : ratO.le ratR.zero ν)
    (A1 : ∀ g, ratO.le (A g) (ratR.add (pot V (uu T κ κ') (fun _ => r) (ma κ μ) g) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y))))))
    (A2 : ∀ g, ratO.le (pot V (uu T κ κ') (fun _ => r) (ma κ μ) g) (ratR.add (A g) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y))))))
    (hν : ∀ f : Nat → Q, ratO.le (su (V * (N + 1)) (fun i => ratR.mul (f i) (f i))) (ratR.mul ν (bx V A (tf V κ κ' c d N f) N)))
    (D E : PD (V * (N + 1))) (hD : Is (V * (N + 1)) D (fun f => bx V A (tf V κ κ' c d N f) N)) (hE : Is (V * (N + 1)) E (fun f => bx V A (pf V N f) N)) :
    ratO.le (pd (V * (N + 1)) E) (ratR.mul (PivGau.pc (ratR.add ratR.one (ratR.mul (ratR.mul ε (ratR.add ratR.one (Cf N))) ν)) (V * (N + 1))) (pd (V * (N + 1)) D)) := by
  have C0 := ScalRat.Cf_nn N
  have R := PivFun.ratio (V * (N + 1)) D E _ _ hD hE (Mt V κ κ' r μ c d T N) [] (fun _ h => nomatch h) _ ν (ratO.mul_nonneg _ _ ε0 (nn_add ratR ratO _ _ o1 C0)) ν0 hν (fun f => by
    show ratO.le (bx V A (pf V N (mf (Mt V κ κ' r μ c d T N) f)) N) (ratR.add (ratR.add (bx V A (tf V κ κ' c d N f) N) ratR.zero) (ratR.mul (ratR.mul ε (ratR.add ratR.one (Cf N))) (su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)))))
    have q1 := bx_le V N A (pot V (uu T κ κ') (fun _ => r) (ma κ μ)) ε A1 (pf V N (mf (Mt V κ κ' r μ c d T N) f))
    rw [nn_pf, ← bx_ext V N (pot V (uu T κ κ') (fun _ => r) (ma κ μ)) (BoxPiv.pot_ext V _ _ _) (mv V κ κ' r μ c d T N (tf V κ κ' c d N f)) (pf V N (mf (Mt V κ κ' r μ c d T N) f))
      (fun t ht y hy => per hO V κ κ' hN r hr μ hμ c d N f t ht y hy)] at q1
    have q2 := bx_le V N (pot V (uu T κ κ') (fun _ => r) (ma κ μ)) A ε A2 (tf V κ κ' c d N f)
    rw [nn_tf] at q2
    have q3 := hC hs mn hO V κ κ' hN r hr r0 μ hμ c d hc N f
    have q4 := main hs mn hO hJ V κ κ' hN r hr r0 μ hμ c d hc N (tf V κ κ' c d N f) (fun y _ => by rw [tf_e, tf_t V κ κ' c d N f 0 (Nat.succ_pos N)])
    generalize bx V (pot V (uu T κ κ') (fun _ => r) (ma κ μ)) (mv V κ κ' r μ c d T N (tf V κ κ' c d N f)) N = b1 at q1 q4
    generalize bx V (pot V (uu T κ κ') (fun _ => r) (ma κ μ)) (tf V κ κ' c d N f) N = b2 at q2 q4
    generalize bx V A (pf V N (mf (Mt V κ κ' r μ c d T N) f)) N = b3 at q1 ⊢
    generalize bx V A (tf V κ κ' c d N f) N = b4 at q2 ⊢
    generalize su (V * (N + 1)) (fun i => ratR.mul (mf (Mt V κ κ' r μ c d T N) f i) (mf (Mt V κ κ' r μ c d T N) f i)) = n1 at q1 q3
    generalize su (V * (N + 1)) (fun i => ratR.mul (f i) (f i)) = n2 at q2 q3 ⊢
    generalize Cf N = C at q3 ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ q1) (to_sub ratR ratO _ _ q2)) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ q4) (ratO.mul_nonneg _ _ ε0 (to_sub ratR ratO _ _ q3)))) ?_
    lib_ring)
  refine ratO.le_trans _ _ _ R (R2aAbs.leq ratR ratO _ _ ?_)
  show ratR.mul (ratR.mul ratR.one _) _ = _
  rw [ratR.one_mul]
end

end TimeTurn
#print axioms TimeTurn.sn_0
#print axioms TimeTurn.sn_r
#print axioms TimeTurn.sn_1
#print axioms TimeTurn.sn_b
#print axioms TimeTurn.one
#print axioms TimeTurn.use_c
#print axioms TimeTurn.gain
#print axioms TimeTurn.va_4
#print axioms TimeTurn.md_0
#print axioms TimeTurn.m2_0
#print axioms TimeTurn.mf_0
#print axioms TimeTurn.mf_md
#print axioms TimeTurn.am_ex
#print axioms TimeTurn.h0_v
#print axioms TimeTurn.ji_l
#print axioms TimeTurn.h0_l
#print axioms TimeTurn.ud_e
#print axioms TimeTurn.t_ml
#print axioms TimeTurn.ud_v
#print axioms TimeTurn.lose
#print axioms TimeTurn.h0_4
#print axioms TimeTurn.mv_a
#print axioms TimeTurn.main
#print axioms TimeTurn.tf_t
#print axioms TimeTurn.tf_e
#print axioms TimeTurn.nn_tf
#print axioms TimeTurn.sn_z
#print axioms TimeTurn.per
#print axioms TimeTurn.hC
#print axioms TimeTurn.ratio

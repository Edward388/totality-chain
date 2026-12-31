/-
  ym/RotPiv — T45, CL1-b3 (Band0, region of BandP, step 47m-15cg): **the product of the pivots does not change under rotations of pairs of variables**.
    Inv      a map φ of the functions keeps the pivots: if F has pivots then F ∘ φ has pivots with the same product
    opp      the opposite order of the variables is such a map (ym/PivRev)
    lower upper   so is x_p ↦ x_p + t x_q, for q < p and for p < q < n
    rot      **so is the rotation (x_p, x_q) ↦ (c x_p − s x_q, s x_p + c x_q)**, c² + s² = 1, for s ≠ 0, as three shears; half turns are two of them (rotm)
  The cells of the box have bases with holonomies in different directions; on one grid their forms differ by a rotation at each link.  With Inv they have the same product
  of the pivots, so the comparison of ym/BoxGau with the doubled box applies to all of them.  This is not carried out here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivRev
import ym.PivCat
import ym.NumSys

namespace RotPiv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain (Pos)
open PivAdd PivMove PivRev
open PivFun (tv tv_ext Is su ms mf ap_tv)
open ModeSum (su_ext su_zero)
open BoxPiv (pick pick_t pick_f)

/-- **a map which keeps the pivots** -/
def Inv (n : Nat) (φ : (Nat → Q) → Nat → Q) : Prop := ∀ (D : PD n) (F : (Nat → Q) → Q), Is n D F → ∃ E : PD n, Is n E (fun f => F (φ f)) ∧ pd n E = pd n D

/-- F sees the variables below n -/
theorem sees (n : Nat) (D : PD n) (F : (Nat → Q) → Q) (h : Is n D F) (f g : Nat → Q) (e : ∀ i, i < n → f i = g i) : F f = F g := by
  rw [← h.2, ← h.2, tv_ext n f g e]

theorem inv_x (n : Nat) (φ ψ : (Nat → Q) → Nat → Q) (h : Inv n φ) (e : ∀ f i, i < n → φ f i = ψ f i) : Inv n ψ := fun D F hD => by
  obtain ⟨E, e1, e2⟩ := h D F hD
  exact ⟨E, ⟨e1.1, fun f => (e1.2 f).trans (sees n D F hD _ _ (e f))⟩, e2⟩

theorem inv_c (n : Nat) (φ ψ : (Nat → Q) → Nat → Q) (h : Inv n φ) (k : Inv n ψ) : Inv n (fun f => φ (ψ f)) := fun D F hD => by
  obtain ⟨E, e1, e2⟩ := h D F hD
  obtain ⟨G, g1, g2⟩ := k E _ e1
  exact ⟨G, g1, g2.trans e2⟩

/-! ## the opposite order -/

/-- n − 1 − i -/
def op : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, 0 => n
  | n + 1, i + 1 => op n i

theorem op_lt : ∀ n i, i < n → op n i < n
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, 0, _ => Nat.lt_succ_self n
  | n + 1, i + 1, h => Nat.lt_succ_of_lt (op_lt n i (Nat.lt_of_succ_lt_succ h))

theorem op_s : ∀ n i, i < n → op (n + 1) i = op n i + 1
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, h => op_s n i (Nat.lt_of_succ_lt_succ h)

theorem op_n : ∀ n, op (n + 1) n = 0
  | 0 => rfl
  | n + 1 => op_n n

theorem op_op : ∀ n i, i < n → op n (op n i) = i
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, 0, _ => op_n n
  | n + 1, i + 1, h => by
    have l := Nat.lt_of_succ_lt_succ h
    show op (n + 1) (op n i) = i + 1
    rw [op_s n _ (op_lt n i l), op_op n i l]

theorem op_mo : ∀ n p q, p < q → q < n → op n q < op n p
  | 0, _, q, _, h => absurd h (Nat.not_lt_zero q)
  | _ + 1, _, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, q + 1, _, h => op_lt n q (Nat.lt_of_succ_lt_succ h)
  | n + 1, p + 1, q + 1, h, k => op_mo n p q (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ k)

def cs (t : Q) (g : Nat → Q) : Nat → Q
  | 0 => t
  | i + 1 => g i

theorem sn_tv (t : Q) (g : Nat → Q) : ∀ n, sn n (tv n g) t = tv (n + 1) (cs t g)
  | 0 => rfl
  | n + 1 => congrArg (fun u => (g n, u)) (sn_tv t g n)

theorem rv_tv (f : Nat → Q) : ∀ n, rv n (tv n f) = tv n (fun i => f (op n i))
  | 0 => rfl
  | n + 1 => by
    show sn n (rv n (tv n f)) (f n) = _
    rw [rv_tv f n, sn_tv]
    exact tv_ext (n + 1) _ _ (fun i _ => by
      cases i with
      | zero => rfl
      | succ i => rfl)

/-- **the opposite order keeps the pivots** -/
theorem opp (n : Nat) : Inv n (fun f i => f (op n i)) := fun D F hD => by
  obtain ⟨E, e1, e2, e3⟩ := rev n D hD.1
  refine ⟨E, ⟨e1, fun f => ?_⟩, e2⟩
  have a := e3 (tv n (fun i => f (op n i)))
  rw [rv_tv, hD.2] at a
  exact (congrArg (S n E) (tv_ext n _ _ (fun i hi => congrArg f (op_op n i hi).symm))).trans a

/-! ## shears -/

/-- x_p ↦ x_p + t x_q -/
def shr (p q : Nat) (t : Q) (f : Nat → Q) (i : Nat) : Q := pick (ratR.add (f p) (ratR.mul t (f q))) (f i) (Nat.decEq i p)

theorem shr_p (p q : Nat) (t : Q) (f : Nat → Q) : shr p q t f p = ratR.add (f p) (ratR.mul t (f q)) := pick_t _ _ rfl _
theorem shr_n (p q : Nat) (t : Q) (f : Nat → Q) (i : Nat) (h : i ≠ p) : shr p q t f i = f i := pick_f _ _ h _

/-- the matrix of one shear -/
def Mt (p q : Nat) (t : Q) (i j : Nat) : Q := pick (pick t ratR.zero (Nat.decEq j q)) ratR.zero (Nat.decEq i p)

theorem su_1 (t : Q) (f : Nat → Q) (q : Nat) : ∀ n, q < n → su n (fun j => ratR.mul (pick t ratR.zero (Nat.decEq j q)) (f j)) = ratR.mul t (f q)
  | 0, h => absurd h (Nat.not_lt_zero q)
  | n + 1, h => by
    show ratR.add (ratR.mul (pick t ratR.zero (Nat.decEq n q)) (f n)) (su n (fun j => ratR.mul (pick t ratR.zero (Nat.decEq j q)) (f j))) = _
    cases Nat.lt_or_ge q n with
    | inl l =>
      rw [su_1 t f q n l, pick_f _ _ (fun e : n = q => absurd l (e ▸ Nat.lt_irrefl n)) (Nat.decEq n q)]
      lib_ring
    | inr l =>
      have e : n = q := Nat.le_antisymm l (Nat.le_of_lt_succ h)
      subst e
      have z : su n (fun j => ratR.mul (pick t ratR.zero (Nat.decEq j n)) (f j)) = ratR.zero := (su_ext n _ (fun _ => ratR.zero) (fun j hj => by
        rw [pick_f _ _ (fun e : j = n => absurd hj (e ▸ Nat.lt_irrefl j)) (Nat.decEq j n)]
        lib_ring)).trans (su_zero n)
      rw [z, pick_t _ _ rfl (Nat.decEq n n)]
      lib_ring

theorem mf_s (p q : Nat) (t : Q) (h : q < p) (f : Nat → Q) (i : Nat) : mf (Mt p q t) f i = shr p q t f i := by
  show ratR.add (f i) (su i (fun j => ratR.mul (Mt p q t i j) (f j))) = _
  cases Nat.decEq i p with
  | isTrue e =>
    subst e
    rw [shr_p, ← su_1 t f q i h]
    exact congrArg (ratR.add (f i)) (su_ext i _ _ (fun j _ => congrArg (fun u => ratR.mul u (f j)) (pick_t _ _ rfl _)))
  | isFalse e =>
    have z : su i (fun j => ratR.mul (Mt p q t i j) (f j)) = ratR.zero := (su_ext i _ (fun _ => ratR.zero) (fun j _ => by
      have k : Mt p q t i j = ratR.zero := pick_f _ _ e _
      rw [k]
      lib_ring)).trans (su_zero i)
    rw [shr_n p q t f i e, z]
    generalize f i = x
    lib_ring

/-- **a shear by an earlier variable** -/
theorem lower (n p q : Nat) (t : Q) (h : q < p) : Inv n (shr p q t) := fun D F hD => by
  refine ⟨mv n (ms (Mt p q t) n) D, ⟨mv_ok n _ D hD.1, fun f => ?_⟩, mv_p n _ D⟩
  rw [mv_s, ap_tv, hD.2]
  exact sees n D F hD _ _ (fun i _ => mf_s p q t h f i)

/-- **a shear by a later variable** -/
theorem upper (n p q : Nat) (t : Q) (h : p < q) (hq : q < n) : Inv n (shr p q t) := by
  have hp := Nat.lt_trans h hq
  refine inv_x n _ _ (inv_c n _ _ (opp n) (inv_c n _ _ (lower n (op n p) (op n q) t (op_mo n p q h hq)) (opp n))) (fun f i hi => ?_)
  show shr (op n p) (op n q) t (fun i => f (op n i)) (op n i) = shr p q t f i
  cases Nat.decEq i p with
  | isTrue e =>
    subst e
    rw [shr_p, shr_p, op_op n i hp, op_op n q hq]
  | isFalse e =>
    rw [shr_n p q t f i e, shr_n _ _ _ _ _ (fun k => e ((op_op n i hi).symm.trans ((congrArg (op n) k).trans (op_op n p hp)))), op_op n i hi]

theorem shear (n p q : Nat) (t : Q) (h : p ≠ q) (hp : p < n) (hq : q < n) : Inv n (shr p q t) := by
  cases Nat.lt_or_ge p q with
  | inl l => exact upper n p q t l hq
  | inr l => exact lower n p q t (Nat.lt_of_le_of_ne l (fun e => h e.symm))

/-! ## rotations -/

/-- **the rotation of two variables** -/
def rt (p q : Nat) (c s : Q) (f : Nat → Q) (i : Nat) : Q :=
  pick (ratR.add (ratR.mul c (f p)) (ratR.neg (ratR.mul s (f q)))) (pick (ratR.add (ratR.mul s (f p)) (ratR.mul c (f q))) (f i) (Nat.decEq i q)) (Nat.decEq i p)

theorem rt_p (p q : Nat) (c s : Q) (f : Nat → Q) : rt p q c s f p = ratR.add (ratR.mul c (f p)) (ratR.neg (ratR.mul s (f q))) := pick_t _ _ rfl _
theorem rt_q (p q : Nat) (c s : Q) (h : p ≠ q) (f : Nat → Q) : rt p q c s f q = ratR.add (ratR.mul s (f p)) (ratR.mul c (f q)) := (pick_f _ _ (fun e => h e.symm) _).trans (pick_t _ _ rfl _)
theorem rt_n (p q : Nat) (c s : Q) (f : Nat → Q) (i : Nat) (h : i ≠ p) (k : i ≠ q) : rt p q c s f i = f i := (pick_f _ _ h _).trans (pick_f _ _ k _)

/-- **a rotation keeps the pivots** -/
theorem rot (n p q : Nat) (h : p ≠ q) (hp : p < n) (hq : q < n) (c s : Q) (e : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one) (s0 : s ≠ ratR.zero) : Inv n (rt p q c s) := by
  have v : ratR.mul s (invQ s) = ratR.one := mul_invQ s s0
  generalize invQ s = w at v
  have h' : q ≠ p := fun k => h k.symm
  have A := shear n p q (ratR.mul (ratR.add c (ratR.neg ratR.one)) w) h hp hq
  refine inv_x n _ _ (inv_c n _ _ A (inv_c n _ _ (shear n q p s h' hq hp) A)) (fun f i _ => ?_)
  -- the coefficients
  have k1 : ratR.mul s (ratR.mul (ratR.add c (ratR.neg ratR.one)) w) = ratR.add c (ratR.neg ratR.one) := by
    refine Eq.trans (b := ratR.mul (ratR.add c (ratR.neg ratR.one)) (ratR.mul s w)) (by lib_ring) ?_
    rw [v]
    lib_ring
  have k2 : ratR.mul (ratR.mul (ratR.add c (ratR.neg ratR.one)) w) (ratR.add ratR.one c) = ratR.neg s := by
    refine Eq.trans (b := ratR.mul w (ratR.add (ratR.add (ratR.mul c c) (ratR.mul s s)) (ratR.neg (ratR.add ratR.one (ratR.mul s s))))) (by lib_ring) ?_
    rw [e]
    refine Eq.trans (b := ratR.neg (ratR.mul s (ratR.mul s w))) (by lib_ring) ?_
    rw [v]
    lib_ring
  generalize ratR.mul (ratR.add c (ratR.neg ratR.one)) w = a at k1 k2 ⊢
  have g1p := shr_p p q a f
  have g1q := shr_n p q a f q h'
  have g2q := shr_p q p s (shr p q a f)
  have g2p := shr_n q p s (shr p q a f) p h
  have eq2 : shr q p s (shr p q a f) q = ratR.add (ratR.mul s (f p)) (ratR.mul c (f q)) := by
    rw [g2q, g1p, g1q]
    refine Eq.trans (b := ratR.add (ratR.mul s (f p)) (ratR.mul (ratR.add ratR.one (ratR.mul s a)) (f q))) ?_ ?_
    · generalize f p = x
      generalize f q = y
      lib_ring
    · rw [k1]
      generalize f p = x
      generalize f q = y
      lib_ring
  show shr p q a (shr q p s (shr p q a f)) i = rt p q c s f i
  cases Nat.decEq i p with
  | isTrue e1 =>
    subst e1
    rw [shr_p, rt_p, eq2, g2p, g1p]
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one (ratR.mul s a)) (f i)) (ratR.mul (ratR.mul a (ratR.add ratR.one c)) (f q))) ?_ ?_
    · generalize f i = x
      generalize f q = y
      lib_ring
    · rw [k1, k2]
      generalize f i = x
      generalize f q = y
      lib_ring
  | isFalse e1 =>
    rw [shr_n p q a _ i e1]
    cases Nat.decEq i q with
    | isTrue e2 =>
      subst e2
      rw [eq2, rt_q p i c s h]
    | isFalse e2 =>
      rw [shr_n q p s _ i e2, shr_n p q a _ i e1, rt_n p q c s f i e1 e2]

/-- the half turn -/
theorem rotm (n p q : Nat) (h : p ≠ q) (hp : p < n) (hq : q < n) : Inv n (rt p q (ratR.neg ratR.one) ratR.zero) := by
  have R := rot n p q h hp hq ratR.zero ratR.one (by lib_ring) (HomPos.pos_ge _ (ratO.le_refl _)).2
  refine inv_x n _ _ (inv_c n _ _ R R) (fun f i _ => ?_)
  show rt p q ratR.zero ratR.one (rt p q ratR.zero ratR.one f) i = _
  cases Nat.decEq i p with
  | isTrue e1 =>
    subst e1
    rw [rt_p, rt_p, rt_p, rt_q i q _ _ h]
    generalize f i = x
    generalize f q = y
    lib_ring
  | isFalse e1 =>
    cases Nat.decEq i q with
    | isTrue e2 =>
      subst e2
      rw [rt_q p i _ _ h, rt_q p i _ _ h, rt_q p i _ _ h, rt_p]
      generalize f i = x
      generalize f p = y
      lib_ring
    | isFalse e2 => rw [rt_n p q _ _ _ i e1 e2, rt_n p q _ _ _ i e1 e2, rt_n p q _ _ _ i e1 e2]

end RotPiv
#print axioms RotPiv.sees
#print axioms RotPiv.inv_x
#print axioms RotPiv.inv_c
#print axioms RotPiv.op_lt
#print axioms RotPiv.op_s
#print axioms RotPiv.op_n
#print axioms RotPiv.op_op
#print axioms RotPiv.op_mo
#print axioms RotPiv.sn_tv
#print axioms RotPiv.rv_tv
#print axioms RotPiv.opp
#print axioms RotPiv.shr_p
#print axioms RotPiv.shr_n
#print axioms RotPiv.su_1
#print axioms RotPiv.mf_s
#print axioms RotPiv.lower
#print axioms RotPiv.upper
#print axioms RotPiv.shear
#print axioms RotPiv.rt_p
#print axioms RotPiv.rt_q
#print axioms RotPiv.rt_n
#print axioms RotPiv.rot
#print axioms RotPiv.rotm

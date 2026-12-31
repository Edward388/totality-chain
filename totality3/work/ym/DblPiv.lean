/-
  ym/DblPiv — T45, CL1-b3 (Band0, region of BandP, step 47m-15az): the pivots of a form on two copies which splits into a sum and a difference part.
    scal    the pivots of c F are those of F times c
    split   if F(φ, φ + 2 z) = 2 P(φ + z) + 2 A(z), then **∏p(F) = ∏p(P) ∏p(A)**, without a constant
    free    the product of the pivots does not depend on the numbering of the variables
  For the box doubled in time P is the periodic and A the antiperiodic form.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TreeLink
import ym.GoodPt

namespace DblPiv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain (Pos)
open PivAdd (PD pd ok S Vc ev)
open PivFun (tv su Is mf)
open ModeSum (su_ext su_mul su_zero)
open BoxPiv (pick pick_t pick_f)
open GaugePiv (tri rt rt_1 rt_2 rt_m rt_i)
open NumSys (Nm' bas)

/-- 2 a -/
def t2 (a : Q) : Q := ratR.add a a

/-! ## multiples -/

def sl (c : Q) : (n : Nat) → PD n → PD n
  | 0, _ => ()
  | n + 1, D => ((ratR.mul c D.1.1, D.1.2), sl c n D.2)

theorem sl_ok (c : Q) (hc : Pos ratR ratO c) : ∀ (n : Nat) (D : PD n), ok n D → ok n (sl c n D)
  | 0, _, _ => trivial
  | n + 1, D, h => ⟨HomPos.pos_mul _ _ hc h.1, sl_ok c hc n D.2 h.2⟩

theorem sl_s (c : Q) : ∀ (n : Nat) (D : PD n) (x : Vc n), S n (sl c n D) x = ratR.mul c (S n D x)
  | 0, _, _ => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring
  | n + 1, D, x => by
    show ratR.add (ratR.mul (ratR.mul c D.1.1) (ratR.mul (ratR.add x.1 (ev n D.1.2 x.2)) (ratR.add x.1 (ev n D.1.2 x.2)))) (S n (sl c n D.2) x.2) =
      ratR.mul c (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add x.1 (ev n D.1.2 x.2)) (ratR.add x.1 (ev n D.1.2 x.2)))) (S n D.2 x.2))
    rw [sl_s c n D.2 x.2]
    generalize S n D.2 x.2 = z
    generalize ratR.add x.1 (ev n D.1.2 x.2) = w
    generalize D.1.1 = p
    lib_ring

theorem sl_p (c : Q) : ∀ (n : Nat) (D : PD n), pd n (sl c n D) = ratR.mul (PivGau.pc c n) (pd n D)
  | 0, _ => (ratR.one_mul _).symm
  | n + 1, D => by
    show ratR.mul (ratR.mul c D.1.1) (pd n (sl c n D.2)) = ratR.mul (ratR.mul c (PivGau.pc c n)) (ratR.mul D.1.1 (pd n D.2))
    rw [sl_p c n D.2]
    generalize pd n D.2 = z
    generalize PivGau.pc c n = w
    generalize D.1.1 = p
    lib_ring

/-- **a multiple of a form** -/
theorem scal (n : Nat) (c : Q) (hc : Pos ratR ratO c) (D : PD n) (F : (Nat → Q) → Q) (h : Is n D F) : Is n (sl c n D) (fun f => ratR.mul c (F f)) :=
  ⟨sl_ok c hc n D h.1, fun f => by rw [sl_s, h.2]⟩

theorem ev_m (c : Q) (f : Nat → Q) : ∀ (n : Nat) (v : Vc n), ev n v (tv n (fun i => ratR.mul c (f i))) = ratR.mul c (ev n v (tv n f))
  | 0, _ => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring
  | n + 1, v => by
    show ratR.add (ratR.mul v.1 (ratR.mul c (f n))) (ev n v.2 (tv n (fun i => ratR.mul c (f i)))) = ratR.mul c (ratR.add (ratR.mul v.1 (f n)) (ev n v.2 (tv n f)))
    rw [ev_m c f n v.2]
    generalize ev n v.2 (tv n f) = z
    generalize v.1 = w
    lib_ring

theorem s_m (c : Q) (f : Nat → Q) : ∀ (n : Nat) (D : PD n), S n D (tv n (fun i => ratR.mul c (f i))) = ratR.mul (ratR.mul c c) (S n D (tv n f))
  | 0, _ => by
    show ratR.zero = ratR.mul (ratR.mul c c) ratR.zero
    lib_ring
  | n + 1, D => by
    show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.mul c (f n)) (ev n D.1.2 (tv n (fun i => ratR.mul c (f i))))) (ratR.add (ratR.mul c (f n)) (ev n D.1.2 (tv n (fun i => ratR.mul c (f i))))))) (S n D.2 (tv n (fun i => ratR.mul c (f i)))) =
      ratR.mul (ratR.mul c c) (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (f n) (ev n D.1.2 (tv n f))) (ratR.add (f n) (ev n D.1.2 (tv n f))))) (S n D.2 (tv n f)))
    rw [ev_m, s_m c f n D.2]
    generalize S n D.2 (tv n f) = z
    generalize ev n D.1.2 (tv n f) = w
    generalize D.1.1 = p
    lib_ring

theorem pc_1 (c d : Q) (h : ratR.mul c d = ratR.one) : ∀ n, ratR.mul (PivGau.pc c n) (PivGau.pc d n) = ratR.one
  | 0 => ratR.one_mul _
  | n + 1 => by
    show ratR.mul (ratR.mul c (PivGau.pc c n)) (ratR.mul d (PivGau.pc d n)) = ratR.one
    refine Eq.trans (b := ratR.mul (ratR.mul c d) (ratR.mul (PivGau.pc c n) (PivGau.pc d n))) ?_ ?_
    · generalize PivGau.pc c n = x
      generalize PivGau.pc d n = y
      lib_ring
    · rw [h, pc_1 c d h n]
      exact ratR.one_mul _

/-! ## the splitting -/

/-- the matrix of (x, y) ↦ (x, y + x) -/
def dbM (N k l : Nat) : Q := pick ratR.zero (bas (k - N) l) (Nat.decLt k N)

theorem db_1 (N : Nat) (f : Nat → Q) (i : Nat) (hi : i < N) : mf (dbM N) f i = f i := by
  unfold mf
  rw [su_ext i _ (fun _ => ratR.zero) (fun j _ => by
    have q : dbM N i j = ratR.zero := pick_t _ _ hi _
    rw [q]
    generalize f j = z
    lib_ring), su_zero]
  generalize f i = z
  lib_ring

theorem db_2 (N : Nat) (f : Nat → Q) (i : Nat) (hi : i < N) : mf (dbM N) f (N + i) = ratR.add (f (N + i)) (f i) := by
  unfold mf
  rw [su_ext (N + i) _ (fun j => ratR.mul (bas i j) (f j)) (fun j _ => by
    have q : dbM N (N + i) j = bas (N + i - N) j := pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right N i)) _
    rw [q, PivCat.sb_ad]), RootUp.bas_su (N + i) i (Nat.lt_of_lt_of_le hi (Nat.le_add_right N i)) f]

/-- **the pivots of the doubled form** -/
theorem split (N : Nat) (P A F : (Nat → Q) → Q) (DP DA : PD N) (D : PD (N + N)) (hP : Is N DP P) (hA : Is N DA A) (hD : Is (N + N) D F)
    (H : ∀ f φ z : Nat → Q, (∀ i, i < N → f i = φ i) → (∀ i, i < N → f (N + i) = ratR.add (φ i) (ratR.add (z i) (z i))) → F f = ratR.add (t2 (P (fun i => ratR.add (φ i) (z i)))) (t2 (A z))) :
    pd (N + N) D = ratR.mul (pd N DP) (pd N DA) := by
  obtain ⟨h, ph, eh⟩ := GoodPt.hlf ratR.one (HomPos.pos_ge _ (ratO.le_refl _))
  have p2 : Pos ratR ratO (ratR.add ratR.one ratR.one) := HomPos.pos_ge _ (UVRec.of_cert ratR ratO _ _ _ RootLow.o1 (by lib_ring))
  have e2 : ratR.mul (ratR.add ratR.one ratR.one) h = ratR.one := Eq.trans (by lib_ring) eh
  obtain ⟨E1, a1, a2⟩ := tri (N + N) D F hD (dbM N)
  obtain ⟨E2, b1, b2, b3⟩ := PivPer.all (N + N) (rt N N) (rt_m N N) (rt_i N N) E1 a1.1
  obtain ⟨EX, hX, eX⟩ := PivCat.cat N N (fun i j => ratR.mul h (bas i j)) _ _ _ _ (scal N _ p2 DP P hP) (scal N h ph DA A hA)
  have u := PivCat.uniq (N + N) E2 EX (fun f => F (mf (dbM N) (fun i => f (rt N N i)))) _ ⟨b1, fun f => (b2 f).trans (a1.2 _)⟩ hX (fun f => by
    have hy : ∀ i, ratR.add (ratR.mul h (f i)) (ratR.mul h (f i)) = f i := fun i => by
      refine Eq.trans (b := ratR.mul (ratR.add h h) (f i)) (by lib_ring) ?_
      rw [eh]
      exact ratR.one_mul _
    show F (mf (dbM N) (fun i => f (rt N N i))) = _
    rw [H (mf (dbM N) (fun i => f (rt N N i))) (fun i => f (N + i)) (fun i => ratR.mul h (f i)) (fun i hi => (db_1 N _ i hi).trans (congrArg f (rt_1 N N i hi))) (fun i hi => by
      rw [db_2 N _ i hi, rt_1 N N i hi, rt_2 N N i, hy i]
      exact ratR.add_comm _ _)]
    have s1 : P (PivCat.mx N (fun i j => ratR.mul h (bas i j)) f) = P (fun i => ratR.add (f (N + i)) (ratR.mul h (f i))) := PivSum.sees N DP P hP _ _ (fun i hi => by
      show ratR.add (f (N + i)) (su N (fun j => ratR.mul (ratR.mul h (bas i j)) (f j))) = _
      rw [su_ext N _ (fun j => ratR.mul h (ratR.mul (bas i j) (f j))) (fun j _ => ratR.mul_assoc _ _ _), su_mul, RootUp.bas_su N i hi f])
    have s2 : A (fun i => ratR.mul h (f i)) = ratR.mul (ratR.mul h h) (A f) := by rw [← hA.2, ← hA.2, s_m]
    rw [s1, s2]
    generalize P (fun i => ratR.add (f (N + i)) (ratR.mul h (f i))) = x
    generalize A f = y
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one ratR.one) x) (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) h) h) y)) ?_ ?_
    · unfold t2
      lib_ring
    · rw [e2, ratR.one_mul])
  rw [← a2, ← b3, u, eX, sl_p, sl_p]
  refine Eq.trans (b := ratR.mul (ratR.mul (PivGau.pc (ratR.add ratR.one ratR.one) N) (PivGau.pc h N)) (ratR.mul (pd N DP) (pd N DA))) ?_ ?_
  · generalize PivGau.pc (ratR.add ratR.one ratR.one) N = x1
    generalize PivGau.pc h N = x2
    lib_ring
  · rw [pc_1 _ _ e2 N]
    exact ratR.one_mul _

/-- **any numbering** -/
theorem free {X : Type} {s : (X → Q) → Q} {V : Nat} {κ ν : Nat → X} {κ' ν' : X → Nat} (h : Nm' s V κ κ') (k : Nm' s V ν ν') (F : (X → Q) → Q) (hF : ∀ f g : X → Q, (∀ x, f x = g x) → F f = F g)
    (D E : PD V) (hD : Is V D (fun f => F (fun x => f (κ' x)))) (hE : Is V E (fun f => F (fun x => f (ν' x)))) : pd V E = pd V D := by
  refine PivPer.per V D E _ (fun i => ν' (κ i)) (fun i _ => k.1 _) (fun i j hi hj e => ?_) hD ⟨hE.1, fun f => (hE.2 f).trans (hF _ _ (fun x => ?_))⟩
  · have a := congrArg (fun m => κ' (ν m)) e
    rw [k.2.1, k.2.1, h.2.2.1 i hi, h.2.2.1 j hj] at a
    exact a
  · show f (ν' x) = f (ν' (κ (κ' x)))
    rw [h.2.1]

end DblPiv
#print axioms DblPiv.sl_ok
#print axioms DblPiv.sl_s
#print axioms DblPiv.sl_p
#print axioms DblPiv.scal
#print axioms DblPiv.ev_m
#print axioms DblPiv.s_m
#print axioms DblPiv.pc_1
#print axioms DblPiv.db_1
#print axioms DblPiv.db_2
#print axioms DblPiv.split
#print axioms DblPiv.free

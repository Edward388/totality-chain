/-
  stmt/clay/SuppSU2 — T45C-c2: the support axiom of HaarOK SU2 haarSU2: the Haar integral of q · f vanishes for every
  equation f of SU2 (haar_supp).  Tool: the shifted moment functional momL u p = Σ c · momS3 (u + counts of m) over the
  terms (c, m) of p; it is multiplicative up to shifts (momL_mul, mulF_mul), so Z (subst s f) ⇒ Z (subst s (q · f))
  (subst_mul_zero).  Each equation f of SU2 becomes, after the quaternion substitution, either 0 or a² + b² + c² + d² − 1
  (computed exactly by the kernel, e0 .. e9), and the latter has all shifted moments 0 by MomRec.mom_rec.
  Lean 4 core only, no axioms.
-/
import stmt.clay.HaarSU2
import stmt.clay.MomRec
import lib.SqrtLip

namespace Open.YangMillsC.SuppSU2

open LibRat Open.YangMills Open.YangMillsC LibRing Open.YangMillsC.MomRec

/-- a shift vector of four counts -/
structure W4 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def sh (u : W4) (m : List Nat) : W4 := ⟨u.a + cntN 0 m, u.b + cntN 1 m, u.c + cntN 2 m, u.d + cntN 3 m⟩

def M (w : W4) : Q := momS3 w.a w.b w.c w.d

/-- the shifted moment functional -/
def momL (u : W4) : MP → Q
  | [] => zeroQ
  | (c, m) :: r => addQ (mulQ c (M (sh u m))) (momL u r)

def Z (p : MP) : Prop := ∀ u, momL u p = zeroQ

def mulF (u : W4) : MP → MP → Q
  | [], _ => zeroQ
  | (c, m) :: r, q => addQ (mulQ c (momL (sh u m) q)) (mulF u r q)

theorem app_assoc {α : Type} : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc a b c)

theorem zadd : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zadd n)

theorem nassoc (a b : Nat) : ∀ c : Nat, a + (b + c) = a + b + c
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nassoc a b c)

theorem cnt_app (k : Nat) : ∀ (m n : List Nat), cntN k (m ++ n) = cntN k m + cntN k n
  | [], n => (zadd _).symm
  | v :: m, n => by
    show cond (Nat.beq v k) 1 0 + cntN k (m ++ n) = (cond (Nat.beq v k) 1 0 + cntN k m) + cntN k n
    rw [cnt_app k m n, nassoc]

theorem sh_app (u : W4) (m n : List Nat) : sh (sh u m) n = sh u (m ++ n) := by
  show W4.mk (u.a + cntN 0 m + cntN 0 n) (u.b + cntN 1 m + cntN 1 n) (u.c + cntN 2 m + cntN 2 n) (u.d + cntN 3 m + cntN 3 n) =
    W4.mk (u.a + cntN 0 (m ++ n)) (u.b + cntN 1 (m ++ n)) (u.c + cntN 2 (m ++ n)) (u.d + cntN 3 (m ++ n))
  rw [cnt_app, cnt_app, cnt_app, cnt_app, nassoc, nassoc, nassoc, nassoc]

def w0 : W4 := ⟨0, 0, 0, 0⟩

theorem momP_eq : ∀ p, momP p = momL w0 p
  | [] => rfl
  | (c, m) :: r => by
    show ratR.add (ratR.mul c (momS3 (cntN 0 m) (cntN 1 m) (cntN 2 m) (cntN 3 m))) (momP r) =
      ratR.add (ratR.mul c (momS3 (0 + cntN 0 m) (0 + cntN 1 m) (0 + cntN 2 m) (0 + cntN 3 m))) (momL w0 r)
    rw [zadd, zadd, zadd, zadd, momP_eq r]

theorem momL_app (u : W4) : ∀ (p q : MP), momL u (p ++ q) = addQ (momL u p) (momL u q)
  | [], q => by show momL u q = ratR.add ratR.zero (momL u q); lib_ring
  | (c, m) :: r, q => by
    show ratR.add (ratR.mul c (M (sh u m))) (momL u (r ++ q)) =
      ratR.add (ratR.add (ratR.mul c (M (sh u m))) (momL u r)) (momL u q)
    rw [momL_app u r q]
    show ratR.add (ratR.mul c (M (sh u m))) (ratR.add (momL u r) (momL u q)) = _
    lib_ring

theorem momL_scale (u : W4) (c : Q) (m : List Nat) : ∀ (p : MP), momL u (mpScale c m p) = mulQ c (momL (sh u m) p)
  | [] => by show ratR.zero = ratR.mul c ratR.zero; lib_ring
  | (d, n) :: r => by
    show ratR.add (ratR.mul (ratR.mul c d) (M (sh u (m ++ n)))) (momL u (mpScale c m r)) =
      ratR.mul c (ratR.add (ratR.mul d (M (sh (sh u m) n))) (momL (sh u m) r))
    rw [momL_scale u c m r, ← sh_app]
    show ratR.add (ratR.mul (ratR.mul c d) (M (sh (sh u m) n))) (ratR.mul c (momL (sh u m) r)) = _
    lib_ring

theorem momL_mul (u : W4) : ∀ (p q : MP), momL u (mpMul p q) = mulF u p q
  | [], _ => rfl
  | (c, m) :: r, q => by
    show momL u (mpScale c m q ++ mpMul r q) = _
    rw [momL_app, momL_scale, momL_mul u r q]
    rfl

theorem mulF_nil (u : W4) : ∀ (p : MP), mulF u p [] = zeroQ
  | [] => rfl
  | (c, m) :: r => by
    show ratR.add (ratR.mul c ratR.zero) (mulF u r []) = ratR.zero
    rw [mulF_nil u r]; show ratR.add (ratR.mul c ratR.zero) ratR.zero = ratR.zero; lib_ring

theorem mulF_zero {q : MP} (hq : Z q) (u : W4) : ∀ (p : MP), mulF u p q = zeroQ
  | [] => rfl
  | (c, m) :: r => by
    show ratR.add (ratR.mul c (momL (sh u m) q)) (mulF u r q) = ratR.zero
    rw [hq (sh u m), mulF_zero hq u r]; show ratR.add (ratR.mul c ratR.zero) ratR.zero = ratR.zero; lib_ring

theorem mulF_congr {q q' : MP} (h : ∀ u, momL u q = momL u q') (u : W4) : ∀ (p : MP), mulF u p q = mulF u p q'
  | [] => rfl
  | (c, m) :: r => by
    show ratR.add (ratR.mul c (momL (sh u m) q)) (mulF u r q) = ratR.add (ratR.mul c (momL (sh u m) q')) (mulF u r q')
    rw [h, mulF_congr h u r]

theorem mulF_app_r (u : W4) (q1 q2 : MP) : ∀ (p : MP), mulF u p (q1 ++ q2) = addQ (mulF u p q1) (mulF u p q2)
  | [] => by show ratR.zero = ratR.add ratR.zero ratR.zero; lib_ring
  | (c, m) :: r => by
    show ratR.add (ratR.mul c (momL (sh u m) (q1 ++ q2))) (mulF u r (q1 ++ q2)) =
      ratR.add (ratR.add (ratR.mul c (momL (sh u m) q1)) (mulF u r q1)) (ratR.add (ratR.mul c (momL (sh u m) q2)) (mulF u r q2))
    rw [momL_app, mulF_app_r u q1 q2 r]
    show ratR.add (ratR.mul c (ratR.add (momL (sh u m) q1) (momL (sh u m) q2))) (ratR.add (mulF u r q1) (mulF u r q2)) = _
    lib_ring

theorem mulF_scale_r (u : W4) (d : Q) (q : MP) : ∀ (p : MP), mulF u p (mpScale d [] q) = mulQ d (mulF u p q)
  | [] => by show ratR.zero = ratR.mul d ratR.zero; lib_ring
  | (c, m) :: r => by
    show ratR.add (ratR.mul c (momL (sh u m) (mpScale d [] q))) (mulF u r (mpScale d [] q)) =
      ratR.mul d (ratR.add (ratR.mul c (momL (sh u m) q)) (mulF u r q))
    rw [momL_scale, mulF_scale_r u d q r]
    show ratR.add (ratR.mul c (ratR.mul d (momL (sh u m) q))) (ratR.mul d (mulF u r q)) = _
    lib_ring

theorem mulF_app_l (u : W4) (q : MP) : ∀ (p1 p2 : MP), mulF u (p1 ++ p2) q = addQ (mulF u p1 q) (mulF u p2 q)
  | [], p2 => by show mulF u p2 q = ratR.add ratR.zero (mulF u p2 q); lib_ring
  | (c, m) :: r, p2 => by
    show ratR.add (ratR.mul c (momL (sh u m) q)) (mulF u (r ++ p2) q) =
      ratR.add (ratR.add (ratR.mul c (momL (sh u m) q)) (mulF u r q)) (mulF u p2 q)
    rw [mulF_app_l u q r p2]
    show ratR.add (ratR.mul c (momL (sh u m) q)) (ratR.add (mulF u r q) (mulF u p2 q)) = _
    lib_ring

theorem mulF_scale_l (u : W4) (c : Q) (m : List Nat) (q : MP) :
    ∀ (p : MP), mulF u (mpScale c m p) q = mulQ c (mulF (sh u m) p q)
  | [] => by show ratR.zero = ratR.mul c ratR.zero; lib_ring
  | (d, n) :: r => by
    show ratR.add (ratR.mul (ratR.mul c d) (momL (sh u (m ++ n)) q)) (mulF u (mpScale c m r) q) =
      ratR.mul c (ratR.add (ratR.mul d (momL (sh (sh u m) n) q)) (mulF (sh u m) r q))
    rw [mulF_scale_l u c m q r, ← sh_app]
    show ratR.add (ratR.mul (ratR.mul c d) (momL (sh (sh u m) n) q)) (ratR.mul c (mulF (sh u m) r q)) = _
    lib_ring

/-- associativity of the product under the moment functional -/
theorem mulF_mul (B C : MP) : ∀ (A : MP) (u : W4), mulF u (mpMul A B) C = mulF u A (mpMul B C)
  | [], _ => rfl
  | (c, m) :: r, u => by
    show mulF u (mpScale c m B ++ mpMul r B) C = ratR.add (ratR.mul c (momL (sh u m) (mpMul B C))) (mulF u r (mpMul B C))
    rw [mulF_app_l, mulF_scale_l, momL_mul, mulF_mul B C r u]
    rfl

theorem substMono_app (s : Nat → MP) : ∀ (m n : List Nat) (u : W4),
    momL u (substMono s (m ++ n)) = momL u (mpMul (substMono s m) (substMono s n))
  | [], n, u => by
    rw [momL_mul]
    show momL u (substMono s n) = ratR.add (ratR.mul ratR.one (momL u (substMono s n))) ratR.zero
    lib_ring
  | v :: m, n, u => by
    show momL u (mpMul (s v) (substMono s (m ++ n))) = momL u (mpMul (mpMul (s v) (substMono s m)) (substMono s n))
    rw [momL_mul, momL_mul, mulF_congr (substMono_app s m n), mulF_mul]

theorem subst_app (s : Nat → MP) : ∀ (p q : MP), subst s (p ++ q) = subst s p ++ subst s q
  | [], _ => rfl
  | (c, m) :: r, q => by
    show mpAdd (mpScale c [] (substMono s m)) (subst s (r ++ q)) =
      mpAdd (mpScale c [] (substMono s m)) (subst s r) ++ subst s q
    rw [subst_app s r q]
    exact (app_assoc _ _ _).symm

theorem subst_scale (s : Nat → MP) (c : Q) (m : List Nat) (u : W4) : ∀ (f : MP),
    momL u (subst s (mpScale c m f)) = mulQ c (momL u (mpMul (substMono s m) (subst s f)))
  | [] => by
    show momL u [] = mulQ c (momL u (mpMul (substMono s m) []))
    rw [momL_mul, mulF_nil]
    show ratR.zero = ratR.mul c ratR.zero; lib_ring
  | (d, n) :: r => by
    show momL u (mpScale (mulQ c d) [] (substMono s (m ++ n)) ++ subst s (mpScale c m r)) =
      mulQ c (momL u (mpMul (substMono s m) (mpScale d [] (substMono s n) ++ subst s r)))
    rw [momL_app, momL_scale, subst_scale s c m u r]
    show ratR.add (ratR.mul (ratR.mul c d) (momL u (substMono s (m ++ n)))) (ratR.mul c (momL u (mpMul (substMono s m) (subst s r)))) = _
    rw [substMono_app, momL_mul, momL_mul, momL_mul, mulF_app_r, mulF_scale_r]
    show ratR.add (ratR.mul (ratR.mul c d) (mulF u (substMono s m) (substMono s n))) (ratR.mul c (mulF u (substMono s m) (subst s r))) =
      ratR.mul c (ratR.add (ratR.mul d (mulF u (substMono s m) (substMono s n))) (mulF u (substMono s m) (subst s r)))
    lib_ring

/-- the moments of subst s f vanish ⇒ the moments of subst s (q · f) vanish -/
theorem subst_mul_zero (s : Nat → MP) {f : MP} (hf : Z (subst s f)) : ∀ (q : MP), Z (subst s (mpMul q f))
  | [] => fun _ => rfl
  | (c, m) :: r => fun u => by
    show momL u (subst s (mpScale c m f ++ mpMul r f)) = zeroQ
    rw [subst_app, momL_app, subst_scale, subst_mul_zero s hf r u, momL_mul, mulF_zero hf]
    show ratR.add (ratR.mul c ratR.zero) ratR.zero = ratR.zero; lib_ring

def nthL : List MP → Nat → MP
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, n + 1 => nthL l n

theorem e0 : subst quatSub (nthL SU2.all 0) = ([(oneQ, [0, 0]), (oneQ, [1, 1]), (oneQ, [2, 2]), (oneQ, [3, 3]), (negQ oneQ, [])] : MP) := by decide +kernel

theorem z0 : Z (subst quatSub (nthL SU2.all 0)) := by
  rw [e0]
  intro u
  cases u with
  | mk a0 a1 a2 a3 =>
    show ratR.add (ratR.mul (ratR.one) (momS3 (a0 + 2) a1 a2 a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 (a1 + 2) a2 a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 a1 (a2 + 2) a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 a1 a2 (a3 + 2))) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 a0 a1 a2 a3)) (ratR.zero))))) = ratR.zero
    have r : ratR.add (ratR.add (momS3 (a0 + 2) a1 a2 a3) (momS3 a0 (a1 + 2) a2 a3)) (ratR.add (momS3 a0 a1 (a2 + 2) a3) (momS3 a0 a1 a2 (a3 + 2))) = momS3 a0 a1 a2 a3 := mom_rec a0 a1 a2 a3
    rw [← r]
    lib_ring

theorem e1 : subst quatSub (nthL SU2.all 1) = ([(oneQ, [0, 1]), (negQ oneQ, [1, 0]), (negQ oneQ, [2, 3]), (oneQ, [3, 2])] : MP) := by decide +kernel

theorem z1 : Z (subst quatSub (nthL SU2.all 1)) := by
  rw [e1]
  intro u
  cases u with
  | mk a0 a1 a2 a3 =>
    show ratR.add (ratR.mul (ratR.one) (momS3 (a0 + 1) (a1 + 1) a2 a3)) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 (a0 + 1) (a1 + 1) a2 a3)) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 a0 a1 (a2 + 1) (a3 + 1))) (ratR.add (ratR.mul (ratR.one) (momS3 a0 a1 (a2 + 1) (a3 + 1))) (ratR.zero)))) = ratR.zero
    lib_ring

theorem e2 : subst quatSub (nthL SU2.all 2) = ([(oneQ, [0, 2]), (oneQ, [1, 3]), (negQ oneQ, [2, 0]), (negQ oneQ, [3, 1]), (zeroQ, [])] : MP) := by decide +kernel

theorem z2 : Z (subst quatSub (nthL SU2.all 2)) := by
  rw [e2]
  intro u
  cases u with
  | mk a0 a1 a2 a3 =>
    show ratR.add (ratR.mul (ratR.one) (momS3 (a0 + 1) a1 (a2 + 1) a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 (a1 + 1) a2 (a3 + 1))) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 (a0 + 1) a1 (a2 + 1) a3)) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 a0 (a1 + 1) a2 (a3 + 1))) (ratR.add (ratR.mul (ratR.zero) (momS3 a0 a1 a2 a3)) (ratR.zero))))) = ratR.zero
    lib_ring

theorem e3 : subst quatSub (nthL SU2.all 3) = ([(oneQ, [0, 3]), (negQ oneQ, [1, 2]), (oneQ, [2, 1]), (negQ oneQ, [3, 0])] : MP) := by decide +kernel

theorem z3 : Z (subst quatSub (nthL SU2.all 3)) := by
  rw [e3]
  intro u
  cases u with
  | mk a0 a1 a2 a3 =>
    show ratR.add (ratR.mul (ratR.one) (momS3 (a0 + 1) a1 a2 (a3 + 1))) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 a0 (a1 + 1) (a2 + 1) a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 (a1 + 1) (a2 + 1) a3)) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 (a0 + 1) a1 a2 (a3 + 1))) (ratR.zero)))) = ratR.zero
    lib_ring

theorem e4 : subst quatSub (nthL SU2.all 4) = ([(oneQ, [2, 0]), (oneQ, [3, 1]), (negQ oneQ, [0, 2]), (negQ oneQ, [1, 3]), (zeroQ, [])] : MP) := by decide +kernel

theorem z4 : Z (subst quatSub (nthL SU2.all 4)) := by
  rw [e4]
  intro u
  cases u with
  | mk a0 a1 a2 a3 =>
    show ratR.add (ratR.mul (ratR.one) (momS3 (a0 + 1) a1 (a2 + 1) a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 (a1 + 1) a2 (a3 + 1))) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 (a0 + 1) a1 (a2 + 1) a3)) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 a0 (a1 + 1) a2 (a3 + 1))) (ratR.add (ratR.mul (ratR.zero) (momS3 a0 a1 a2 a3)) (ratR.zero))))) = ratR.zero
    lib_ring

theorem e5 : subst quatSub (nthL SU2.all 5) = ([(oneQ, [2, 1]), (negQ oneQ, [3, 0]), (oneQ, [0, 3]), (negQ oneQ, [1, 2])] : MP) := by decide +kernel

theorem z5 : Z (subst quatSub (nthL SU2.all 5)) := by
  rw [e5]
  intro u
  cases u with
  | mk a0 a1 a2 a3 =>
    show ratR.add (ratR.mul (ratR.one) (momS3 a0 (a1 + 1) (a2 + 1) a3)) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 (a0 + 1) a1 a2 (a3 + 1))) (ratR.add (ratR.mul (ratR.one) (momS3 (a0 + 1) a1 a2 (a3 + 1))) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 a0 (a1 + 1) (a2 + 1) a3)) (ratR.zero)))) = ratR.zero
    lib_ring

theorem e6 : subst quatSub (nthL SU2.all 6) = ([(oneQ, [2, 2]), (oneQ, [3, 3]), (oneQ, [0, 0]), (oneQ, [1, 1]), (negQ oneQ, [])] : MP) := by decide +kernel

theorem z6 : Z (subst quatSub (nthL SU2.all 6)) := by
  rw [e6]
  intro u
  cases u with
  | mk a0 a1 a2 a3 =>
    show ratR.add (ratR.mul (ratR.one) (momS3 a0 a1 (a2 + 2) a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 a1 a2 (a3 + 2))) (ratR.add (ratR.mul (ratR.one) (momS3 (a0 + 2) a1 a2 a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 (a1 + 2) a2 a3)) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 a0 a1 a2 a3)) (ratR.zero))))) = ratR.zero
    have r : ratR.add (ratR.add (momS3 (a0 + 2) a1 a2 a3) (momS3 a0 (a1 + 2) a2 a3)) (ratR.add (momS3 a0 a1 (a2 + 2) a3) (momS3 a0 a1 a2 (a3 + 2))) = momS3 a0 a1 a2 a3 := mom_rec a0 a1 a2 a3
    rw [← r]
    lib_ring

theorem e7 : subst quatSub (nthL SU2.all 7) = ([(oneQ, [2, 3]), (negQ oneQ, [3, 2]), (negQ oneQ, [0, 1]), (oneQ, [1, 0])] : MP) := by decide +kernel

theorem z7 : Z (subst quatSub (nthL SU2.all 7)) := by
  rw [e7]
  intro u
  cases u with
  | mk a0 a1 a2 a3 =>
    show ratR.add (ratR.mul (ratR.one) (momS3 a0 a1 (a2 + 1) (a3 + 1))) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 a0 a1 (a2 + 1) (a3 + 1))) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 (a0 + 1) (a1 + 1) a2 a3)) (ratR.add (ratR.mul (ratR.one) (momS3 (a0 + 1) (a1 + 1) a2 a3)) (ratR.zero)))) = ratR.zero
    lib_ring

theorem e8 : subst quatSub (nthL SU2.all 8) = ([(oneQ, [0, 0]), (oneQ, [1, 1]), (oneQ, [2, 2]), (oneQ, [3, 3]), (negQ oneQ, [])] : MP) := by decide +kernel

theorem z8 : Z (subst quatSub (nthL SU2.all 8)) := by
  rw [e8]
  intro u
  cases u with
  | mk a0 a1 a2 a3 =>
    show ratR.add (ratR.mul (ratR.one) (momS3 (a0 + 2) a1 a2 a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 (a1 + 2) a2 a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 a1 (a2 + 2) a3)) (ratR.add (ratR.mul (ratR.one) (momS3 a0 a1 a2 (a3 + 2))) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 a0 a1 a2 a3)) (ratR.zero))))) = ratR.zero
    have r : ratR.add (ratR.add (momS3 (a0 + 2) a1 a2 a3) (momS3 a0 (a1 + 2) a2 a3)) (ratR.add (momS3 a0 a1 (a2 + 2) a3) (momS3 a0 a1 a2 (a3 + 2))) = momS3 a0 a1 a2 a3 := mom_rec a0 a1 a2 a3
    rw [← r]
    lib_ring

theorem e9 : subst quatSub (nthL SU2.all 9) = ([(negQ oneQ, [0, 1]), (oneQ, [1, 0]), (negQ oneQ, [2, 3]), (oneQ, [3, 2])] : MP) := by decide +kernel

theorem z9 : Z (subst quatSub (nthL SU2.all 9)) := by
  rw [e9]
  intro u
  cases u with
  | mk a0 a1 a2 a3 =>
    show ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 (a0 + 1) (a1 + 1) a2 a3)) (ratR.add (ratR.mul (ratR.one) (momS3 (a0 + 1) (a1 + 1) a2 a3)) (ratR.add (ratR.mul (ratR.neg ratR.one) (momS3 a0 a1 (a2 + 1) (a3 + 1))) (ratR.add (ratR.mul (ratR.one) (momS3 a0 a1 (a2 + 1) (a3 + 1))) (ratR.zero)))) = ratR.zero
    lib_ring

theorem all_eq : SU2.all = [nthL SU2.all 0, nthL SU2.all 1, nthL SU2.all 2, nthL SU2.all 3, nthL SU2.all 4,
    nthL SU2.all 5, nthL SU2.all 6, nthL SU2.all 7, nthL SU2.all 8, nthL SU2.all 9] := by decide +kernel

theorem mem_or {f a : MP} {l : List MP} (h : f ∈ a :: l) : f = a ∨ f ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => exact Or.inr h

theorem not_nil {f : MP} (h : f ∈ ([] : List MP)) : False := nomatch h

theorem z_all (f : MP) (hf : f ∈ SU2.all) : Z (subst quatSub f) := by
  rw [all_eq] at hf
  rcases mem_or hf with e | hf; · rw [e]; exact z0
  rcases mem_or hf with e | hf; · rw [e]; exact z1
  rcases mem_or hf with e | hf; · rw [e]; exact z2
  rcases mem_or hf with e | hf; · rw [e]; exact z3
  rcases mem_or hf with e | hf; · rw [e]; exact z4
  rcases mem_or hf with e | hf; · rw [e]; exact z5
  rcases mem_or hf with e | hf; · rw [e]; exact z6
  rcases mem_or hf with e | hf; · rw [e]; exact z7
  rcases mem_or hf with e | hf; · rw [e]; exact z8
  rcases mem_or hf with e | hf; · rw [e]; exact z9
  exact (not_nil hf).elim

/-- **T45C-c2: the support axiom of HaarOK SU2 haarSU2** -/
theorem haar_supp : ∀ f q, f ∈ SU2.all → OnlyX SU2.N q → haarSU2 (mpMul q f) = zeroQ := fun f q hf _ => by
  show momP (subst quatSub (mpMul q f)) = zeroQ
  rw [momP_eq]
  exact subst_mul_zero quatSub (z_all f hf) q w0

end Open.YangMillsC.SuppSU2

#print axioms Open.YangMillsC.SuppSU2.app_assoc
#print axioms Open.YangMillsC.SuppSU2.zadd
#print axioms Open.YangMillsC.SuppSU2.nassoc
#print axioms Open.YangMillsC.SuppSU2.cnt_app
#print axioms Open.YangMillsC.SuppSU2.sh_app
#print axioms Open.YangMillsC.SuppSU2.momP_eq
#print axioms Open.YangMillsC.SuppSU2.momL_app
#print axioms Open.YangMillsC.SuppSU2.momL_scale
#print axioms Open.YangMillsC.SuppSU2.momL_mul
#print axioms Open.YangMillsC.SuppSU2.mulF_nil
#print axioms Open.YangMillsC.SuppSU2.mulF_zero
#print axioms Open.YangMillsC.SuppSU2.mulF_congr
#print axioms Open.YangMillsC.SuppSU2.mulF_app_r
#print axioms Open.YangMillsC.SuppSU2.mulF_scale_r
#print axioms Open.YangMillsC.SuppSU2.mulF_app_l
#print axioms Open.YangMillsC.SuppSU2.mulF_scale_l
#print axioms Open.YangMillsC.SuppSU2.mulF_mul
#print axioms Open.YangMillsC.SuppSU2.substMono_app
#print axioms Open.YangMillsC.SuppSU2.subst_app
#print axioms Open.YangMillsC.SuppSU2.subst_scale
#print axioms Open.YangMillsC.SuppSU2.subst_mul_zero
#print axioms Open.YangMillsC.SuppSU2.e0
#print axioms Open.YangMillsC.SuppSU2.z0
#print axioms Open.YangMillsC.SuppSU2.e1
#print axioms Open.YangMillsC.SuppSU2.z1
#print axioms Open.YangMillsC.SuppSU2.e2
#print axioms Open.YangMillsC.SuppSU2.z2
#print axioms Open.YangMillsC.SuppSU2.e3
#print axioms Open.YangMillsC.SuppSU2.z3
#print axioms Open.YangMillsC.SuppSU2.e4
#print axioms Open.YangMillsC.SuppSU2.z4
#print axioms Open.YangMillsC.SuppSU2.e5
#print axioms Open.YangMillsC.SuppSU2.z5
#print axioms Open.YangMillsC.SuppSU2.e6
#print axioms Open.YangMillsC.SuppSU2.z6
#print axioms Open.YangMillsC.SuppSU2.e7
#print axioms Open.YangMillsC.SuppSU2.z7
#print axioms Open.YangMillsC.SuppSU2.e8
#print axioms Open.YangMillsC.SuppSU2.z8
#print axioms Open.YangMillsC.SuppSU2.e9
#print axioms Open.YangMillsC.SuppSU2.z9
#print axioms Open.YangMillsC.SuppSU2.all_eq
#print axioms Open.YangMillsC.SuppSU2.mem_or
#print axioms Open.YangMillsC.SuppSU2.not_nil
#print axioms Open.YangMillsC.SuppSU2.z_all
#print axioms Open.YangMillsC.SuppSU2.haar_supp
